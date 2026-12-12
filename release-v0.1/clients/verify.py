#!/usr/bin/env python3
"""Run each example in a separate Lean process in a path-dependent Lake workspace.

Python >= 3.10; example from this directory:
    python3 verify.py 436 --build --out /tmp/truth-modern-replay
    python3 verify.py 424 --build --optional --out /tmp/truth-old-replay
Without --build the package dependencies must already have been built. Existing
results are never overwritten. No LEAN_PATH is provided by this script.
"""
import argparse, hashlib, json, os, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = {
    "424": {"Checks/OldFields.lean": ("PropSnd.Reflection.OldProofRules", "IndependentR4.OldFields", ["laws"])},
    "436": {
        "Checks/OriginalCS.lean": ("TruthLib.EAFixedGraphDisquotation", "IndependentR4.OriginalCS",
                                   ["exact_value", "recover_disquotation", "recover_actual"]),
        "Checks/Program.lean": ("TruthLib.Checker.ReplacePA", "Consumer.Program",
                                ["supplied_parameters", "fixed_specializations"]),
    },
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def ensure(b, msg):
    if not b:
        raise RuntimeError(msg)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def dump(file, obj):
    file.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def read(file):
    return json.loads(file.read_text(encoding="utf-8"))


def logrun(cmd, output, env=None):
    p = subprocess.run(cmd, env=env, text=True, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output.write_text(p.stdout, encoding="utf-8")
    ensure(p.returncode == 0, f"{cmd}: {p.returncode}: {output}\n{p.stdout[-1400:]}")
    return p.stdout


def inputs(track):
    items = [e for e in read(HERE/"entries.json") if e["track"] == track]
    expected = (13, 13) if track == "424" else (15, 19)
    ensure((len(items), sum(len(e["theorems"]) for e in items)) == expected, "entry count mismatch")
    ensure(len({e["root"] for e in items}) == len(items), "duplicate module")
    ensure(len({e["file"] for e in items}) == len(items), "duplicate client")
    for e in items:
        ensure(digest(HERE/track/e["file"]) == e["sha256"], f"fixture changed: {e['file']}")
        e["namespace"] = e["root"].split(".")[0] + ".PublicExamples"
        e["role"] = "entry"
    for filename, (module, ns, thms) in CHECKS[track].items():
        items.append(dict(file=filename, root=module, namespace=ns, theorems=thms,
                          role="additional", optional=False))
    return items


def package(track):
    here = HERE/track
    lib = "PropSnd_Lean4" if track == "424" else "TruthLib"
    source = here.parents[2]/lib
    lock = read(here/"lake-manifest.json")
    parent = read(source/"lake-manifest.json")
    ensure((here/"lean-toolchain").read_bytes() == (source/"lean-toolchain").read_bytes(),
           "client and library toolchain files differ")
    entries = {p["name"]: p for p in lock["packages"]}
    ensure(len(entries) == len(lock["packages"]) == 1 + len(parent["packages"]), "package count")
    main = entries.pop(parent["name"])
    ensure(main["type"] == "path" and (here/main["dir"]).resolve() == source and not main["inherited"],
           "wrong library location")
    for p in parent["packages"]:
        c = entries[p["name"]]
        ensure(c["inherited"], "missing inherited flag")
        if p["type"] == "git":
            ensure(c == {**p, "inherited": True}, f"dependency pin mismatch: {p['name']}")
        else:
            ensure(track == "424" and p["name"] == "Foundation" and c["type"] == "path"
                   and (here/c["dir"]).resolve() == source/"vendor/Foundation",
                   "legacy Foundation must be the vendored source, not a second git checkout")
    return source


def run_proofs(args):
    track, out = args.track, args.out
    here, source = HERE/track, package(track)
    ensure(Path.cwd() == here, "run within the consumer package")
    paths = [Path(os.path.abspath(s)) for s in os.environ["LEAN_PATH"].split(os.pathsep) if s]
    build = source/".lake/build/lib/lean"
    ensure(build in paths, "package is not on Lake's search path")
    project = "PropSnd" if track == "424" else "TruthLib"
    for mod, expected in [(project, build)] + ([("Foundation", source/"vendor/Foundation/.lake/build/lib/lean")]
                                               if track == "424" else []):
        candidates = [p for p in paths if (p/mod).is_dir() or (p/(mod+".olean")).is_file()]
        ensure(candidates == [expected], f"missing or shadowed {mod}: {candidates}")
    dump(out/"lake-search-path.json", [str(p) for p in paths])
    version = logrun(["lean", "--version"], out/"lean-version.log").strip()
    exact = (here/"lean-toolchain").read_text().strip().split(":v")[-1]
    ensure("version " + exact + "," in version, f"wrong Lean toolchain: {version}")
    results = []
    for e in inputs(track):
        if e["optional"] and not args.optional:
            continue
        f, root = Path(e["file"]), e["root"]
        text = f.read_text(encoding="utf-8")
        ensure(re.findall(r"^import (.*)$", text, re.MULTILINE) == [root], f"expected single import {root}")
        ensure(set(re.findall(r"^theorem (\w+)", text, re.MULTILINE)) == set(e["theorems"]),
               f"statement list changed: {f}")
        ensure(not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", text), "unexpected proof escape")
        name = f.stem
        deps = logrun(["lean", "--deps", str(f)], out/(name + ".deps"))
        expected = build.joinpath(*root.split(".")).with_suffix(".olean")
        direct = [Path(os.path.abspath(p)) for p in deps.splitlines() if p.endswith(".olean")
                  and Path(p).name != "Init.olean"]
        ensure(direct == [expected], f"wrong compiled import: {direct} versus {expected}")
        before = digest(expected)
        command = ["lean", "-j1", "-M3200", "-DwarningAsError=true", str(f)]
        log = out/(name + ".log")
        text = logrun(command, log)
        ensure(digest(expected) == before, f"import changed while checking {root}")
        if name == "Program":
            ensure("(1937, 8101)" in text.splitlines(), "wrong executable result")
        found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
        axioms = {d: sorted(a.strip() for a in raw.split(",") if a.strip()) for d, raw in found}
        for d in re.findall(r"'([^']+)' does not depend on any axioms", text):
            axioms[d] = []
        for d, ax in axioms.items():
            ensure(set(ax) <= ALLOWED, f"{d}: {ax}")
        for n in e["theorems"]:
            ensure(e["namespace"]+"."+n in axioms, f"missing #print axioms for {n}")
        results.append({**e, "command": command, "sourceSHA256": digest(f), "rootOleanSHA256": before,
                        "axioms": axioms, "exit": 0, "logSHA256": digest(log)})
        print(f"{e['role']:10s} {f}  OK", flush=True)
    entries = [x for x in results if x["role"] == "entry"]
    n = sum(len(x["theorems"]) for x in entries)
    summary = dict(lean=version, track=track, entries=len(entries), applications=n,
                   additionalFiles=len(results)-len(entries), results=results,
                   localOverrides=(here/".lake/package-overrides.json").exists())
    dump(out/"summary.json", summary)
    print(f"{track}: {len(entries)} single imports; {n} application proofs; "
          f"{len(results)-len(entries)} additional check files.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("track", choices=["424", "436"])
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--build", action="store_true", help="first build these targets using Lake")
    parser.add_argument("--optional", action="store_true", help="also test the large 4.24 SingleTest import")
    parser.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    args.out = args.out.resolve()
    if args.inside_lake:
        run_proofs(args)
        return
    args.out.mkdir(parents=True, exist_ok=False)
    os.chdir(HERE/args.track)
    package(args.track)
    env = {k: v for k, v in os.environ.items()
           if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN", "LAKE", "LAKE_OVERRIDE_PACKAGES"}}
    if args.build:
        targets = ["Examples", "Checks"] + (["Specialized"] if args.optional and args.track == "424" else [])
        logrun(["lake", "build", *targets], args.out/"lake-build.log", env=env)
    cmd = ["lake", "env", sys.executable, str(HERE/"verify.py"), args.track,
           "--out", str(args.out), "--inside-lake"] + (["--optional"] if args.optional else [])
    subprocess.run(cmd, env=env, check=True)


if __name__ == "__main__":
    main()
