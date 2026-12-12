#!/usr/bin/env python3
"""Prepare and build a verified Lean 4.36.0 profile in an empty directory.

Python >= 3.10, Linux or another case-sensitive POSIX filesystem, stock Lake.
With --packages (alias --deps), reuse only matching dependency checkouts and
artifacts. With no mirror, Lake materializes pinned dependencies in the new
directory; this may need Git, network access, significant time and disk.
No lake update. Neither profile claims to rebuild Lean itself.
"""
import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import time
from pathlib import Path


def check(ok, message):
    if not ok:
        raise SystemExit(str(message))


def read(p):
    return json.loads(p.read_text(encoding="utf-8"))


def save(p, obj):
    p.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def oid(kind, data):
    return hashlib.sha1(kind + b" " + str(len(data)).encode() + b"\0" + data).digest()


def git_tree(folder, top, omit):
    """Git name ordering, file mode, executable and symlink semantics."""
    entries = []
    for entry in folder.iterdir():
        if (top and entry.name in {".lake", ".git"}) or entry == omit:
            continue
        mode = entry.lstat().st_mode
        if stat.S_ISDIR(mode):
            mark, h = b"40000", git_tree(entry, False, omit)
        elif stat.S_ISREG(mode):
            mark = b"100755" if mode & 0o111 else b"100644"
            h = oid(b"blob", entry.read_bytes())
        elif stat.S_ISLNK(mode):
            mark, h = b"120000", oid(b"blob", os.fsencode(os.readlink(entry)))
        else:
            raise ValueError(f"Unexpected special source file: {entry}")
        name = os.fsencode(entry.name)
        key = name + (b"/" if mark == b"40000" else b"")
        entries.append((key, mark + b" " + name + b"\0" + h))
    return oid(b"tree", b"".join(item for _, item in sorted(entries)))


def verify_trees(packages, treepins, directory):
    config = []
    seen = {}
    check(len(packages) == len(treepins) == 18, "Unexpected dependency count")
    for p in packages:
        name = p["name"]
        pin = treepins[name]
        check(p["rev"] == pin["commit"] and p["type"] == "git"
              and pin["api"] == p["url"].replace("https://github.com/", "https://api.github.com/repos/") + "/git/commits/" + p["rev"],
              "Unexpected package identity: " + name)
        root = (directory / name.strip("«»")).resolve()
        check((root / p["configFile"]).is_file(), "Missing package: " + name)
        for sub in ("TruthLib", "TruthLib.olean"):
            check(not (root / ".lake/build/lib/lean" / sub).exists(), "Project fallback in " + name)
        ignore = root / "widget/package-lock.json.hash" if name == "proofwidgets" else None
        if ignore is not None and ignore.exists():
            check(ignore.is_file() and not ignore.is_symlink()
                  and re.fullmatch("[a-f0-9]{16}", ignore.read_text()), "Invalid generated hash")
        actual = git_tree(root, True, ignore).hex()
        check(actual == pin["tree"], "Wrong or dirty dependency source tree: " + name)
        seen[name] = {"commit": p["rev"], "tree": actual}
        item = {k: p[k] for k in ("scope", "name", "manifestFile", "inherited", "configFile")}
        item.update(type="path", dir=str(root))
        config.append(item)
    check(set(seen) == set(treepins), "Unexpected dependency names")
    return config, seen


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--checkout", type=Path, default=Path(__file__).resolve().parents[2],
                   help="repository or staged root (contains TruthLib/ and release-v0.1/)")
    a.add_argument("--out", type=Path, required=True, help="new or empty directory outside checkout")
    a.add_argument("--profile", choices=("public", "light", "reproduction", "compatibility"), default="light")
    a.add_argument("--packages", "--deps", type=Path, help="locked dependency directories, not project outputs")
    a.add_argument("--lake", type=Path, help="Lake executable; default: lake on PATH inside the fresh package")
    a.add_argument("--jobs", type=int, default=3)
    a.add_argument("--plan-only", action="store_true", help="verify sources, scope and supplied dependency trees only")
    opts = a.parse_args()
    checkout = opts.checkout.resolve()
    docs = checkout / "release-v0.1"
    scope = read(docs / "candidate-scope.json")
    track = scope["track"]["436"]
    check(track["package"] == "TruthLib", "Unexpected package name")
    out = opts.out.resolve()
    check(opts.jobs > 0, "--jobs must be positive")
    check(out != checkout and checkout not in out.parents, "Use an output directory outside the checkout")
    check(not out.exists() or (out.is_dir() and not any(out.iterdir())), "Output must be empty")
    proj = out / "TruthLib"
    proj.mkdir(parents=True)
    logs = out / "logs"
    logs.mkdir()
    roots = set(track["publicRoots"])
    modules = set(track["publicModules"])
    if opts.profile == "reproduction":
        roots.update(track["paperRoots"])
        modules.update(track["reproductionAdditionalModules"])
    elif opts.profile == "compatibility":
        roots = {"TruthLib"}
        modules = set(track["compatibilityUmbrellaModules"])
    expected = {"public": 177, "light": 177, "reproduction": 625, "compatibility": 6}
    check(len(modules) == expected[opts.profile] and roots <= modules, "Bad profile scope")

    def copy(rel, target, key=None):
        src = checkout / rel
        check(src.is_file() and not src.is_symlink() and src.resolve().is_relative_to(checkout), f"Bad source: {rel}")
        check(target.resolve().is_relative_to(out) and not target.exists(), "Unsafe output")
        data = src.read_bytes()
        pin = scope["source"][key or rel]
        check(hashlib.sha256(data).hexdigest() == pin["sha256"] and oid(b"blob", data).hex() == pin["gitBlob"],
              "Wrong source: " + rel)
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(data)

    for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        copy("TruthLib/" + f, proj / f)
    ext, graph = set(), {}
    for mod in sorted(modules):
        check(re.fullmatch(r"TruthLib(?:\.[A-Za-z0-9_]+)*", mod), "Unexpected module: " + mod)
        rel = mod.replace(".", "/") + ".lean"
        copy("TruthLib/" + rel, proj / rel)
        imports = set(re.findall(r"^(?:(?:public|private|meta) )*import\s+([\w.]+)",
                                 (proj / rel).read_text(encoding="utf-8"), re.M))
        graph[mod] = {x for x in imports if x == "TruthLib" or x.startswith("TruthLib.")}
        check(graph[mod] <= modules, "Missing local import in " + mod)
        ext.update(imports - graph[mod])
    reached = set(roots)
    while True:
        more = set().union(*(graph[m] for m in reached)) - reached
        if not more:
            break
        reached.update(more)
    check(reached == modules, "Listed closure does not match selected roots")
    probes = []
    if opts.profile == "reproduction":
        for original in track["paperProbes"]:
            p = out / "probes" / Path(original).name
            copy(original, p)
            probes.append(p)
        check(len(probes) == 4, "Missing paper verification fixture")
    treepins = {item["name"]: item for item in read(Path(__file__).with_name("trees436.json"))}
    packages = read(proj / "lake-manifest.json")["packages"]
    if opts.packages:
        mirror = opts.packages.resolve()
        config, seen = verify_trees(packages, treepins, mirror)
        (proj / ".lake").mkdir()
        save(proj / ".lake/package-overrides.json", {"version": "1.1.0", "packages": config})
        save(out / "verified-dependencies.json", seen)

    plan = {"profile": opts.profile, "roots": sorted(roots), "modules": sorted(modules),
            "direct_external_imports": sorted(ext), "probes": [p.name for p in probes],
            "input_manifest": sha(docs / "candidate-scope.json"),
            "external_mode": "local pinned packages" if opts.packages else "Lake materialization",
            "plan_only": opts.plan_only}
    save(out / "plan.json", plan)
    print(f"{opts.profile}: {len(roots)} roots, {len(modules)} project modules, {len(probes)} probes", flush=True)
    if opts.plan_only:
        return

    env = {**os.environ, "LEAN_NUM_THREADS": str(opts.jobs), "XDG_CACHE_HOME": str(out / "cache"),
           "LAKE_NO_CACHE": "1"}
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR", "LAKE_CACHE_DIR", "LAKE_ARTIFACT_CACHE"):
        env.pop(k, None)
    lake = str(opts.lake.resolve()) if opts.lake else "lake"
    cmd = [lake, "--no-cache", "--no-ansi"]
    records = []

    def invoke(label, args):
        print(label, flush=True)
        log = logs / (label + ".log")
        started = time.monotonic()
        argv = [lake, "--version"] if label == "lake-version" else cmd + args
        with log.open("wb") as outlog:
            r = subprocess.run(argv, cwd=proj, env=env, stdout=outlog, stderr=subprocess.STDOUT)
        records.append({"name": label, "argv": argv, "exit": r.returncode,
                        "seconds": round(time.monotonic() - started, 2), "sha256": sha(log)})
        save(out / "commands.json", records)
        check(r.returncode == 0, f"{label} failed; see {log}")
        return log.read_text(encoding="utf-8")

    check("Lean version 4.36.0" in invoke("lake-version", ["--version"]), "Wrong Lake toolchain")
    if not opts.packages:
        invoke("resolve", ["env", "lean", "--version"])
        _, seen = verify_trees(packages, treepins, proj / ".lake/packages")
        save(out / "verified-dependencies.json", seen)
    version = invoke("lean-version", ["env", "lean", "--version"])
    check("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Wrong Lean commit")
    if ext and opts.packages:
        invoke("upstream", ["--rehash", "--no-build", "build"] + ["+" + m + ":olean" for m in sorted(ext)])
    lib = proj / ".lake/build/lib/lean"
    check(not lib.exists() or not any(lib.rglob("*")), "Unexpected project artifacts before build")
    targets = ["+" + m + ":olean" for m in sorted(roots)]
    build = invoke("build", ["--fail-fast", "-v", "build"] + targets)
    invoke("readback", ["--rehash", "--no-build", "build"] + targets)
    actual = {p.relative_to(lib).with_suffix("").as_posix().replace("/", ".")
              for p in lib.rglob("*.olean") if p.is_file() and not p.is_symlink()}
    check(actual == modules, "Incorrect set of project outputs")
    products = {}
    for m in sorted(modules):
        base = lib / m.replace(".", "/")
        setup = read(proj / ".lake/build/ir" / (m.replace(".", "/") + ".setup.json"))
        check(setup["name"] == m and setup["package"] == "TruthLib", "Wrong setup:" + m)
        for dep, sets in setup["importArts"].items():
            if dep.startswith("TruthLib.") or dep == "TruthLib":
                check(dep in modules and all(Path(f).resolve().is_relative_to(lib.resolve()) for group in sets for f in group),
                      "Foreign project import: " + dep)
        products[m] = {"source": sha(proj / (m.replace(".", "/") + ".lean")),
                       "olean": sha(base.with_suffix(".olean")), "trace": sha(base.with_suffix(".trace"))}
    save(out / "products.json", products)
    for p in probes:
        invoke(p.stem, ["env", "lean", "-j1", "-M4500", "-DwarningAsError=true", str(p)])
    warnings = sorted({s for s in build.splitlines() if s.startswith("warning:")})
    receipt = {"complete": True, "profile": opts.profile, "built": len(products),
               "strict_paper_probes": len(probes), "unique_warning_headers": warnings,
               "upstream_sources_verified": len(seen), "external_artifacts_trusted": True}
    save(out / "result.json", receipt)
    print(json.dumps(receipt, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
