#!/usr/bin/env python3
"""Build one explicit 4.24 profile with fresh local and vendored oleans.

Run in a checkout or staged source tree after preparing the locked external Lean
packages. No network or Lake update is performed. The standard library and the
external binary cache are trusted inputs; their underlying external source
snapshots are checked, not rebuilt. Requires Python 3.10+ and Lean 4.24.0.
"""
import argparse
import functools
import hashlib
import json
import os
import re
import subprocess
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path


def check(condition, reason):
    if not condition:
        raise SystemExit(str(reason))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def sha_sources(package):
    """Digest paths + contents of every Lean source and root build metadata."""
    lines = []
    for parent, dirs, files in os.walk(package):
        if Path(parent) == package:
            dirs[:] = [d for d in dirs if d not in (".git", ".lake")]
        for file in files:
            p = Path(parent) / file
            rel = p.relative_to(package).as_posix()
            if rel.endswith(".lean") or rel in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                lines.append(f"{rel}\t{digest(p)}\n")
    return len(lines), hashlib.sha256("".join(sorted(lines, key=lambda s: s.split("\t", 1)[0])).encode()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=["light", "public", "reproduction", "compatibility"], default="light")
    parser.add_argument("--out", type=Path, required=True, help="new or empty output directory")
    parser.add_argument("--checkout", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--packages", type=Path, help="default: PropSnd_Lean4/.lake/packages")
    parser.add_argument("--lean", type=Path, help="Lean executable; default: lean on PATH inside PropSnd_Lean4")
    parser.add_argument("--plan-only", action="store_true", help="verify sources and ask Lean for imports, no build")
    parser.add_argument("--jobs", type=int, default=3)
    opt = parser.parse_args()
    check(opt.jobs > 0, "jobs must be positive")
    checkout = opt.checkout.resolve()
    docs = checkout / "release-v0.1"
    scope = read(docs / "candidate-scope.json")
    track = scope["track"]["424"]
    src = checkout / track["package"]
    vendor = src / "vendor/Foundation"
    out = opt.out.resolve()
    check(not out.exists() or (out.is_dir() and not any(out.iterdir())), "output is not empty")
    out.mkdir(parents=True, exist_ok=True)
    lib, logs = out / "lib/lean", out / "logs"
    logs.mkdir()
    for name in ("PropSnd", "Foundation"):
        (lib / name).mkdir(parents=True)

    def verify(p):
        key = p.relative_to(checkout).as_posix()
        check(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(checkout), f"bad source path: {key}")
        check(digest(p) == scope["source"][key]["sha256"], f"changed source: {key}")

    for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        verify(src / f)
    for key in scope["source"]:
        if key.startswith(track["package"] + "/vendor/"):
            verify(checkout / key)
    lean = str(opt.lean.absolute()) if opt.lean else "lean"
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE"))}
    env["LEAN_NUM_THREADS"] = "1"

    def query(*flags):
        return subprocess.check_output([lean, *flags], cwd=src, env=env, text=True).strip()

    version = query("--version")
    check("version 4.24.0," in version and query("--githash") == "797c613eb9b6d4ec95db23e3e00af9ac6657f24b", version)
    syslib = Path(query("--print-libdir")).resolve()
    packages = opt.packages.resolve() if opt.packages else src / ".lake/packages"
    pins = read(Path(__file__).with_name("deps424.json"))
    locked = read(src / "lake-manifest.json")["packages"]
    ext = [p for p in locked if p["type"] == "git"]
    check({p["name"] for p in ext} == set(pins), "wrong Git dependency set")
    externals = []
    for pkg in reversed(ext):
        name = pkg["name"]
        path = packages / name
        expected = pins[name]
        check(pkg["rev"] == expected["rev"], f"wrong lock: {name}")
        check(sha_sources(path) == (expected["inputs"], expected["sourceSetSHA256"]),
              f"wrong external source/config snapshot or absent: {name}")
        cache = path / ".lake/build/lib/lean"
        if expected["hasExternalLeanLib"]:
            check(cache.is_dir(), f"external cache not prepared: {name}")
            externals.append(cache.resolve())
    externals.append(syslib)
    forbidden = ["PropSnd", "Foundation", "TruthLib"]
    for base in externals:
        for name in forbidden:
            check(not (base / name).exists() and not (base / (name + ".olean")).exists(),
                  f"project or vendor fallback detected in {base}")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [lib, *externals]))
    (out / "lean-path.txt").write_text(env["LEAN_PATH"] + "\n")

    roots = list(track["publicRoots"])
    expected = set(track["publicModules"])
    if opt.profile == "light":
        roots.remove(track["optionalRoot"])
        expected = set(track["lightPublicModules"])
    elif opt.profile == "reproduction":
        roots = sorted(set(roots + track["paperRoots"]))
        expected.update(track["reproductionAdditionalModules"])
    elif opt.profile == "compatibility":
        roots = ["PropSnd"]
        expected = set(track["compatibilityUmbrellaModules"])
    vendor_modules = {key.removeprefix(track["package"] + "/vendor/Foundation/")[:-5].replace("/", ".")
                      for key in scope["source"] if key.startswith(track["package"] + "/vendor/Foundation/") and key.endswith(".lean")}
    modules = expected | vendor_modules

    def source(name):
        check(re.fullmatch(r"(?:PropSnd|Foundation)(?:\.[\w']+)*", name), f"invalid module name: {name}")
        base = vendor if name in vendor_modules else src
        return base, base.joinpath(*name.split(".")).with_suffix(".lean")

    def deps(name):
        _, path = source(name)
        verify(path)
        internal = set()
        for raw in query("--deps", str(path)).splitlines():
            p = Path(raw).resolve()
            if p.is_relative_to(lib):
                check(p.suffix == ".olean", p)
                internal.add(".".join(p.relative_to(lib).with_suffix("").parts))
            else:
                check(p.is_file() and any(p.is_relative_to(base) for base in externals),
                      f"unavailable or unexpected external import: {p}")
        check(internal <= modules, f"unplanned imports of {name}: {internal - modules}")
        return internal

    with ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        names = sorted(modules)
        graph = dict(zip(names, pool.map(deps, names)))
    selected = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name not in selected:
            selected.add(name)
            todo.extend(graph[name])
    check(selected - vendor_modules == expected, "root closure differs from manifest")
    save(out / "plan.json", dict(profile=opt.profile, version=version, roots=roots,
                                 graph={n: sorted(graph[n]) for n in sorted(selected)}))
    print(f"{opt.profile}: {len(expected)} PropSnd, {len(selected & vendor_modules)} Foundation", flush=True)
    if opt.plan_only:
        return

    def build(name):
        base, path = source(name)
        verify(path)
        dest = lib.joinpath(*name.split(".")).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        check(not dest.exists() and dest.resolve() == dest, f"output collision: {dest}")
        strict = name not in vendor_modules
        flags = ["-DwarningAsError=true"] if strict else []
        cmd = [lean, "-j1", "-M2600", *flags, "--root=.", "-o", str(dest), str(path.relative_to(base))]
        log = logs / (name + ".log")
        start = time.time()
        with log.open("wb") as handle:
            rc = subprocess.run(cmd, cwd=base, env=env, stdout=handle, stderr=subprocess.STDOUT).returncode
        verify(path)
        check(not rc and dest.is_file() and not dest.is_symlink(), f"build failed for {name}: {log}")
        return dict(id=name, exit=rc, strict=strict, start=start, end=time.time(),
                    sha256=digest(path), olean=digest(dest), size=dest.stat().st_size, log=digest(log))

    users = {n: set() for n in selected}
    for n in selected:
        for dep in graph[n]:
            users[dep].add(n)

    @functools.cache
    def priority(n):
        return 1 + max((priority(m) for m in users[n]), default=0)

    order = sorted(selected, key=lambda n: (-priority(n), n))
    pending, complete, running = set(selected), set(), {}
    with ThreadPoolExecutor(max_workers=opt.jobs) as pool, (out / "receipts.jsonl").open("w") as stream:
        while pending or running:
            for n in order:
                if len(running) >= opt.jobs:
                    break
                if n in pending and graph[n] <= complete:
                    running[pool.submit(build, n)] = n
                    pending.remove(n)
            check(running, "no schedulable module")
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                n = running.pop(future)
                stream.write(json.dumps(future.result()) + "\n")
                stream.flush()
                complete.add(n)
                print(f"{len(complete)}/{len(selected)} {n}", flush=True)
    check(complete == selected, "incomplete build")
    print("Built explicit roots. Probes, theorem audits and external clients are separate checks.")


if __name__ == "__main__":
    main()
