#!/usr/bin/env python3
"""Validate exact staged package contents against the source inventory."""
import argparse,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("stage",type=Path)
p.add_argument("manifest",type=Path)
p.add_argument("--profile",choices=("light","public","reproduction"),required=True)
a=p.parse_args()
j=json.loads(a.manifest.read_text())
for tr,t in j["track"].items():
    mods=set(t["lightPublicModules"] if a.profile=="light" else t["publicModules"])
    if a.profile=="reproduction": mods.update(t["reproductionAdditionalModules"])
    mods.update(t["compatibilityUmbrellaModules"])
    package=t["package"]
    folder=a.stage/package
    num=0
    expected={package+"/"+k.replace(".","/")+".lean" for k in mods}
    expected.update(p for p in j["source"] if p.startswith(package+"/vendor/"))
    expected.update(package+"/"+p for p in ("lakefile.toml","lake-manifest.json","lean-toolchain"))
    actual={str(q.relative_to(a.stage)) for q in folder.rglob("*") if q.is_file()}
    assert actual==expected,(tr,sorted(actual-expected),sorted(expected-actual))
    for file in sorted(expected):
       assert not (a.stage/file).is_symlink(),file
       assert hashlib.sha256((a.stage/file).read_bytes()).hexdigest()==j["source"][file]["sha256"],file
       num+=1
    print(tr,a.profile,len(mods),"project modules;",num,"exact source/config/provenance files.")
