#!/usr/bin/env python3
"""List exact module names or Lake +Module:olean arguments for one RC track."""
import argparse,json
from pathlib import Path
a=argparse.ArgumentParser(description=__doc__)
a.add_argument("track",choices=("424","436"))
a.add_argument("scope",choices=("light","optional","public","reproduction","compatibility"))
a.add_argument("--lake",action="store_true")
d=a.parse_args()
m=json.loads(Path(__file__).with_name("candidate-scope.json").read_text())["track"][d.track]
old=m["optionalRoot"]
roots=m["publicRoots"]
if d.scope=="light": roots=[r for r in roots if r!=old]
elif d.scope=="optional": roots=[old] if old is not None else []
elif d.scope=="reproduction": roots=sorted(set(roots)|set(m["paperRoots"]))
elif d.scope=="compatibility": roots=["PropSnd" if d.track=="424" else "TruthLib"]
for name in roots:
    print("+"+name+":olean" if d.lake else name)
