#!/usr/bin/env python3
"""Build the selected track; ordinary public entries are the default."""
import argparse
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("track", choices=("424", "436"))
parser.add_argument("--profile", choices=("light", "reproduction", "public", "compatibility"), default="light")
parser.add_argument("--plan", action="store_true", help="print targets without invoking Lake")
args = parser.parse_args()
driver = root / "release-v0.1" / "build-targets.py"
targets = subprocess.check_output(
    [sys.executable, str(driver), args.track, args.profile, "--lake"], text=True
).splitlines()
if not targets:
    raise SystemExit("No build targets")
if args.plan:
    print("\n".join(targets))
else:
    pkg = root / {"424": "PropSnd_Lean4", "436": "TruthLib"}[args.track]
    raise SystemExit(subprocess.call(["lake", "build", *targets], cwd=pkg))
