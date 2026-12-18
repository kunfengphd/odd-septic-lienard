"""Run with lake env python replay.py after retrieving the mathlib cache."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import shutil
import subprocess

base = Path(__file__).resolve().parent
order = "T2 Physical Inverse Return HalfMap Uniqueness Assemble Crossing Closing OrbitBound Correspondence Pairing Eligibility SectionOrder OrbitZero EndpointChart ShotDomain NaturalDomain AxisEscape AxisExit Heights Profile SignCases LowProfile IntegralProfile Transport BranchFlow LevelBranch ArcLink ArcSource PicardTime FlowChain FlowBundle SmallCount Multiplicity PhysicalBound TwoSides CrossTime TimeGraph Joining MainBound ScaleOrbit FirstReturn SharpTests WeakArc Corrected Attainment Septic OrbitThreshold Curvature Maxwell StrongC2 GaussSwitch PhysicalScale ScaledGauss ZeroCount FoldLimit Sector Grid Residual T3Audit".split()
standard = {"propext", "Classical.choice", "Quot.sound"}
audit = (base / "Septic.lean").read_text(encoding="utf-8")
expected = re.findall(r"^#print axioms (\S+)", audit, re.M)
if len(expected) != 568 or len(set(expected)) != 568:
    raise RuntimeError("Unexpected audit inventory")
with TemporaryDirectory(prefix="septic-lean-") as tmp:
    env = os.environ.copy()
    shutil.copyfile(base / "lean-toolchain", Path(tmp) / "lean-toolchain")
    env["ELAN_TOOLCHAIN"] = (base / "lean-toolchain").read_text(encoding="utf-8").strip()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([tmp] + paths)
    for mod in order:
        name = mod + ".lean"
        src = (base / name).read_text(encoding="utf-8")
        if re.search(r"\b(axiom|sorry|admit|sorryAx|native_decide|unsafe)\b", src):
            raise RuntimeError(f"Source audit failed for {name}")
        shutil.copyfile(base / name, Path(tmp) / name)
        run = subprocess.run(["lean", "-j1", "-o", mod + ".olean", name],
                             cwd=tmp, env=env, capture_output=True, text=True,
                             encoding="utf-8", errors="replace")
        log = run.stdout + run.stderr
        if run.returncode or "sorryAx" in log or "warning:" in log.lower():
            raise RuntimeError(log)
        print(f"{name} OK", flush=True)
        if mod in ("Septic","T3Audit"):
            if mod != "Septic":
                expected = re.findall(r"^#print axioms (\S+)", src, re.M)
                if len(expected) != 81:
                    raise RuntimeError("Unexpected T3 inventory")
            rows = re.findall(r"'([^\n]+?)' depends on axioms:\s*\[([^\]]*)\]", log)
            if [key for key, deps in rows] != expected:
                raise RuntimeError("Missing or unexpected entries in audit\n" + log)
            for key, deps in rows:
                if not set(deps.replace("\n", " ").replace(" ", "").split(",")) <= standard:
                    raise RuntimeError(key + " uses " + deps)
            print(log)
            print(f"Audited {len(rows)} declarations.")
