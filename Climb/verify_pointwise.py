"""Rebuild the finite Pointwise proofs from source with the pinned Lean version."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# Dependency order. The final two modules import earlier ones.
MODULES = {
    "Pointwise": "Pointwise.level_four",
    "LossCount": "LossCount.loss_bound",
    "Delayed": "Delayed.forced_apart",
    "Cylinders": "Cylinders.split_row",
    "Shared": "Shared.prefix_wait",
    "Stopped": "Stopped.level_loss",
}
STANDARD = {"propext", "Quot.sound", "Classical.choice"}


def verify(lean):
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True)
    print(version.strip(), flush=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Select Lean 4.19.0 for these proofs.")
    reports = 0
    with tempfile.TemporaryDirectory(prefix="pointwise-") as work:
        out = Path(work) / "Climb"
        out.mkdir()
        env = dict(os.environ, LEAN_PATH=work)
        for module, target in MODULES.items():
            src = f"Climb/{module}.lean"
            print(f"Checking {src}", flush=True)
            result = subprocess.run(
                [lean, "-DwarningAsError=true", "-o", str(out / f"{module}.olean"), src],
                cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8",
            )
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            found = set()
            for match in re.finditer(
                r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                result.stdout,
            ):
                found.add(match[1])
                axioms = {s.strip() for s in (match[2] or "").split(",") if s.strip()}
                if axioms - STANDARD:
                    raise SystemExit(f"Unexpected axioms for {match[1]}: {axioms - STANDARD}")
            if target not in found:
                raise SystemExit(f"Missing axiom report for {target}")
            reports += len(found)
    print(f"Passed {len(MODULES)} modules and {reports} axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Path to Lean 4.19.0")
    verify(parser.parse_args().lean)
