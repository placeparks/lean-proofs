"""Build from sources in a fresh directory and check the reported axiom sets."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = (
    "Process", "Windows", "Words", "Early", "Loss", "Tail", "ShortTail",
    "Survival", "Chart", "Convergence", "FirstAlarm", "Pairs", "Conclusion",
    "Equal", "Mean", "Margins", "Injection", "Memory",
)
REAL_MODULES = (
    "RealWeights", "Evolution", "Forget", "Split", "Comparison", "Constants",
    "Good", "Reversal", "RealTail", "RealMean", "RealPairs", "Noise",
    "NoiseLaw", "GaussianChart", "Uniform", "Coordinates", "Pivotal",
    "Product", "Alarm", "Boundary",
)
REQUIRED = {
    "EqualProcess." + name for name in (
        "windows_iff", "literal_eq", "literal_first_exceedance", "margin", "suffix",
        "conditional_reversal", "finite_witness", "preceding_fails", "moment_cauchy",
        "mean_reversal", "equal_weight_counterexamples", "memory_bound", "start_count",
    )
} | {
    "EqualPairs.conditional_ceiling", "EqualPairs.finite_ceiling",
    "EqualTriples.Mean.mean_reversal", "EqualMargins.separation",
    "EqualGaps.placement", "EqualGaps.injective", "EqualGaps.all_forced",
}
REAL_REQUIRED = {
    "EqualSmooth." + name for name in (
        "good_short", "good_long", "reversed_ratio", "real_reversals", "Reverses.strict",
        "analytic_counterexamples", "gaussian_reversals", "equal_weight_gaussian",
        "coordinate_effect", "normalized_pass", "uniform_reversals",
    )
} | {
    "EqualRealPairs.conditional_ceiling", "EqualRealPairs.alarm_ceiling",
    "EqualLimit.moment_eq", "EqualBounded.uniform_count", "EqualBounded.perturb_noAtoms",
    "EqualProduct.survival_eq", "EqualProduct.alarm_eq", "EqualSmooth.boundary",
}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    ap.add_argument("--mathlib", action="store_true",
                    help="also check real laws, using Mathlib v4.19.0 from lake env")
    args = ap.parse_args()
    tool = args.lean
    modules = MODULES + (REAL_MODULES if args.mathlib else ())
    required = REQUIRED | (REAL_REQUIRED if args.mathlib else set())
    version = subprocess.check_output([tool, "--version"], cwd=HERE, text=True).strip()
    print(version, flush=True)
    if not re.search(r"version 4\.19\.0\b", version):
        raise SystemExit("Use Lean 4.19.0 as specified in ../lean-toolchain.")
    seen = set()
    with tempfile.TemporaryDirectory(prefix="equal-lean-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        if args.mathlib:
            if not os.environ.get("LEAN_PATH"):
                raise SystemExit("Run lake env python -B check_lean.py --mathlib.")
            env["LEAN_PATH"] += os.pathsep + os.environ["LEAN_PATH"]
        for name in modules:
            source = HERE / (name + ".lean")
            if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", source.read_text("utf-8")):
                raise SystemExit(f"Unexpected proof shortcut in {source.name}")
            print(f"Checking {source.name}", flush=True)
            result = subprocess.run(
                [tool, "-j2", "-DwarningAsError=true", "-o", str(Path(build) / (name + ".olean")),
                 source.name], cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8", timeout=600,
            )
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            for theorem, names in AXIOMS.findall(result.stdout):
                extra = {a.strip() for a in names.split(",") if a.strip()} - ALLOWED
                if extra:
                    raise SystemExit(f"{theorem} uses unexpected axioms {extra}")
                seen.add(theorem)
    missing = required - seen
    if missing:
        raise SystemExit(f"Missing axiom reports for {sorted(missing)}")
    print(f"Passed {len(modules)} Lean modules and {len(seen)} axiom reports.")


if __name__ == "__main__":
    main()
