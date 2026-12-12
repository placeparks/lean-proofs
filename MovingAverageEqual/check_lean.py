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
    "Equal", "Mean", "Margins", "Injection",
)
REQUIRED = {
    "EqualProcess." + name for name in (
        "windows_iff", "literal_eq", "literal_first_exceedance", "margin", "suffix",
        "conditional_reversal", "finite_witness", "preceding_fails", "moment_cauchy",
        "mean_reversal", "equal_weight_counterexamples",
    )
} | {
    "EqualPairs.conditional_ceiling", "EqualPairs.finite_ceiling",
    "EqualTriples.Mean.mean_reversal", "EqualMargins.separation",
    "EqualGaps.placement", "EqualGaps.injective", "EqualGaps.all_forced",
}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    tool = ap.parse_args().lean
    version = subprocess.check_output([tool, "--version"], cwd=HERE, text=True).strip()
    print(version, flush=True)
    if not re.search(r"version 4\.19\.0\b", version):
        raise SystemExit("Use Lean 4.19.0 as specified in ../lean-toolchain.")
    seen = set()
    with tempfile.TemporaryDirectory(prefix="equal-lean-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        for name in MODULES:
            source = HERE / (name + ".lean")
            if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", source.read_text("utf-8")):
                raise SystemExit(f"Unexpected proof shortcut in {source.name}")
            print(f"Checking {source.name}", flush=True)
            result = subprocess.run(
                [tool, "-j2", "-DwarningAsError=true", "-o", str(Path(build) / (name + ".olean")),
                 source.name], cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8", timeout=120,
            )
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            for theorem, names in AXIOMS.findall(result.stdout):
                extra = {a.strip() for a in names.split(",") if a.strip()} - ALLOWED
                if extra:
                    raise SystemExit(f"{theorem} uses unexpected axioms {extra}")
                seen.add(theorem)
    missing = REQUIRED - seen
    if missing:
        raise SystemExit(f"Missing axiom reports for {sorted(missing)}")
    print(f"Passed {len(MODULES)} Lean modules and {len(seen)} axiom reports.")


if __name__ == "__main__":
    main()
