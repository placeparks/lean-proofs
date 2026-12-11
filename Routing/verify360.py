"""Build and audit the localized exponent-360 result with Lean 4.35.0-rc2.

Use a clean scratch directory and the pinned lean and lake on PATH.
The upstream Mathlib cache is optional. No custom Lean binary is downloaded here.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

PIN = "0f1a66dc3d2ceb5f80d608447a8b6fc637759502"
REPO = "https://github.com/anotb/collatz-density-local.git"
ROOT = Path(__file__).resolve().parent
UPSTREAM = ("Level.Advance.Window", "Level.FixedTime.RowBudget", "Level.FormA.Path")
SEED_MODULES = (
    "Window", "Pack", "Weave", "Project", "Growth", "Core360", "Repair360",
    "Rows360", "Cover360", "Iterate360", "Bridge360", "Seed360",
)
FINAL = ("Density360", "Check360")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, **kwargs):
    print("+", *cmd, flush=True)
    kwargs.setdefault("check", True)
    return subprocess.run(cmd, **kwargs)


def mathlib_inputs(src, targets):
    """Read the transitive Mathlib imports rather than caching all of Mathlib."""
    seen = set()
    imports = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        if name.startswith("Mathlib."):
            imports.add(name)
        elif name.startswith(("Level.", "CollatzPosDens.")):
            path = src / (name.replace(".", "/") + ".lean")
            for dep in re.findall(r"(?m)^(?:public |private |meta )*import ([\w.]+)",
                                  path.read_text(encoding="utf8")):
                visit(dep)

    for dep in targets:
        visit(dep)
    for module in SEED_MODULES:
        for dep in re.findall(r"(?m)^import (Mathlib\.[\w.]+)",
                              (ROOT / (module + ".lean")).read_text(encoding="utf8")):
            visit(dep)
    return sorted(imports)


def verify(out, seed_only):
    # The output directory is fresh. Ignore any .olean next to our sources.
    out.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
    expected = {"Route360.all_seeds"}
    if not seed_only:
        expected.update({"Route360.density", "Check360.statement"})
    modules = SEED_MODULES if seed_only else SEED_MODULES + FINAL
    for module in modules:
        path = ROOT / (module + ".lean")
        proc = run("lean", "-R", ROOT, "-o", out / (module + ".olean"), path,
                   env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                   encoding="utf8", errors="replace", check=False)
        print(proc.stdout, flush=True)
        proc.check_returncode()
        for decl, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
            untrusted = {a.strip() for a in axioms.split(",")} - ALLOWED
            if untrusted:
                raise SystemExit(f"Unexpected axioms for {decl}: {untrusted}")
            expected.discard(decl)
    if expected:
        raise SystemExit(f"No axiom report for {expected}")
    # Replay in separate processes to bound peak memory.
    for module in (("Seed360",) if seed_only else ("Seed360", "Density360", "Check360")):
        run("leanchecker", "-v", module, env=env)
    print("Verified", modules[-1], flush=True)


def main():
    sys.stdout.reconfigure(encoding="utf8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--seed-only", action="store_true")
    parser.add_argument("--no-cache", action="store_true")
    parser.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    work = args.scratch.resolve()
    if args.inside_lake:
        verify(work / ("seed" if args.seed_only else "proof"), args.seed_only)
        return
    work.mkdir(parents=True, exist_ok=True)
    src = work / "upstream"
    if not src.exists():
        run("git", "init", src)
        run("git", "remote", "add", "origin", REPO, cwd=src)
        run("git", "fetch", "--depth=1", "origin", PIN, cwd=src)
        run("git", "checkout", "--detach", PIN, cwd=src)
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=src, text=True).strip() != PIN:
        raise SystemExit("Wrong upstream commit")
    if subprocess.check_output(["git", "status", "--porcelain"], cwd=src):
        raise SystemExit("Use a clean checkout")
    run("lean", "--version", cwd=src)
    targets = ("Level.FormA.Path",) if args.seed_only else UPSTREAM
    if not args.no_cache:
        run("lake", "exe", "cache", "get", *mathlib_inputs(src, targets), cwd=src)
    run("lake", "build", *("+" + mod + ":olean" for mod in targets), cwd=src)
    run("lake", "env", sys.executable, Path(__file__).resolve(), work,
        "--inside-lake", *(["--seed-only"] if args.seed_only else []), cwd=src)


if __name__ == "__main__":
    main()
