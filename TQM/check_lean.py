"""Build from source in an empty directory using a pinned Lake environment."""
import argparse
import os
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULES = ("Evidence Clean Assignment Stages Permutation RolloutDP Power Audit "
           "Plan Dominance Legacy Release Program EndToEnd BoundaryRisk Capacity Effort Replay").split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--jobs", type=int, default=3)
    args = cli.parse_args()
    version = subprocess.check_output([args.lean, "--version"], text=True, cwd=HERE)
    if "version 4.19.0," not in version and "version 4.19.0 " not in version:
        raise RuntimeError("Use the Lean toolchain in lean-toolchain")
    print(version.strip(), flush=True)
    print("Fresh project objects. Warnings are errors. Mathlib v4.19.0 required.", flush=True)
    sources = {s: (HERE / (s+".lean")).read_bytes() for s in MODULES}
    deps = {s: set(re.findall(r"(?m)^import (\w+)\s*$", src.decode())) for s,src in sources.items()}
    with tempfile.TemporaryDirectory(prefix="tqm-") as folder:
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([folder, env.get("LEAN_PATH", "")])

        def build(name):
            source = sources[name].decode()
            if re.search(r"\b(sorry|admit|axiom|native_decide)\b|(?m:^\s*unsafe\b)", source):
                raise RuntimeError("Unexpected declaration or proof shortcut in " + name)
            command = [args.lean, "-j2", "-DwarningAsError=true",
                       "-o", str(Path(folder)/(name+".olean")), name+".lean"]
            p = subprocess.run(command, cwd=HERE, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding="utf8", timeout=1200)
            out = p.stdout.strip()
            if p.returncode or (HERE / (name+".lean")).read_bytes() != sources[name]:
                raise RuntimeError(name + "\n" + out)
            checks = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out)
            n = len(checks) + out.count("does not depend on any axioms")
            if name == "Replay":
                if "PASS rollout calibration N=400" not in out:
                    raise RuntimeError(out)
            elif not n or n != source.count("#print axioms"):
                raise RuntimeError("Missing axiom reports in " + name + "\n" + out)
            for ax in checks:
                if {a.strip() for a in ax.split(",")} - ALLOWED:
                    raise RuntimeError(name + " uses " + ax)
            return out, n

        done, running, total = set(), {}, 0
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while len(done) < len(MODULES):
                for name in MODULES:
                    if name not in done and name not in running.values() and deps[name] <= done:
                        running[pool.submit(build,name)] = name
                if not running:
                    raise RuntimeError("Missing module or cycle: " + str(set(MODULES)-done))
                for future in wait(running, return_when=FIRST_COMPLETED).done:
                    name = running.pop(future)
                    out, n = future.result()
                    print(f"\n{name}.lean  sha256 {sha256(sources[name]).hexdigest()}")
                    print(out, flush=True)
                    done.add(name)
                    total += n
    print(f"\nPASS {len(done)-1} proof modules, {total} axiom reports, 1 runtime replay")


if __name__ == "__main__":
    main()
