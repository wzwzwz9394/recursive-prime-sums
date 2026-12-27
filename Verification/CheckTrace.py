"""Check the declaration manifest. Optionally rerun the same independent audit."""
import argparse
import collections
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

project = Path(__file__).resolve().parents[1]
verification = project / "Verification"
tracer_hash = "fe0f43d5159e7b2cc27e5f45a3083ccc1e7cdb1e1f73c669ecdd2d5622ac6872"
theorem = "OMA.S_oeis_a397903.main"
allowed = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, detail):
    if not condition:
        raise SystemExit(detail)


def read_manifest(trace, log):
    declarations = {}
    with trace.open(encoding="utf-8") as fd:
        for number, line in enumerate(fd, 1):
            name, module = line.rstrip("\n").rsplit("\t", 1)
            if number == 1:
                require((name, module) == (theorem, "Result"), "Wrong root declaration")
            require(name and module and name not in declarations, "Invalid line " + str(number))
            declarations[name] = module
    require({"GoldbachOpenAI.rh", "GoldbachOpenAI.grh", "A397903.ofRH"} <= declarations.keys(), "Missing analytic dependency")
    require(not {"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat"}.intersection(declarations), "Unexpected declaration")
    report = log.read_text().strip()
    match = re.fullmatch("root=" + re.escape(theorem) + r" declarations=(\d+) axioms=#?\[(.*?)\]", report)
    require(match and int(match.group(1)) == len(declarations), "Missing or inconsistent audit summary")
    axioms = {x.strip() for x in match.group(2).split(",")}
    require(axioms == allowed and axioms <= declarations.keys(), "Check the axiom list")
    return declarations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tracer", type=Path, help="Optional local path to the audited Reachable.lean file")
    options = parser.parse_args()
    subprocess.run([sys.executable, "-B", str(project / "Replay.py"), "--verify-only"], check=True)
    baseline = read_manifest(verification / "ReachedDeclarations.tsv", verification / "Reachable.log")
    bymodule = collections.Counter(baseline.values())
    rows = (verification / "Reachable.tsv").read_text().splitlines()[1:]
    require(dict((mod, int(n)) for mod, n in (r.split("\t") for r in rows)) == bymodule, "Module counts differ")
    print("Recorded audit is consistent for", len(baseline), "declarations in", len(bymodule), "modules.", flush=True)
    if options.tracer is None:
        return
    tracer = options.tracer.resolve(strict=True)
    require(hashlib.sha256(tracer.read_bytes()).hexdigest() == tracer_hash, "Unexpected tracer version")
    lib = project / ".replay/lib"
    require((lib / "Result.olean").is_file(), "Run Replay.py --target Result first")
    version = subprocess.check_output(["lean", "--version"], cwd=project, text=True)
    require("version 4.36.0," in version, "Expected Lean 4.36.0")
    external = sorted((project / ".lake/packages").glob("*/.lake/build/lib/lean"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib] + external)), LEAN_NUM_THREADS="1")
    command = ["lean", "-j1", "-M8000", "--run", str(tracer), "Result", theorem]
    out = project / ".replay/logs/ReachedDeclarations.tsv"
    err = project / ".replay/logs/Reachable.log"
    out.parent.mkdir(exist_ok=True)
    with out.open("w") as stdout, err.open("w") as stderr:
        subprocess.run(command, cwd=project, env=env, stdout=stdout, stderr=stderr, check=True)
    new = read_manifest(out, err)
    require(new == baseline, "The fresh declaration-to-module mapping differs from this archive")
    print("Fresh declaration audit agrees with the recorded output.")


if __name__ == "__main__":
    main()
