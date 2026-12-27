"""Check source provenance and independently replay A397903 with Lean 4.36.
The only executable used for compilation is the selected Lean toolchain."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys
root = Path(__file__).resolve().parent
os.chdir(root)

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def git_hash(payload):
    return hashlib.sha1(b"blob " + str(len(payload)).encode() + bytes([0]) + payload).hexdigest()

def check(condition, message):
    if not condition:
        raise SystemExit(message)

def verify(original):
    for row in Path("SHA256SUMS").read_text().splitlines():
        h, path = row.split("  ", 1)
        check(digest(path) == h, "Source digest mismatch for " + path)
    table = Path("Verification/Upstream.tsv").read_text().splitlines()[1:]
    for row in table:
        h, path = row.split("\t")
        check(git_hash(Path(path).read_bytes()) == h, "Git blob mismatch for " + path)
    prefix = Path("Statement397903.lean").read_bytes()
    suffix = b"end OMA.S_oeis_a397903\n"
    check(prefix.endswith(suffix), "Statement namespace mismatch")
    final = Path("Result.lean").read_bytes()
    check(b"namespace OMA.S_oeis_a397903\n" in final, "Theorem namespace mismatch")
    header = final[final.index(b"theorem main"):final.index(b"  exact A397903.ofRH")]
    shared = prefix[:-len(suffix)] + header
    expected = "a595ea149416a63712a16bd9c53a2d6ea6cb28f6d82f41eb3b09b28013482087"
    check(hashlib.sha256(shared).hexdigest() == expected, "Definition or target text changed")
    if original:
        ref = Path(original).read_bytes()
        check(git_hash(ref) == "a8660bcbf6eb6b4988b8237bd550340868f3ff10", "Original Git blob mismatch")
        check(hashlib.sha256(ref).hexdigest() == "0918cf845a4a397f2028cbbc7bb74a2e734b8ca7ba7d66d43f3f74dc99221163", "Original SHA-256 mismatch")
        check(ref.startswith(shared), "Original prefix or theorem statement differs")
    manifest = json.loads(Path("lake-manifest.json").read_text())
    revs = {p["name"]: p["rev"] for p in manifest["packages"]}
    check(revs["mathlib"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "Unexpected Mathlib revision")
    print("Source checks passed for", len(table), "upstream modules and the literal original declaration.", flush=True)

def build(target):
    tool = "lean"
    version = subprocess.check_output([tool, "--version"], text=True)
    check("version 4.36.0," in version, "Expected Lean 4.36.0")
    print(version.strip(), flush=True)
    out = root / ".replay"
    lib = out / "lib"
    logs = out / "logs"
    logs.mkdir(exist_ok=True, parents=True)
    external = sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean"))
    check(any((path / "Mathlib.olean").is_file() for path in external), "Fetch the pinned Mathlib cache first")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib] + external)), LEAN_NUM_THREADS="1")
    table = Path("Verification/Modules.tsv").read_text().splitlines()[1:]
    plan = {}
    for row in table:
        name, implicit, sha, deps = row.split("\t")
        plan[name] = (implicit, sha, deps.split())
    visited = {}
    def make(name):
        if name in visited:
            return visited[name]
        implicit, sha, deps = plan[name]
        rel = Path(*name.split(".")).with_suffix(".lean")
        check(digest(rel) == sha, "Lean source changed for " + name)
        dep_hashes = [make(dep) for dep in deps]
        key = hashlib.sha256(repr((sha, implicit, dep_hashes, version, digest("lake-manifest.json"))).encode()).hexdigest()
        dst = lib / rel.with_suffix(".olean")
        stamp = dst.with_suffix(".checked")
        log = logs / (name + ".log")
        if not (dst.is_file() and stamp.is_file() and stamp.read_text() == key and log.exists()):
            dst.parent.mkdir(parents=True, exist_ok=True)
            stamp.unlink(missing_ok=True)
            limit = "-M6400" if name == "Result" else "-M6000"
            cmd = [tool, "-j1", limit, "-DautoImplicit=" + implicit, "-R", ".", "-o", str(dst), str(rel)]
            print(len(visited)+1, name, flush=True)
            with log.open("w") as fd:
                result = subprocess.run(cmd, env=env, stdout=fd, stderr=subprocess.STDOUT)
            text = log.read_text()
            if result.returncode or not dst.is_file() or "sorryAx" in text or "declaration uses 'sorry'" in text:
                print(text[-4000:], file=sys.stderr)
                raise SystemExit("Lean failed on " + name)
            stamp.write_text(key)
        visited[name] = key
        return key
    make(target)
    print("Checked", len(visited), "modules for", target)
    info = (logs / (target + ".log")).read_text()
    print(info)
    if target == "Result":
        for decl in ("GoldbachOpenAI.rh", "GoldbachOpenAI.grh", "OMA.S_oeis_a397903.main"):
            match = re.search(re.escape("'" + decl + "' depends on axioms:") + r"\s*\[([^\]]*)\]", info)
            check(match is not None, "Missing axiom report for " + decl)
            names = {x.strip() for x in match[1].split(",") if x.strip()}
            check(names <= {"propext", "Classical.choice", "Quot.sound"}, "Unexpected axiom for " + decl)
        print("The final theorem and the two analytic inputs use only the standard Lean axioms.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--original", help="Optional unmodified official statement file, read only as data")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--target", default="Result", choices=["Finite397903", "Assembly", "Fourier397903", "Conditional397903", "Result"])
    args = parser.parse_args()
    verify(args.original)
    if not args.verify_only:
        build(args.target)
