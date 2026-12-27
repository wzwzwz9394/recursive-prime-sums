# Additional declaration audit

The 1221 Lean source files here match the original successfully compiled source archive byte for byte. SHA-256 of that original source archive is 51a13e863a233f7b7af2a949820959be0d5cdf46ea73311714b164db34eafb53. The supplementary check read the compiled environment at trust level zero, followed the proof term of OMA.S_oeis_a397903.main and recorded each reachable Lean constant with its defining module.

The traversal reached 141167 distinct constants in 4510 modules, including the Lean and Mathlib dependencies. Of these, 24148 constants belong to 1144 modules in this project. Entire source files for those modules total 8514491 bytes. The measurement counts the complete source files. It gives no lower bound on the possible length of other proofs.

ReachedDeclarations.tsv is the complete traversal output. Its first line names the theorem and its module. Subsequent lines contain a constant and its defining module separated by one tab. Each name occurs exactly once. The SHA-256 digest is 06e7000e6d0835eec3027981e898318305b1a3ded9ad48e030e30c4aafdcabbd. Reachable.tsv summarizes the same output by module. Reachable.log records the declaration count and the axiom set. No missing declaration, unsafe declaration or unapproved axiom was accepted.

The independent local traversal used Lean 4.36.0 and the V9 Reachable.lean tool with SHA-256 fe0f43d5159e7b2cc27e5f45a3083ccc1e7cdb1e1f73c669ecdd2d5622ac6872. The implementation reads the imported environment with private definitions available. For each visited constant it follows all expression constants in its type. It follows the proof or value for theorems, definitions and opaque definitions, the constructor and mutual declarations of inductive types, and the reduction rule expressions for recursors. The supplied source replay independently prints the axiom dependencies using Lean's own command.

The final single-thread traversal exited with code zero. TraceRun.log records the run with the local tool path shortened. The traversal used an 8000 MB Lean limit and took 21.098 seconds. It completed on 2026-12-27T15:40:08 UTC+8. The peak resident size was about 7.677 GiB. This is an extra audit after the original module build. The attached output comes entirely from this successful run. A prior run emitted identical bytes but the monitor missed its termination status. Some other attempts hit a memory limit, including one at 8000 MB. Memory usage can vary. The proof build and its built-in axiom reports succeeded separately, without this optional tracer.

The proof term refers to 1012 of the 1081 OAI modules. Source files for these 1012 modules alone total 7219393 bytes. The 77 modules absent from the trace of this theorem may still supply imports, syntax or other elaboration dependencies. All are retained in the build graph.

To check the consistency of the recorded output from the project root, run the following command.

```sh
python3 -B Verification/CheckTrace.py
```

An optional fresh traversal requires a local copy of the same external Reachable.lean utility, which is separate from the proof archive. After the standard Replay.py build through Result, the following command verifies its hash and compares the fresh map of declarations to modules against the recorded one. Set TRACER to the location of the utility.

```sh
python3 -B Verification/CheckTrace.py --tracer "$TRACER"
```

The original theorem, RH and primitive Dirichlet GRH have no unapproved dependencies. The explicit hypotheses of the intermediate Conditional397903.lean are supplied by GoldbachOpenAI.rh and GoldbachOpenAI.grh in Result.lean.
