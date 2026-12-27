# Recursive prime sums for OEIS A397903

This source tree targets Lean 4.36.0. It checks the statement of [OEIS A397903](https://oeis.org/A397903) as formalized by [Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/beed875e93493a527fb560ec3fb4aa568646a158/statements/oeis-a397903.lean). It is separate from the Left to Solve Lean 4.33.1 submission environment.

## Theorem

Every prime greater than 23 is the sum of two or three **distinct recursive primes**. The recursion starts with 2 and 3. A prime joins the set when it is a sum of at least two distinct members already in the set.

[Final Lean theorem](Result.lean) · [Definition](Statement397903.lean) · [Proof guide in Chinese](Mathematics.md) · [Axiom report](Verification/Result.log) · [Dependency audit](Verification/Reachable.md)

The final proof supplies the two analytic inputs using [GoldbachOpenAI.lean](GoldbachOpenAI.lean). The recorded traversal reached 141,167 declarations and only the axioms `propext`, `Classical.choice` and `Quot.sound`. This release makes no claim of platform acceptance or priority.

## Verification status

All 1221 source modules were compiled on the reference host. See Verification/Result.log for the final declaration and axiom audit.

## Statement correspondence

The first nine primes end at 23. Thus the primes indexed by $n>9$ are exactly the primes greater than 23. The formal definition starts with 2 and 3, and permits construction from a finite set of at least two already recursive primes. A finite set counts each prime once. Since a permitted representation has at least two terms, the minimum equals two or three precisely when a two- or three-element representation exists.

The official Git blob is a8660bcbf6eb6b4988b8237bd550340868f3ff10 and the SHA-256 of that file is 0918cf845a4a397f2028cbbc7bb74a2e734b8ca7ba7d66d43f3f74dc99221163. Statement397903.lean retains the original import, namespace and inductive definition. Result.lean uses the same theorem name and statement in that namespace. Joining the original prefix and the final declaration through its proof introducer yields SHA-256 a595ea149416a63712a16bd9c53a2d6ea6cb28f6d82f41eb3b09b28013482087. The official unfinished proof is never imported. Replay.py checks the bytes and can compare them with a read-only copy of the official source.

## Independent replay

Use a fresh copy of this directory with Python 3.9 or later, Git, Elan and Lake available. The Lean toolchain and Mathlib revision are fixed in lean-toolchain and lake-manifest.json. Mathlib is pinned at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. To audit the included source files and compare the official declaration, run the following commands.

```sh
python3 -B Replay.py --verify-only --original Verification/Official.txt
python3 -B Verification/CheckTrace.py
```

The [official statement](Verification/Official.txt) is stored as text outside the proof imports. The commands above verify the source and saved records offline. To compare against a fresh copy from GitHub, run

```sh
curl -fL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/beed875e93493a527fb560ec3fb4aa568646a158/statements/oeis-a397903.lean -o Official.txt
python3 -B Replay.py --verify-only --original Official.txt
```

The following commands obtain the pinned Mathlib build dependencies and compile the supplied source modules serially. No previously compiled Goldbach or number theory modules are needed. The command can be repeated to continue using successful local checkpoints identified by the source, its dependencies and the toolchain.

```sh
lake exe cache get
python3 -B Replay.py --target Finite397903
python3 -B Replay.py --target Assembly
python3 -B Replay.py --target Fourier397903
python3 -B Replay.py --target Conditional397903
python3 -B Replay.py --target Result
```

Replay.py invokes Lean with one worker and a 6000 MB limit for dependencies, then a 6400 MB limit for Result.lean. In the original verification the final file exceeded a 6000 MB trial limit and passed under 6400 MB. During that run, a subset of smaller dependencies was compiled with a lower 3348 MB limit.

The final command also builds the earlier stages if they were omitted. A separate ordinary Lake layout is included for convenience. The serial direct Lean build is the reference procedure. Per-module logs from a fresh run go to .replay/logs. Remove .replay or choose a fresh source copy for a clean rebuild. Each proof certificate is checked by Lean. No external prime table, solver or arithmetic oracle is required.

See Mathematics.md for a detailed mathematical proof in Chinese and Verification for the reference run.

The supplementary declaration audit is in Verification/Reachable.md. Its full trace and counts by module are included.

## Structure of the argument

* Finite397903.lean certifies the restricted triple statement for primes strictly between 23 and 1,100,000,000. A sieve deletes 11, 13 and 23. A shifted-mask test forces unequal small summands. In the higher rows the two summands lie in disjoint ranges.
* Recovery.lean uses strong induction to pass from triples of distinct admissible ordinary primes to triples of recursive primes. Its small bases include $17=2+3+5+7$.
* BadPairs.lean covers all repeated summands and all forbidden coordinates by twelve images, each of size at most $N+1$. RestrictedCoefficient.lean bounds the extra contribution by $12(N+1)(\log N)^3$ in addition to the existing nonprime contribution.
* Assembly.lean uses a nearby prime and the sieve in the middle range. Above $132000000000000$ the total excluded weight is at most $0.0022N^2$. Fourier397903.lean extracts a lower bound strictly greater than $0.00285N^2$ from the major and minor arcs.
* Conditional397903.lean obtains the two analytic inputs from ordinary RH and GRH for primitive Dirichlet characters. These two assumptions are explicit at that stage. Result.lean supplies them from GoldbachOpenAI.lean. The latter imports the corresponding formal proof via the OAI modules. The required statement covers all zeros in the open critical strip.

## Sources and attribution

The conjecture is due to Yves Debeuret. The problem metadata attributes the text to the OEIS Foundation under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) and the formal statement rewrite to Left to Solve. Source and attribution are retained here. The reduction to primes outside 11, 13 and 23 follows the idea of [jh005479-sudo in PR 163299](https://github.com/lefttosolve2/open-math-agents/pull/163299). The proof of the induction direction here is independent.

The proof uses Elliot Glazer and contributors' [ternary Goldbach development](https://github.com/elliotglazer/ternary-goldbach/tree/bfc85f92f9b4bb369dd488316342444b3da4a666), pinned to the indicated commit. This incorporates work by Charlie Reams and other earlier authors. The [analytic proofs](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) are included through [Mark Vladimir Prizmic's Lean 4.36 port](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda/OAI). Upstream Apache-2.0 and MIT terms and notices are retained in LICENSE, NOTICE and THIRD_PARTY. Header references to Glazer/LICENSE, Glazer/NOTICE and Glazer/THIRD_PARTY in adapted files refer to those same files at this tree's root. The new contributions in this release use [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and [THIRD_PARTY](THIRD_PARTY) for attribution and third-party terms.

Verification/Upstream.tsv identifies every included unmodified Lean source from the pinned Goldbach archive by Git blob hash and path. Verification/Modules.tsv contains the replay graph, source hashes and Lean options. The Goldbach challenge stub, its registered concluding theorem and unrelated modules are excluded. There are no bundled build objects or dependency caches.
