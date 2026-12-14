# PC-5220 work log

Zongzheng Zhang, Tsinghua University. OpenAI Codex (GPT-6) assisted with research, proof development, checking and drafting.

## 2026-12-14 · Original analytical release (v1.0.0)

* Reviewed [PC-5220](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5220), the [registered task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-005220) and [Tsuji's paper](https://arxiv.org/pdf/2611.22391). Checked the repository for related public submissions. No PC-5220 issue was found at the time of the search.
* Compared the near-clock Singer construction with the required positive density of anomalous gaps. Constructed a ternary reciprocal polynomial with a double root at one and a long irreducible factor. Checked separately that the short labels stay spatially extended in the actual brickwork order.
* Calculated the inversion-sector spectrum by restricting to eigenvalues of a fixed Weyl. Checked simplicity a second way by counting fixed labels of signed powers. The analytical result gives exactly 3^(L-1) gaps at least one quarter away from the mean in normalized units.
* Ran `python -I -B exact_checks.py` for lengths 2 through 14. For lengths through 7, explicitly summed the fixed-label counts of every signed power.
* Ran `python -I -B matrix_checks.py`. An initial threshold of 1/3 starting at length 2 failed. The three-tick gap has normalized length 5/4 there. Changed the threshold to 1/4 and checked the exact formula including the equality case. Repeated the dense tests with trace-norm optimization over all one-site observables through length 6 and two-site observables through length 4. At length 6 the even dimension is 365 and 243 gaps meet the threshold.
* Ran `python -I -B orbit_checks.py`. Enumerated every nonzero label up to length 5, all pair sums on a long orbit through length 7 and the gap arithmetic for both phase offsets through length 100.
* Ran the official verifier, which reported the missing Lean file. The analytical proof has not undergone kernel verification. The original command excerpts are in [trace/commands.json](trace/commands.json). This version stages the scripts in the submission directory and repeats the official file check against that directory. The complete local scientific replay is in [replay.txt](replay.txt).
* Reproduce the three scientific checks from the repository root with `python -I -B verify.py` on CPython 3.12, NumPy 2.3.5 and python-flint 0.9.0. The original verifier is available from the gated task package.

## 2026-12-14 · Formal follow-up to #839

* Built the spectral and local-observable estimates first, then replaced their conditional hypotheses with explicit gates, charge preservation, the two-layer covariance and computability proofs. The intermediate 61-module check alone did not settle the target.
* Used finite words and a Fourier certificate to exhibit a computable family. Used the interlaced time slices of the linear recurrence to prove the normal form. See [the guide](FORMAL.md) for details.
* Checked the time-slice formula independently by modular arithmetic, including 864 transitions and full rank at lengths 2 through 10. A server interruption delayed the final eight modules. Fixed the zero-site simplification and the implicit parameter of the extension-degree lemma on resuming the build.
* Assembled 76 modules into one Mathlib file, audited the final theorem and four intermediate declarations, then submitted the identical bytes to the unmodified registered checker in a network-isolated Linux environment with Lean 4.35.0. The [recorded output](check_output.txt) is from the local run. The [formalization record](trace/formal.json) contains selected commands, failures and outputs.
* Moved the analytical material to `analysis/`. Only `submission/Solution.lean` is passed to the verifier. The exact gap count and sharper rate remain separate analytical results. OpenAI Codex (GPT-6) assisted throughout.
