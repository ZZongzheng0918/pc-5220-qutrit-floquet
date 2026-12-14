# PC-5220 · Uniform strong ETH with non-clock quasienergy spacings

Zongzheng Zhang · Tsinghua University

[Problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5220) · [Lean proof](submission/Solution.lean) · [Proof guide](FORMAL.md) · [Checker output](check_output.txt) · [Issue #839](https://github.com/OpenRSI-Foundation/physics-commons/issues/839)

A depth-two circuit on an open chain of qutrits has a simple spectrum in the even charge sector. For each $L\ge2$ at least half its circular gaps deviate from the mean by at least one quarter of the mean. Every norm-one observable on at most $\ell$ sites satisfies the same diagonal and off-diagonal error bound $8\cdot 3^\ell(5/6)^L$, uniformly over all sites and eigenstates.

Six algebraic gates realize a linear evolution over the field of three elements. A long orbit controls matrix elements. A second component of period three changes the spacing pattern. The construction adapts [Tsuji's Singer-cycle method](https://arxiv.org/abs/2611.22391).

## Verification

The [registered verifier](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-005220) was run locally on the single file in `submission/`. Its [verdict](check_output.txt) covers the whole registered existence theorem. For the Lean environment, proof dependencies and reproduction commands, see [FORMAL.md](FORMAL.md).

The [analytical argument](analysis/proof.md) also derives an exact gap histogram and a sharper asymptotic error estimate. These additional refinements were not submitted as Lean targets. The [finite-size checks](analysis/verification.md) include a direct comparison of the time-slice construction with the Python circuit.

With CPython 3.12, install [the dependencies](requirements.txt) and run

```sh
python -I -B verify.py
python -I -B analysis/circuit.py 6
```

The first command verifies file hashes, checks the recorded verdict and replays the four finite-size tests. The second prints a circuit at length six. Running the Lean comparator requires the registered task environment separately.

The [work log](log.md) and [redacted formalization record](trace/formal.json) document AI assistance, errors, corrections and test outputs. The original [analytical submission](https://github.com/ZZongzheng0918/pc-5220-qutrit-floquet/tree/v1.0.0) remains available with its missing-file verdict.

Text and data are offered under CC BY 4.0 and code under Apache-2.0.
