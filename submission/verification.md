# What has and has not been checked

The [analytical proof](proof.md) addresses the [registered PC-5220 question](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5220) for all chain lengths starting at two. The public catalog was checked on 2026-12-14, China time. The record was open and listed no community solutions. This is a report of a search, not a priority guarantee.

## Registered machine checker

The [official task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-005220) registers a Lean theorem named `exists_localFloquet_strongETH_nonclock`. The official V1 verifier needs a complete `Solution.lean` and a specific Linux Lean 4.35.0 environment. There is no completed Lean formalization here. The actual [negative verdict](../check_output.txt) was returned at the missing-file check before invoking Lean. It supplies no mathematical judgment of the paper. No L4 or machine-verified result is claimed. The local machine also lacked the checker's prebuilt environment. The task package and its verifier have been kept out of these materials.

| Requirement | Location in the proof |
|---|---|
| Fixed open boxes, alphabet, depth, computable placements | Sections 2 and 3, $d=1$, $q=3$, depth 2, radius 1, [recipe](circuit.py) |
| Nonconstant cyclic charge, preservation of every sector | Section 2, $m=2$, charges $(0,0,1)$ and target zero |
| Exponentially large sector for all $L\ge2$ | Section 2, $D_L\ge 2^L$ |
| Ordered simple spectrum and circular gaps | Section 4, formula (4) and the histogram, including rotation and wraparound |
| Uniform diagonal and off-diagonal estimates | Sections 3.2 and 5, formula (1) |

## Independent finite-size tests

These are separate scientific checks, not the official verifier.

* [Exact finite-field calculations](exact_checks.py) use FLINT to build the actual $2L$ by $2L$ brickwork matrix over $\mathbb F_3$ from the local update rule. For every $2\le L\le14$ they recompute the characteristic polynomial, irreducibility, root order, symplecticity, fixed line, Jordan component, period and support of every nonzero label in the short plane. For $2\le L\le7$ they sum the fixed-label counts of both signs over all powers. [Output](exact-output.txt).
* [Orbit checks](orbit_checks.py) directly enumerate every nonzero physical Pauli label through length 5. They project a seed using $M^3-I$ and enumerate every ordered sum on its long orbit through length 7. They verify both possible gap offsets by integer arithmetic through length 100. [Output](orbit-output.txt).
* [Dense matrices](matrix_checks.py) build the actual complex gates in the charge basis. They check unitarity and sector preservation, check Weyl conjugation on generators through length 4, and diagonalize both sectors through length 6. For the even sector they compare the gaps to the exact tick counts, including wraparound. They also optimize the matrix-element error over the entire operator norm unit ball by computing the trace norm of each reduced transition matrix after subtraction of the diagonal sector mean. This includes all site choices for one site through length 6 and for two sites through length 4. These matrix checks are floating-point diagnostics. [Output](matrix-output.txt).

## Corrections and limits

An early run used $\epsilon=1/3$ starting at length two. The three-tick gap then equals $5/4$ in mean-spacing units and missed that threshold. The proved threshold $\epsilon=1/4$ includes equality and works for all $L\ge2$. The failed test and corrected runs appear in the [redacted command excerpt](../trace/commands.json).

An exhaustive classical polynomial search can take a long time. The algorithm halts by the finite-field existence proof. Neither a polynomial running-time guarantee for the recipe nor efficient diagonalization is required. The circuit itself has depth two at every size. The root-of-unity spectrum is deliberate. Random spectral statistics and thermalization outside the specified sector are separate questions.

## Reproduction

Use CPython 3.12 with NumPy 2.3.5 and python-flint 0.9.0. From the repository root run

```sh
python -I -B verify.py
python -I -B submission/circuit.py 6
```

The first command checks [the manifest](../SHA256SUMS) and runs the three independent test suites. The second emits the layer list for six sites. None of these commands submits anything.
