# Reading the PC-5220 formalization

The final declaration of [Solution.lean](submission/Solution.lean) is `exists_localFloquet_strongETH_nonclock`. The file imports Mathlib and contains the definitions used by the problem. Look up each declaration by name in that file. The problem asks for existence over all sufficiently large sizes and all fixed support bounds, including disconnected supports.

## Witness and bounds

The argument uses a one-dimensional open chain of qutrits with a nonconstant charge modulo two. The target sector has charge zero. For every $L\ge2$ the dimension $D=(3^L+1)/2$ is at least $2^L$. The proof supplies a strictly ordered spectrum with a complete orthonormal sector basis. At least half the circular gaps differ from their mean by at least one quarter of that mean. For support size at most $\ell$ the common error bound used for the diagonal and off-diagonal estimates is $8\cdot3^\ell(5/6)^L$. This tends to zero at fixed $\ell$.

The [analytical proof](analysis/proof.md) separately derives a sharper decay estimate and the exact gap histogram. Those refinements go beyond the registered theorem. The formal argument needs only the positive fraction of deviating gaps. It uses a quadratic constraint on a power of the Floquet operator to rule out two consecutive nearly regular gaps.

## Proof dependencies

| Declarations | Role |
|---|---|
| `six_valid`, `wall_local`, `wall_moves` | Verify the six algebraic unitary gates, disjoint supports within each of the two layers, radius one, conserved charge and exact Weyl covariance. |
| `exists_modes`, `candidate_exists`, `search_words`, `computed_coefficients` | Construct finite certificates, show totality of the search and prove computability of the actual placement list. |
| `freq_primitive`, `freq_mode`, `good_word` | Show that every successful search gives a root of the required order. |
| `sweep_edge`, `frame_period`, `obs_signal`, `synth_bijective` | Interlace two time slices of a recurrence and prove the resulting map is an additive equivalence intertwining the two-layer update with its normal form. |
| `normal_cover`, `simple_from_samples`, `ordered_of_cover` | Count the available orbit samples, use the commutant to exclude repeated eigenvalues within a sector, then order the phases. |
| `fixed_cut`, `full_support`, `orbit_estimate`, `uniform_from_tracks` | Exclude nonzero short labels on small supports, bound the fourth moment of each long orbit and control every normalized local observable. |
| `split_gaps`, `criterion`, `wall_criterion`, `all_lengths` | Assemble the uniform constants and remove the remaining hypotheses for the constructed family. |

## How the search and normal form work

Write $N=3^{L-1}+1$. The formal search enumerates codes of pairs of finite ternary words. One word supplies the gate coefficients. The other supplies a periodic sequence $t$ of period dividing $N$ with $t(0)=1$. The reciprocal recurrence must annihilate both $t$ and the constant sequence. The search also checks $\sum_{j=0}^{N-1}t(i+kj)=0$ for each residue $i$ and each $0<k<N$.

Existence follows by taking a linear coordinate of powers of an element of order $N$. Conversely, the Fourier transform has a nonzero coefficient since $t(0)=1$. The stride tests exclude every frequency whose order is a proper divisor of $N$, because $N=1$ in characteristic three. The recurrence therefore vanishes at a primitive root $\zeta$.

The signal $x+n y+\lambda(\zeta^n u)$ encodes a two-dimensional unipotent block and the long field orbit. The interlaced slices turn the time shift into the actual brickwork action. To verify injectivity, a zero chain forces a zero signal tail. Comparing terms $N$ steps apart recovers $y$. Differences of consecutive terms then determine $u$, since powers of $\zeta$ span the field and $\lambda(1)=1$. The remaining constant gives $x$. Equal cardinalities now give an equivalence.

The [Python recipe](analysis/circuit.py) searches reciprocal polynomials directly. The two algorithms can select different valid coefficients. The Lean witness uses the same layer rule even at lengths zero and one, where the Python routine returns an empty circuit. Charge conservation holds at every length. The spectral and ETH assertions begin at length two. No efficient runtime for the classical search is claimed.

## Reproduction

Use the [registered PC-5220 package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-005220) and its Lean 4.35.0 environment. With `VERIFIER` pointing to the package's verifier directory and the current directory at this repository root, run

```sh
python3 -I -B "$VERIFIER/check.py" submission
```

Compare the returned JSON with [check_output.txt](check_output.txt). The elapsed time varies. The official comparator checks the submitted statement against the challenge and replays the proof. The [axiom report](trace/axioms.txt) records additional checks on the same bytes under the temporary module name `Candidate`. The restricted package, compiled caches, and authentication data are excluded from this repository.
