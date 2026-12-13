# PC-5220 · Strong ETH with non-clock quasienergy spacings

Zongzheng Zhang · Tsinghua University

[Problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5220) · [Analytical proof](submission/proof.md) · [Verification status](submission/verification.md) · [Redacted checks](trace/commands.json)

**Analytical solution candidate. The official Lean verification is incomplete.** We give a fixed alphabet of six algebraic gates, a depth-two open qutrit chain and a computable placement rule. All states of the even charge sector meet a uniform strong-ETH bound for every fixed support size. The quasienergy spectrum there is simple. Of the $(3^L+1)/2$ gaps, exactly $3^{L-1}$ differ from the mean by at least one quarter of the mean.

The key is to put a short, unipotent component in the symplectic action alongside a long Singer orbit. Resolving inversion removes the spectral multiplicity. Every nonzero label in the short component occupies at least one fifth of the chain, so fixed-support probes necessarily see the long orbit. The proof builds on [Tsuji's Singer-cycle circuits](https://arxiv.org/abs/2611.22391).

## Files

* [Gate generator](submission/circuit.py) uses only the Python standard library.
* [Exact checks](submission/exact_checks.py), [direct orbit counts](submission/orbit_checks.py) and [dense circuit matrices](submission/matrix_checks.py) exercise different parts of the proof.
* [Reproduction instructions](submission/verification.md) describe the checks, the [official negative verdict](check_output.txt) for a missing formal proof, and the scope of the analytical result.
* [SHA256SUMS](SHA256SUMS) lists each research file. Run `python -I -B verify.py` after extraction with NumPy and python-flint installed.

## Submission status

This is the analytical submission for expert review. The official checker stopped at its file-presence check because this version has no Lean proof. See the [actual verdict](check_output.txt), [work log](log.md) and [replay](replay.txt). The restricted task files are excluded.

Text and data are offered under CC BY 4.0 and code under Apache-2.0.
