# Nonuniform quasienergy gaps and uniform strong ETH in a depth-two qutrit circuit

**Zongzheng Zhang** · Tsinghua University
Analytical solution candidate for [Physics Commons PC-5220](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5220)

## Abstract

We construct two layers of nearest-neighbor and endpoint gates on each open qutrit chain. The even sector of a fixed on-site involution has simple spectrum and dimension $(3^L+1)/2$. Exactly $3^{L-1}$ circular gaps in this sector differ from the mean by at least one quarter of the mean. Every fixed-support operator of norm at most one has all its eigenbasis entries within $O_\ell(3^{-L/4})$ of the sector thermal entries, including off-diagonal entries and disconnected supports. The construction uses six algebraic gate labels. A two-dimensional unipotent component of the action on Pauli labels changes the spectrum. All its nonzero labels have extensive support, so it cannot be isolated by a local observable.

## 1. Claim and context

We use the public problem's normalization in turns, so that a gap of one turn divided by the sector dimension has normalized size one. The only sector restriction is total charge zero modulo two. Throughout $L\ge2$, put
$$
 Q=3^{L-1},\qquad N=Q+1,\qquad D_L=(3Q+1)/2=3N/2-1 .
$$
The on-site basis has charges $(0,0,1)$. Write $P_L$ for the full charge-zero projector. Our bounds hold for any orthonormal Floquet eigenbasis $(\psi_j)$ of this sector. For every operator $O$ of norm at most one on at most $\ell$ sites,
$$
 \left|\langle\psi_j|O|\psi_k\rangle
   -\delta_{jk}\frac{\operatorname{Tr}(P_L O)}{D_L}\right|
 \le b_\ell(L),
 \qquad
 b_\ell(L)=
 \begin{cases}
 2 & L\le 5\ell,\\
 3^\ell\left[(9Q/N^2)^{1/4}+1/(3Q+1)\right] & L>5\ell .
 \end{cases}                                                    \tag{1}
$$
For each fixed $\ell$ this tends to zero. We may take the growth constant $g=2$, the gap threshold $\epsilon=1/4$, the fraction $\delta=1/2$ and $L_0=2$. In fact the fraction tends to $2/3$.

[Naoto Tsuji, arXiv:2611.22391](https://arxiv.org/abs/2611.22391), Sections III–IV and VI, constructs qubit Singer circuits and identifies the question of nonuniform spacings. We adapt the reciprocal-polynomial brickwork construction in that work to odd characteristic. We place a repeated root at one alongside the long orbit. We give the spectral and matrix-element arguments below so they do not depend on extending the qubit ETH theorem to this new case. This family has rigid rational spectral structure. The gap condition here does not require random-matrix statistics.

## 2. The gate alphabet and a computable placement rule

Use arithmetic in $\mathbb F_3$, with $\omega=e^{2\pi i/3}$. In formulas for exponents, $1/2$ is the element $2$ of the field. First work in an auxiliary basis $|t\rangle$, $t=0,1,2$. Inversion $R_1|t\rangle=|-t\rangle$ is diagonal in the ordered basis
$$
 |0\rangle,\quad (|1\rangle+|2\rangle)/\sqrt2,\quad
 (|1\rangle-|2\rangle)/\sqrt2 .
$$
This ordered basis is the physical charge basis. Every gate below is expressed in it by the same on-site change of basis, as in [matrix_checks.py](matrix_checks.py). This is a specification of gate entries and adds no layers. Let $R=R_1^{\otimes L}$. Then $P_L=(I+R)/2$. Since $\operatorname{Tr}R=1$ the stated sector dimension follows. It is at least $2^L$ for $L\ge2$.

For $a\in\mathbb F_3$ use the gate matrices
$$
 G_a |u,v\rangle=|v,u+a v\rangle,\qquad E_a=D_a F,\qquad
 F_{s,t}=\omega^{st}/\sqrt3,\quad D_a|s\rangle=\omega^{a s^2/2}|s\rangle .
$$
The first is a permutation, the second a product of two unitaries. All entries are algebraic. These gates commute with inversion on their supports. Thus the circuit commutes with both charge projectors.

Let $n=L-1$. Choose a monic irreducible polynomial $h$ of degree $2n$ with a root of order $N=3^n+1$. Indeed a cyclic multiplicative group $\mathbb F_{Q^2}^\times$ has such an element $\zeta$. Its degree is exactly $2n$. For $1\le j\le n$, $3^j-1<N$, and for $n<j<2n$, $3^j\equiv -3^{j-n}\pmod N$ cannot be 1. Also $3^{2n}\equiv1\pmod N$. The Frobenius conjugates pair by inversion since $\zeta^Q=\zeta^{-1}$. Hence $h$ is reciprocal with constant term one.

Use the coefficients of
$$
 f(X)=(X-1)^2 h(X)
   = X^{2L}+1+\sum_{i=1}^{L-1} a_i(X^i+X^{2L-i})+a_L X^L .       \tag{2}
$$
For an unambiguous algorithm enumerate the $n$ free low-to-middle coefficients of the reciprocal $h$ lexicographically. Require $X^N=1\bmod h$ and $\gcd(h,X^{N/p}-1)=1$ for every prime divisor $p$ of $N$. These finite tests force every root to have order $N$ and degree $2n$, so the first accepted polynomial suffices. Trial division and polynomial arithmetic give a total algorithm. No efficiency assumption on the classical recipe is needed.

Place gate $i$ on sites $i,i+1$ with matrix $G_{a_i}$ for $1\le i<L$. Gate $L$ is $E_{a_L}$ on site $L$. Apply odd gates and then even gates. Each layer has disjoint supports, with range one, on the open one-dimensional box. Use empty circuits for $L=0,1$. The [executable recipe](circuit.py) uses zero-based coordinates in its output.

## 3. The exact action on Pauli labels

Write $X(x)|t\rangle=|t+x\rangle$ and $Z(z)|t\rangle=\omega^{z\cdot t}|t\rangle$ on the chain. The Weyl operators are
$$
 W(x,z)=\omega^{x\cdot z/2} X(x) Z(z).
$$
Their labels form $V=\mathbb F_3^{2L}$ with alternating form $[v,v']=z\cdot x'-x\cdot z'$. They multiply by adding labels and multiplying by $\omega^{[v,v']/2}$. They satisfy $W(v)^\dagger=W(-v)$ and form an orthogonal basis with trace zero except at zero. Inversion takes $W(v)$ to $W(-v)$.

For the period $U$ the conjugation $U W(v) U^\dagger=W(Mv)$ has **no label-dependent phase**. Direct substitution gives, for gate $i<L$,
$$
 (x_i,x_{i+1})\mapsto(x_{i+1},x_i+a_i x_{i+1}),\qquad
 (z_i,z_{i+1})\mapsto(z_{i+1}-a_i z_i,z_i)
$$
and for the endpoint $(x_L,z_L)\mapsto(-z_L,x_L-a_L z_L)$. These formulas preserve the alternating form.

### 3.1 Characteristic polynomial

To compute the characteristic polynomial one may apply gates in descending order $L,L-1,\ldots,1$. A cyclic permutation of a product of invertible matrices is a similarity. Nonadjacent gates commute. All orders of the chain are related by these operations. To see this, view the order on a circle and induct on the number of gates. The last gate can slide past every gate except its predecessor. After removing it, each neighboring interchange allowed on the shorter circle can be lifted by first sliding the last gate clear of the pair. After the shorter circle has the desired order the last gate can slide into any gap without crossing its predecessor. The cases of one or two gates are immediate.

For the descending sweep the formal eigenvalue equations for eigenvalue $X$ are
$$
 Xx_1=-z_L,\qquad Xx_i=x_{i-1}-a_{i-1}z_L\ (2\le i\le L),
$$
$$
 Xz_1=x_L-\sum_{i=1}^L a_i z_i,\qquad Xz_i=z_{i-1}\ (2\le i\le L).
$$
Over $\mathbb F_3(X)$ eliminate the $x_i$ with pivots $X$, and eliminate $z_1,\ldots,z_{L-1}$ with unit pivots. Then $z_i=X^{L-i}z_L$ and
$$
 x_L=-\left(X^{-L}+\sum_{i=1}^{L-1}a_i X^{-(L-i)}\right)z_L .
$$
The last coefficient times $X^L$ is (2), with sign fixed by monicity. This computes the determinant with multiplicities. At $X=1$ the eigenvector is determined by $z_L$, so the eigenspace has dimension one.

Let $A=\ker(M-I)^2$ and $B=\ker h(M)$. By the coprime primary decomposition $V=A\oplus B$. On $A$ the map is a single unipotent block of dimension two and order three. On $B$ it is multiplication by $\zeta$ in $\mathbb F_{Q^2}$. The order on every nonzero vector of $B$ is $N$. The two spaces are symplectically orthogonal. Indeed $(M-I)^2$ is adjoint for the alternating form to $(M^{-1}-I)^2$, which is invertible on $B$. Both restrictions of the form are therefore nondegenerate. We have $M^{3N}=I$, hence $U^{3N}$ is a scalar by the Weyl basis.

### 3.2 Physical support of the short component

Similarity of the sweep and the two layers alone would not control physical support. We now use the actual two-layer circuit. Fix a nonzero label $v$ with $Mv=v$ and repeat the two layers periodically. Each interior site has an interval from its left gate to its right gate and a return interval, with times read modulo one period. Write $(x_i^+,z_i^+)$ for the value immediately before gate $i$ at site $i$, and $(x_i^-,z_i^-)$ for the value immediately after it. This includes the endpoint. At site 1 there is no other gate, so the two values agree by periodicity. For $i<L$ the value at site $i+1$ just before gate $i$ is its minus value, and just after gate $i$ it is its plus value.

Consequently $z_{i+1}^+=z_i^+=Z_*$ on all sites and $x_i^-=x_{i+1}^-=-Z_*$ by the endpoint rule. If $Z_*=0$ then $x_1^+=0$ and the rule $x_{i+1}^+=x_i^++a_i x_{i+1}^-$ gives all $x_i^+=0$. The endpoint then gives $z_L^-=0$ and the other $z_i^-$ vanish successively. This would make $v=0$. Thus at the period cut every site has a nonzero plus $z$ or a nonzero minus $x$. A nonzero fixed label has weight $L$.

If $0\ne v\in A$ is not fixed, $(M-I)v$ is a nonzero fixed label. Two nearest-neighbor layers enlarge any support only to its distance-two neighborhood. Thus $\operatorname{wt}((M-I)v)\le 5\operatorname{wt}(v)$. We have proved
$$
       0\ne v\in A\quad\Longrightarrow\quad \operatorname{wt}(v)\ge L/5 .       \tag{3}
$$
The argument applies to arbitrary disconnected sets of sites.

## 4. Spectrum in the physical charge sector

Let $e$ generate the fixed line in $A$. Let $\mathcal H_s$ be the $\omega^s$-eigenspace of $W(e)$ for $s=0,1,2$. Each has dimension $Q$ by the traces of $W(e)$ and $W(2e)$. The period preserves the three spaces. Inversion preserves $\mathcal H_0$ and interchanges $\mathcal H_1,\mathcal H_2$. These auxiliary spaces will be used to analyze the **entire** even sector, without imposing any extra sector restriction.

Since $3\nmid N$, the fixed space of $M^N$ is $\langle e\rangle\oplus B$. The operator $U^N$ commutes with the Weyls of this space, so its expansion is supported on the perpendicular line $\langle e\rangle$. This follows by conjugating the expansion with every fixed Weyl and using the alternating form. Since $U^N$ also commutes with $R$,
$$
 U^N=\alpha I+\beta(W(e)+W(-e)).
$$
It acts by one scalar on $\mathcal H_0$ and a different common scalar on $\mathcal H_1,\mathcal H_2$. The two scalars must differ because $M^N\ne I$. After multiplying $U$ by a global phase, they are $1$ and $\omega^b$, respectively, with $b=1$ or $2$, since $U^{3N}$ was scalar. This phase convention is used only to count spacings.

On $\mathcal H_0$ the restrictions of $W(v)$ for $v\in B$ form an orthogonal operator basis. Indeed the projector onto $\mathcal H_0$ is $(I+W(e)+W(-e))/3$, so the trace in that space of each nonidentity restricted Weyl is zero. There are $Q^2$ such basis elements including the identity. The action of $U^3$ on this basis fixes zero and permutes the other labels in orbits of length $N$. Its commutant on $\mathcal H_0$ therefore has dimension
$$
                       1+(Q^2-1)/N=Q.
$$
For a unitary the commutant dimension is the sum of squared spectral multiplicities. Here their sum is $Q$, so all are one. Exactly one $N$th root is absent. We can rotate $U$ by an $N$th root to make the missing eigenvalue of $U^3$ equal to 1, since 3 is invertible modulo $N$. On $\mathcal H_0$ the eigenvalues of $U$ are now $\exp(2\pi i j/N)$ for $1\le j<N$.

On $\mathcal H_0$ the operator $(U^3)^{N/2}$ induces negation of $B$ since $\zeta^{3N/2}=-1$. Its conjugation on the restricted Weyl basis equals that of $R$, so the two unitaries differ there only by a scalar. The trace of $R$ there is 1, because it exchanges the other two spaces. The trace of $(U^3)^{N/2}$ there is $\sum_{j=1}^{N-1}(-1)^j=-1$. Hence the even states in $\mathcal H_0$ correspond exactly to odd $j$.

On the other two spaces $U^3$ has precisely the same eigenvalues, each simple within each space. In fact the Weyls of $A$ commute with $U^3$ and carry $\mathcal H_0$ unitarily onto either space by nondegeneracy of the form on $A$. The equations for an eigenvalue $\lambda$ of $U$ are now
$$
             \lambda^3=\exp(2\pi i\,3j/N),\qquad \lambda^N=\omega^b .
$$
Since $N\equiv1\pmod3$, the unique solution is $\exp(2\pi i(j/N+b/3))$. Each pair with the same $j$ is exchanged by inversion, giving one even state. Thus the even spectrum, in units of $1/(3N)$ turn, consists exactly of the following distinct residues modulo $3N$,
$$
 \{3j:1\le j<N,\ j\text{ odd}\}
       \ \cup\
 \{3j+bN:1\le j<N\}.                                            \tag{4}
$$
The two sets are disjoint modulo three. This proves simplicity, counts $D_L$ states, and supplies the ordered spectrum by sorting their phases after restoring the common rotation. Such a rotation only cycles the list of gaps.

### 4.1 Exact circular gaps

Temporarily add the missing point $bN$ to the second set in (4). Since $N\equiv4\pmod6$ for $L\ge2$, the three occupied residues in every block of six ticks are $\{1,3,4\}$ or $\{2,3,5\}$. In either case the repeated gaps have lengths 1, 2 and 3 ticks in some order. The point $bN$ is congruent to 4 or 2, respectively. Removing it merges gaps 1 and 3. This includes the gap through the origin. The exact counts are

| Ticks | Normalized gap | Multiplicity |
|---|---|---|
| 1 | $1/2-1/(3N)$ | $N/2-1$ |
| 2 | $1-2/(3N)$ | $N/2$ |
| 3 | $3/2-1/N$ | $N/2-1$ |
| 4 | $2-4/(3N)$ | $1$ |

Since $N\ge4$, only the two-tick gaps lie strictly within $1/4$ of one. Exactly $N-1=Q$ gaps deviate by at least $1/4$. Their fraction is
$$
                   \frac{2Q}{3Q+1}\ \ge\ \frac12 .
$$
The limiting empirical gap distribution has equal masses at $1/2,1,3/2$.

### 4.2 Independent simplicity check

The dimension of the simultaneous commutant of $U,R$ can also be found by averaging their conjugations. The conjugation on the Weyl basis is a permutation. For $M^t$ on $A$ the number of fixed labels is 9 if $3\mid t$ and 3 otherwise, with mean 5. For $-M^t$ it is always one on $A$. On $B$ the positive and negative cases each have mean $(Q^2+N-1)/N=Q$, attaining $Q^2$ once per $N$ times and one otherwise. The periods 3 and $N$ are coprime. Averaging over both signs and $3N$ times gives $(5Q+Q)/2=3Q$, the full Hilbert dimension. Thus within each parity every joint eigenspace has dimension one. This argument alone does not determine the gap counts.

## 5. Uniform control of all matrix elements

Take a nonidentity Weyl $W(v)$ of weight at most $\ell$, with $L>5\ell$. By (3) its projection to $B$ is nonzero, say $v_B=u$. For any two normalized eigenvectors of $U$ of eigenvalues $\lambda_j,\lambda_k$, define the operator
$$
 C=\frac1{3N}\sum_{t=0}^{3N-1}
    (\lambda_k/\lambda_j)^t U^t W(v)U^{-t}.
$$
Its $jk$ matrix element agrees with that of $W(v)$. The conjugated labels in this sum project onto the set
$$
 \mathcal C=u\langle\zeta\rangle
   =\{a\in\mathbb F_{Q^2}:a\bar a=u\bar u\},\qquad \bar a=a^Q,
$$
with each value repeated three times. The equality follows from the order $N$ and the kernel size of the finite-field norm.

For $s\in\mathbb F_{Q^2}$ let $r_s$ count ordered pairs $(a,b)\in\mathcal C^2$ with $a+b=s$. Then $r_0=N$. For $s\ne0$, subtracting the two norm equations gives $\bar s a+s\bar a=s\bar s$. It follows that
$$
              \bar s a^2-s\bar s a+s u\bar u=0 .
$$
Thus $r_s\le2$ for $s\ne0$. In particular
$$
             \sum_s r_s^2\le N^2+2(N^2-N)\le3N^2 .               \tag{5}
$$

Expand the unnormalized trace $\operatorname{Tr}((C^\dagger C)^2)$. A term vanishes unless its four signed Weyl labels add to zero. Projecting to $B$ leaves an equality of two pair sums. By (5) at most $3^4\cdot3N^2$ ordered time quadruples can contribute. Each contribution before the averaging factor has modulus at most $3Q$. Consequently
$$
 |\langle\psi_j|W(v)|\psi_k\rangle|^4
    \le\|C\|_{\mathrm{op}}^4
    \le\operatorname{Tr}((C^\dagger C)^2)
    \le\frac{3Q\,3^4\,3N^2}{(3N)^4}=\frac{9Q}{N^2}.               \tag{6}
$$
No assumption about the spatial locations of the supported sites was made.

For $v\ne0$, $\operatorname{Tr}W(v)=0$ and $|\operatorname{Tr}(RW(v))|=1$, since $t\mapsto -t-x$ has exactly one fixed configuration. Hence the sector average of $W(v)$ has modulus $1/(3Q+1)$. For the identity, the thermal difference is zero exactly. On any set of $s\le\ell$ sites, expand an operator of norm at most one in the Weyl basis. By orthogonality its coefficient squared sum is at most one, as the normalized Hilbert–Schmidt squared norm is at most one. The coefficient absolute sum is at most $3^s$ by Cauchy–Schwarz. The triangle inequality with (6) proves (1). For $L\le5\ell$ use the trivial bound two. This also covers non-Hermitian operators and gives the required uniform convergence for every fixed support size.

## 6. Scope and checks

The gate set, exact placement algorithm, space dimension, sector, and constants are fixed above. The proof establishes the analytical conditions of the public problem, including the additional structural restrictions described in its machine-checkable version. The [verification notes](verification.md) describe finite-size tests and the separate status of Lean formalization. These tests do not substitute for a Lean kernel proof.

The extension relative to [Tsuji's construction](https://arxiv.org/pdf/2611.22391) is the simultaneous long orbit and delocalized unipotent component, with the parity resolution and non-clock gap law. The original source provides the starting brickwork and Singer approach. No claim of random spectral statistics, generic chaos, robustness to perturbations, or translation invariance is made.
