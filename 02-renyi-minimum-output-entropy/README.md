# Additivity of minimum output Rényi entropy for qubit channels

**Part 2 of this repository.** Part 1 introduces a Schur-weighted block entropy inequality and uses it to show that entangled inputs do not increase the classical capacity of phase-covariant channels or qubit channels. [Part 1](../01-classical-communication/README.md) · [arXiv:2610.40585](https://arxiv.org/abs/2610.40585)

Here we ask the corresponding question for the **minimum output Rényi entropy at every order**. One of the two channels is a qubit-to-qubit channel $\mathcal A:\mathbb M_2\to\mathbb M_2$. [Manuscript (PDF)](manuscript/qubit_renyi_additivity.pdf) · [LaTeX source](manuscript/qubit_renyi_additivity.tex) · [CMS slides](presentation/classical_capacity_CMS_2026.pdf) · [PowerPoint](presentation/classical_capacity_CMS_2026.pptx) · [Lean verification](Lean/verification.md)

## The question

For a quantum channel $\mathcal N$ and $0<p<\infty$, $p\ne1$, define

```math
S_p^{\min}(\mathcal N)=\min_{\rho}S_p\big(\mathcal N(\rho)\big),\qquad
S_p(\sigma)=\frac{1}{1-p}\log_2 \mathrm{Tr}(\sigma^p).
```

The minimum runs over all input density matrices. The orders $p=0,1,\infty$ give the logarithm of the rank, the von Neumann entropy, and the negative logarithm of the largest eigenvalue, respectively. Product inputs give the upper bound in the following equality. A channel $\mathcal A$ is **strongly additive** at order $p$ if equality holds for every finite-dimensional channel $\mathcal M$.

```math
S_p^{\min}(\mathcal A\otimes\mathcal M)
=S_p^{\min}(\mathcal A)+S_p^{\min}(\mathcal M).
```

## Results

**Theorem 1.1.** For every qubit-to-qubit channel $\mathcal A$ and every finite-dimensional channel $\mathcal M$, the additivity identity holds at $p=0$ and every $1/2\le p\le\infty$. The partner may have arbitrary input dimension, output dimension and Choi rank. The theorem includes nonunital qubit channels without a pure output.

| Rényi order | Qubit channel with an arbitrary partner | Tensor powers of a qubit channel |
| --- | --- | --- |
| $p=0$ | Strongly additive | Additive for every number of copies |
| $0<p<1/2$ | Counterexamples exist | Two copies can violate additivity at each such order |
| $1/2\le p<1$ | Strongly additive | Additive for every number of copies |
| $1\le p\le\infty$ | Strongly additive | Additive for every number of copies |

**Tensor powers.** Taking the remaining copies as the partner and iterating gives Equation (1.3) in the manuscript,

```math
S_p^{\min}(\mathcal A^{\otimes n})=n S_p^{\min}(\mathcal A),
\qquad n\ge 1,\quad p\in\{0\}\cup[1/2,\infty].
```

The manuscript records the existence of counterexamples below one half without giving their construction. Individual channels can still be strongly additive in that interval. For example, Proposition 2.3 proves strong additivity at every order for any channel with a pure output.

## Triangular Schatten norm compression

[Audenaert’s Conjecture 1](https://arxiv.org/abs/math/0702186) compares a matrix partitioned into $2\times N$ blocks with the scalar matrix of their Schatten $q$-norms. The qubit proof needs only the **triangular case**, with two block columns and one zero block. For compatible rectangular complex matrices $L,M,N$, write

```math
Z=\begin{pmatrix}L & 0 \\ M & N\end{pmatrix},
\qquad
C_q(Z)=\begin{pmatrix}\lVert L\rVert_q & 0 \\ \lVert M\rVert_q & \lVert N\rVert_q\end{pmatrix}.
```

| Schatten order | Triangular compression | Proof |
| --- | --- | --- |
| $1\le q\le2$ | $\lVert Z\rVert_q\ge\lVert C_q(Z)\rVert_q$ | [Theorem 1.2](manuscript/qubit_renyi_additivity.pdf#page=3), proved in Appendix A |
| $2\le q\le\infty$ | $\lVert Z\rVert_q\le\lVert C_q(Z)\rVert_q$ | [Fang, Theorem 3](https://arxiv.org/abs/2609.14621) |

Fang’s inequality is the $q\ge2$ special case of Audenaert’s conjecture for these triangular matrices. Together the two results settle the triangular case for every $q\ge1$, with equality at $q=2$. The constant is sharp for every triple of block norms. Proposition A.11 characterizes equality for $1<q<2$ when all three blocks are nonzero.

**Why joint convexity suffices.** Pad with zeros, diagonalize $M$ by a singular value decomposition and make the two outer blocks positive by polar decomposition. Set $R=L^q$ and $T=N^q$. For fixed $M$, Theorem A.1 proves joint convexity of

```math
\Phi_M(R,T)=\mathrm{Tr}\left|\begin{pmatrix}R^{1/q}&0\\M&T^{1/q}\end{pmatrix}\right|^q
\qquad (1<q<2).
```

Averaging simultaneous conjugations by diagonal sign matrices removes the off-diagonal entries of $R$ and $T$ while preserving their traces. Joint convexity bounds the original moment below by this diagonal one. Applying the scalar case through its homogeneous perspective then combines the diagonal contributions. Sections A.2–A.4 prove the convexity theorem.

**Why the inequality reverses.** A pure input has Schmidt rank at most two across the qubit and its partner. Proposition 3.2 writes the joint output as the average of two states, each unitarily equivalent to $ZZ^*$ for a triangular matrix $Z$. The identity

```math
\mathrm{Tr}[(ZZ^*)^p]=\lVert Z\rVert_{2p}^{2p}
```

explains the index $q=2p$. Minimizing Rényi entropy means minimizing the output moment for $1/2\le p<1$ and maximizing it for $p>1$, since $1/(1-p)$ changes sign. Theorem 1.2 supplies the lower bound in the first range, and Fang’s theorem supplies the upper bound in the second. Section 3.1 obtains $p=1$ and $p=\infty$ by continuity. Proposition 2.4 treats $p=0$ by rank.

## Lean verification

The [theorem index](Lean/verification.md) separates the results proved in Lean from the remaining analytic hypotheses. Lean has unconditional proofs for all qubit channels at $p=0$, $p=1/2$ and $1\le p\le\infty$. For $1/2<p<1$, the [channel proof](Lean/Renyi/JointAdditivity.lean) derives the identity for arbitrary partners from the scalar integral identities and spectral differentiation data in [CompressionInterpolation.lean](Lean/Renyi/CompressionInterpolation.lean). Those analytic inputs are proved in the manuscript and remain to be formalized.

**Unital and entanglement-breaking channels.** At every $0<p<1$, any unital qubit channel $\mathcal A$ is strongly additive with an arbitrary finite-dimensional partner. Unitality means $\mathcal A(I)=I$. Lean proves this using King’s decomposition into phase-damping channels and the reverse Araki–Lieb–Thirring inequality. Every finite-dimensional measure-and-prepare channel is strongly additive for $0<p<1$, including when each prepared state is mixed. [Unital qubit theorem](Lean/Renyi/UnitalAdditivity.lean) · [Measure-and-prepare theorem](Lean/Renyi/MeasurePrepareAdditivity.lean) · [King, Lemma 4](https://arxiv.org/abs/quant-ph/0103156)

For a qubit depolarizing channel $D_\lambda(\rho)=\lambda\rho+(1-\lambda)I/2$, Lean also proves tensor-square additivity at every $0<p<1$ throughout its full parameter range $-1/3\le\lambda\le1$. [Depolarizing tensor square](Lean/Renyi/DepolarizingPauli.lean) · [Preprocessed channels](Lean/Renyi/DepolarizingPreprocess.lean)

## Files

| Folder | Contents |
| --- | --- |
| [manuscript](manuscript/) | Manuscript PDF and LaTeX source. To rebuild the PDF, run `pdflatex qubit_renyi_additivity.tex` from this folder until the references stabilize. |
| [presentation](presentation/) | CMS 2026 talk in PDF and editable PowerPoint formats. Slides 7–9 cover the Rényi question, the qubit threshold and the two directions of triangular compression. |
| [Lean](Lean/) | Proofs, dependency versions, build configuration, and axiom audit. |

## How to cite

```bibtex
@misc{Wu2026QubitRenyi,
  author       = {Peixue Wu},
  title        = {Additivity of minimum output {R\'enyi} entropy for qubit channels},
  year         = {2026},
  howpublished = {\url{https://github.com/pxwu24/additivity-of-classical-communication}},
  note         = {Manuscript, Part 2}
}

@misc{Wu2026Classical,
  author        = {Peixue Wu},
  title         = {Classical communication over quantum channels: does entanglement help in nature?},
  year          = {2026},
  eprint        = {2610.40585},
  archivePrefix = {arXiv}
}
```

## AI usage

The [manuscript](manuscript/qubit_renyi_additivity.pdf) describes the contributions of Claude (Anthropic) and ChatGPT (OpenAI) to drafting, proof development and checking.
