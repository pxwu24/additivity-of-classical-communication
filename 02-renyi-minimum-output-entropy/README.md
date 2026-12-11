# Additivity of minimum output Rényi entropy for qubit channels

**Part 2 of this repository.** Part 1 introduces a Schur-weighted block entropy inequality and uses it to show that entangled inputs do not increase the classical capacity of phase-covariant channels or qubit channels. [Part 1](../01-classical-communication/README.md) · [arXiv:2610.40585](https://arxiv.org/abs/2610.40585)

Here we ask the corresponding question for the **minimum output Rényi entropy at every order**. One of the two channels is a qubit-to-qubit channel $\mathcal A:\mathbb M_2\to\mathbb M_2$. [Manuscript (PDF)](manuscript/qubit_renyi_additivity.pdf) · [LaTeX source](manuscript/qubit_renyi_additivity.tex) · [Lean verification](Lean/verification.md)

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

| Order $p$ | Qubit channel with any channel | Two qubit channels |
| --- | --- | --- |
| $p=0$ | Strongly additive (Theorem 1.1) | Additive |
| $0<p<1/2$ | Counterexamples exist | Counterexamples exist already for two copies of a qubit channel |
| $p=1/2$ | Strongly additive (Theorem 1.1) | Additive |
| $1/2<p<1$ | Open for general qubit channels | Additive assuming (I2) at $q=2p$ (Theorem 1.2) |
| $1\le p\le\infty$ | Strongly additive (Theorem 1.1) | Additive |

1. **Strong additivity (Theorem 1.1).** Every qubit-to-qubit channel is strongly additive at $p=0$, at $p=1/2$, and at every $1\le p\le\infty$.
2. **Restricted partners for $1/2<p<1$ (Theorem 1.2).** Assume the two-by-two compression inequality (I2) below at $q=2p$. Then additivity holds for every qubit-to-qubit channel $\mathcal A$ and every partner $\mathcal M$ whose output dimension or Choi rank is at most two. The input dimension of $\mathcal M$ is arbitrary.
3. **Channels with a pure output (Proposition 2.3).** Any channel with a pure output is strongly additive at every order. Every qubit-to-qubit channel of Choi rank at most two has such an output, giving an unconditional result for this class throughout $1/2<p<1$.

For the **tensor square** alone, Lean also proves a channel-specific criterion. If the reverse inequality holds for triples from the span of the two coefficient matrices of $\mathcal A$, then $S_p^{\min}(\mathcal A\otimes\mathcal A)=2S_p^{\min}(\mathcal A)$. Establishing this for every qubit channel remains open. A second test compares spectra directly. Choose a one-copy output $w$ of smallest determinant. Any output $\sigma$ of two uses that satisfies $\det\sigma\le\det(w\otimes w)$ has Rényi entropy at least $2S_p^{\min}(\mathcal A)$ throughout $1/2<p<1$. [Fixed-channel criterion](Lean/Renyi/ChannelPencil.lean) · [Spectral test](Lean/Renyi/TensorSquareSpectrum.lean)

**Unital and entanglement-breaking channels.** At every $0<p<1$, any unital qubit channel $\mathcal A$ is strongly additive with an arbitrary finite-dimensional partner. Unitality means $\mathcal A(I)=I$. Lean proves this using King’s decomposition into phase-damping channels and the reverse Araki–Lieb–Thirring inequality. Every finite-dimensional measure-and-prepare channel is strongly additive for $0<p<1$, including when each prepared state is mixed. [Unital qubit theorem](Lean/Renyi/UnitalAdditivity.lean) · [Measure-and-prepare theorem](Lean/Renyi/MeasurePrepareAdditivity.lean) · [King, Lemma 4](https://arxiv.org/abs/quant-ph/0103156)

For a qubit depolarizing channel $D_\lambda(\rho)=\lambda\rho+(1-\lambda)I/2$, Lean also proves tensor-square additivity at every $0<p<1$ throughout its full parameter range $-1/3\le\lambda\le1$. [Depolarizing tensor square](Lean/Renyi/DepolarizingPauli.lean) · [Preprocessed channels](Lean/Renyi/DepolarizingPreprocess.lean)

If (I2) holds throughout $1<q<2$, additivity holds for every pair of qubit channels exactly at orders $p\in\lbrace 0\rbrace\cup[1/2,\infty]$.

## How the proofs work

**Triangular reduction (Section 3).** A pure input of $\mathcal A\otimes\mathcal M$ has Schmidt rank at most two. Splitting the environment of $\mathcal A$ expresses the output as an average of two states $ZZ^*$. Each $Z$ is lower block triangular, and its three occupied blocks $L,M,N$ are coefficient matrices of $\mathcal M$.

For $p>1$, Fang's upper triangular norm compression at Schatten index $q=2p$ gives the required moment bound. The manuscript obtains $p=1,\infty$ by continuity. At $p=1/2$, trace-norm duality gives the lower comparison at $q=1$. At $p=0$, the proof uses the minimum rank of a matrix in the Stinespring subspace. [Fang, Theorem 3](https://arxiv.org/abs/2609.14621)

For $1/2<p<1$, a variational argument reduces a violating minimizer to square blocks of size equal to the rank of its middle block. If the middle block has at most two rows or two columns, the remaining case is **(I2)**. For all complex $L,M,N\in\mathbb M_2$, it asks whether

```math
\left\lVert\begin{pmatrix} L&0 \\ M&N \end{pmatrix}\right\rVert_q
\ge
\left\lVert\begin{pmatrix} \lVert L\rVert_q&0 \\ \lVert M\rVert_q&\lVert N\rVert_q \end{pmatrix}\right\rVert_q,
\qquad q=2p.
```

## Open problems

- **Strong additivity for $1/2<p<1$.** By Theorem 5.2 it suffices to prove the reverse norm compression inequality in Conjecture 5.1 for triples of blocks lying in a common two-dimensional matrix space. For a partner of output dimension or Choi rank at most $D$, Proposition 5.8 reduces the problem to square blocks of size $D$.
- **Tensor powers.** By Corollary 5.9, reverse compression at square size $2^{n-1}$ would give $S_p^{\min}(\mathcal A^{\otimes k})=kS_p^{\min}(\mathcal A)$ through copy number $n$. The first two cases are size two for the tensor square and size four for the tensor cube.

Section 6 reports numerical tests of Conjecture 5.1 and of tensor-cube additivity for random qubit channels. Those tests found no violations.

## Dependencies and Lean verification

Fang's Theorem 3 supplies the upper comparison for $q\ge2$. King and Nathanson prove the lower comparison for diagonal blocks. Theorem 1.2 states the lower comparison for arbitrary complex two-by-two blocks as hypothesis (I2). [Fang](https://arxiv.org/abs/2609.14621) · [King–Nathanson](https://arxiv.org/abs/math/0312194)

Lean proves Theorem 1.1 for **every qubit-to-qubit channel** and every finite-dimensional partner. The declaration `qubit_strong_additivity_ge_one` takes any real $p\ge1$ and uses the von Neumann entropy at $p=1$. Separate declarations handle $p=0,1/2,\infty$. The pure-output hypothesis appears in Proposition 2.3, which applies in arbitrary dimensions. In Theorem 1.2 the remaining hypothesis is the matrix inequality (I2). [All real orders $p\ge1$](Lean/Renyi/KingCompression.lean) · [Theorem index and build commands](Lean/verification.md) · [Axiom audit](Lean/RenyiAudit.lean)

## Files

| Folder | Contents |
| --- | --- |
| [manuscript](manuscript/) | Manuscript PDF and LaTeX source. To rebuild the PDF, run `pdflatex qubit_renyi_additivity.tex` from this folder until the references stabilize. |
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

The manuscript credits Claude (Anthropic) for assistance with proof checking, numerical checks, and drafting. [Manuscript](manuscript/qubit_renyi_additivity.pdf)
