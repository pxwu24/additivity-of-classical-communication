# Additivity of minimum output Rényi entropy for qubit channels

**Progress 2.** How much can an entangled input reduce the output entropy when one channel acts on a single qubit? The first paper in this project studies classical communication. This manuscript studies the minimum output Rényi entropy at every order for a qubit-to-qubit channel paired with a finite-dimensional channel. [Progress 1](../README.md#progress-1-classical-communication) · [Manuscript (PDF)](manuscript/qubit_renyi_additivity.pdf) · [LaTeX source](manuscript/qubit_renyi_additivity.tex)

## Results by order

Here a qubit channel has both input and output dimension two. Strong additivity means equality with **every** finite-dimensional partner. The middle column records whether this universal claim holds for every qubit channel.

| Rényi order | Qubit channel with any partner | Pairs of qubit channels |
| --- | --- | --- |
| $p=0$ | Strongly additive (Theorem 1.1 and Proposition 4.1) | Additive |
| $0<p<1/2$ | Counterexamples exist | Nonadditivity occurs already for two copies of a qubit channel |
| $p=1/2$ | Strongly additive (Theorem 1.1) | Additive |
| $1/2<p<1$ | Open | Additive assuming the two-by-two block inequality (I2) at $q=2p$ (Theorem 1.2) |
| $1\le p\le\infty$ | Strongly additive (Theorem 1.1) | Additive |

For $1/2<p<1$, Theorem 1.2 under (I2) covers every partner with output dimension two **or** Choi rank at most two. The partner input dimension is arbitrary. One unconditional result in the same range is that a channel with a pure output is strongly additive. In particular, this applies to every qubit-to-qubit channel of Choi rank at most two (Proposition 2.3).

## The quantity

For a channel $\mathcal N$, minimize $S_p(\mathcal N(\rho))$ over input density matrices, using base-two logarithms. For $0<p<\infty$ and $p\ne1$,

$$
S_p(\sigma)=\frac{1}{1-p}\log_2\operatorname{Tr}\sigma^p.
$$

At $p=0,1,\infty$ use the logarithm of the rank, the von Neumann entropy, and the negative logarithm of the largest eigenvalue, respectively. Product inputs always give the upper bound in the proposed equality

$$
S_p^{\min}(\mathcal A\otimes\mathcal M)
=S_p^{\min}(\mathcal A)+S_p^{\min}(\mathcal M).
$$

## Proof and the outstanding base case

1. **Triangular reduction (Proposition 3.2).** A pure input has Schmidt rank at most two across the two channel inputs. Splitting the first channel's environment gives two branches. Each has a lower triangular coefficient matrix whose three occupied blocks come from the second channel.
2. **Strong additivity (Section 4).** At $p>1$ the proof applies Fang's upper norm compression inequality with Schatten index $q=2p$. The endpoints $p=1,\infty$ follow by continuity. Trace-norm duality gives the needed lower comparison at $p=1/2$. The $p=0$ proof uses ranks of matrices in the Stinespring subspace. [Fang, Theorem 3](https://arxiv.org/abs/2609.14621)
3. **Dimension reduction (Section 5).** At $1<q<2$ a hypothetical violating minimizer compresses to square blocks of size equal to the rank of its middle block. For two-row or two-column shapes this size is at most two. The remaining hypothesis (I2) is
   $$
   \left\|\begin{pmatrix}L&0\\M&N\end{pmatrix}\right\|_q
   \ge
   \left\|\begin{pmatrix}\|L\|_q&0\\\|M\|_q&\|N\|_q\end{pmatrix}\right\|_q
   \qquad (L,M,N\in\mathbb M_2).
   $$
   The three blocks can be arbitrary complex matrices. King–Nathanson prove the diagonal-block case. A proof for general two-by-two blocks is missing from this version. [King–Nathanson](https://arxiv.org/abs/math/0312194)

For arbitrary partners, Theorem 5.2 needs the lower comparison only when the three blocks belong to a common two-dimensional matrix space. For tensor powers, square blocks of size $2^{n-1}$ suffice through copy number $n$ (Corollary 5.9). In particular, the tensor-square conclusion uses (I2), and the tensor-cube conclusion follows from a size-four result.

## Lean formalization

Lean proves strong additivity with arbitrary finite-dimensional partners at $p=0,1/2$, every positive integer order, and $p=\infty$. At other real orders $p>1$, Lean proves the channel theorem assuming the upper matrix inequality used in Fang's Theorem 3. The manuscript invokes Fang's proof for this remaining input. [Channel proof](Lean/Renyi/FromCompression.lean) · [Integer orders](Lean/Renyi/IntegerAdditivity.lean)

For $1/2<p<1$, Lean derives the restricted-partner result from (I2) alone. The proof includes existence of a violating minimizer, differentiability at singular matrices, and reduction to the rank of the middle block. It also proves unconditional strong additivity for every qubit channel of Choi rank at most two. [Restricted-partner theorems](Lean/Renyi/RestrictedPartners.lean) · [Full verification index and build instructions](Lean/verification.md)

## Citation

```bibtex
@misc{Wu2026QubitRenyi,
  author = {Peixue Wu},
  title = {Additivity of minimum output {R\'enyi} entropy for qubit channels},
  year = {2026},
  howpublished = {\url{https://github.com/pxwu24/additivity-of-classical-communication}},
  note = {Manuscript, Progress 2}
}
```

The manuscript records the author's AI-use disclosure. To rebuild the PDF, run `pdflatex qubit_renyi_additivity.tex` in `manuscript/` until the references stabilize.
