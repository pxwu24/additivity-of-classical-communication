# Lean verification of the Rényi entropy manuscript

[Results by order](../README.md) · [Manuscript](../manuscript/qubit_renyi_additivity.pdf) · [All proof modules](Renyi.lean) · [Axiom audit](RenyiAudit.lean)

The main theorems concern a qubit-to-qubit channel. In the strong additivity statements its partner is an arbitrary finite-dimensional channel. The formalization optimizes over actual density matrices, including entangled inputs to the tensor product. Entropies are in bits. The declaration `Renyi.KingCompression.qubit_strong_additivity_ge_one` proves the strong additivity identity for every real $p\ge1$ with no channel restriction beyond the qubit input and output dimensions of the first factor. Its definition of the entropy uses the von Neumann minimum at $p=1$. [Unified theorem](Renyi/KingCompression.lean)

## Channel theorems

| Manuscript result | What Lean proves | Source |
| --- | --- | --- |
| Theorem 1.1 and Proposition 4.1, order zero | Strong additivity of the minimum logarithm of output rank. The proof handles mixed inputs to both channels and to their tensor product. | [`strong_additivity_order_zero`](Renyi/KrausMinRank.lean) · [rank argument](Renyi/MinRank.lean) · [entropy](Renyi/RankEntropy.lean) |
| Theorem 1.1, order one half | Strong additivity. The proof constructs the Schmidt branches, simultaneously triangularizes the coefficient matrices, applies rectangular trace-norm compression, and bounds the entropy of their average. | [`qubit_half_strongly_additive`](Renyi/HalfAdditivity.lean) · [branch bound](Renyi/HalfBranchBound.lean) |
| Theorem 1.1, order one | Strong additivity of the minimum output von Neumann entropy. The proof uses the qubit ensemble entropy bound from the pinned qubit formalization. | [`qubit_minimumOutputVonNeumannBits_stronglyAdditive`](Renyi/VonNeumann.lean) |
| Theorem 1.1, every integer order $p\ge2$ | Strong additivity. The proof expands the integer moment into closed walks and bounds each term by Schatten Hölder. It derives the upper compression used by the channel theorem. | [`qubit_integer_strongly_additive`](Renyi/IntegerAdditivity.lean) · [integer moment bound](Renyi/IntegerCompression.lean) · [rectangular padding](Renyi/SquarePadding.lean) |
| Theorem 1.1, all finite real orders $p\ge1$ | Strong additivity. For $1<p<2$ a determinant comparison yields upper triangular Schatten compression. For $p>2$ a positive-block comparison at the conjugate order $p/(p-1)$ gives the bound by duality. Lean supplies both matrix estimates and treats $p=1,2$ by their endpoint proofs. | [`qubit_strong_additivity_ge_one`](Renyi/KingCompression.lean) · [fractional triangular comparison](Renyi/FangCompression.lean) · [duality](Renyi/KingDuality.lean) |
| Theorem 1.1, order infinity | Strong additivity. A dimension-dependent factor in the moment estimate gives an entropy error that vanishes as the order tends to infinity. This proof closes independently of the fractional-order matrix inequality. | [`qubit_infinity_strongly_additive`](Renyi/FromCompression.lean) · [dimension estimate](Renyi/DimensionCompression.lean) · [limit](Renyi/InfinityDefect.lean) |
| Proposition 2.3, all orders | In arbitrary finite dimensions, the joint minimum output entropy is at least the partner's minimum. Any channel with a pure output is therefore strongly additive at every order. For a qubit-to-qubit channel of Choi rank at most two, Lean constructs the required pure output. | [Zero](Renyi/PureOutputZero.lean) · [finite orders other than one](Renyi/PureOutput.lean) · [one](Renyi/PureOutputOne.lean) · [CPTP formulation](Renyi/OneSpectralBridge.lean) · [infinity](Renyi/PureOutputEndpoint.lean) · [Kraus pencil](Renyi/SmallEnvironment.lean) |
| Theorem 5.2, $1/2<p<1$ | Strong additivity follows from reverse compression for triples lying in the span of two matrices. This gives an explicit sufficient condition for unrestricted partners. | [`qubit_additive_of_lower`](Renyi/FromCompression.lean) |
| Theorems 1.2 and 5.7, Proposition 5.8 | For $1/2<p<1$, reverse compression for square blocks of size $D$ implies additivity with every partner of output dimension or Choi rank at most $D$. For qubit pairs the only matrix hypothesis is (I2), the reverse inequality for three arbitrary complex two-by-two blocks. | [`additive_with_bounded_partner` and `qubit_pair_additive_of_two_by_two`](Renyi/RestrictedPartners.lean) · [square-block hypothesis](Renyi/BoundedCompression.lean) |
| Two uses of a fixed qubit channel, $1/2<p<1$ | A sufficient condition is reverse compression on triples from the span of that channel’s two coefficient matrices. The declaration takes this condition as an explicit argument. The all-qubit tensor-square assertion remains open. | [`tensor_square_of_fixed_pencil`](Renyi/ChannelPencil.lean) |
| Entanglement-breaking channels, $0<p<1$ | Strong additivity with any finite-dimensional partner. Reverse Araki–Lieb–Thirring bounds the joint output moment of a measure-and-prepare representation. The theorem accepts arbitrary measurement effects and mixed prepared states. | [`strongly_additive_measure_prepare`](Renyi/MeasurePrepareAdditivity.lean) · [rank-one Kraus form](Renyi/MeasurePrepareForm.lean) · [frame inequality](Renyi/EntanglementBreaking.lean) |
| Four-eigenvalue test, $1/2<p<1$ | For spectra $x,y$ of trace one, suppose the purity of $x$ is at most that of $y$ and the half-order moment of $x$ is at least that of $y$. If the product of the eigenvalues of $x$ is at most that of $y$, then the moment of $x$ dominates at every intermediate order. A further criterion treats some larger determinants. | [`two_qubit` and `from_half_of_coefficients`](Renyi/SpectrumQuartic.lean) · [single-crossing proof](Renyi/SpectrumCrossing.lean) |
| Classical-input channels, $0<p<1$ | Strong additivity with any partner for channels that measure an input basis and prepare an arbitrary density matrix for each outcome. Concavity of the trace power applies to a mixture of products of actual one-copy outputs. | [`strongly_additive`](Renyi/ClassicalInput.lean) |
| Corollary 5.9 | Reverse compression at square size $2^{n-1}$ implies additivity for every tensor power through $n$. In particular, (I2) suffices for two copies. | [`additive_through_copies`](Renyi/RestrictedPartners.lean) |

At order one the spectral Kraus formulation and the bundled CPTP formulation give the same minimum output von Neumann entropy in bits. Their correspondence preserves tensor products. The project also proves the two-sided limit for each finite spectrum, including zero eigenvalues, and convergence of the optimized minimum from below. [Agreement of the two formulations](Renyi/OneSpectralBridge.lean) · [Fixed-spectrum limit](Renyi/OneLimit.lean) · [Optimized limit](Renyi/PureOutputOne.lean)

## Matrix arguments

| Manuscript location | What Lean proves | Source |
| --- | --- | --- |
| Lemmas 2.1 and 2.2 | Binary spectra from trace and determinant, entropy monotonicity, and entrywise monotonicity of the scalar triangle's Schatten expression. | [Entropy bounds](Renyi/EntropyBounds.lean) · [scalar triangle](Renyi/ScalarTriangle.lean) |
| Lemma 3.1 and Proposition 3.2 | The two-plane split using the average of two unitaries, the averaged reduced-output identity, simultaneous triangularization, and the determinant comparison for the branch coefficients. | [Frame splitting](Renyi/FrameSplitting.lean) · [triangular branches](Renyi/TriangularBranches.lean) · [branch determinant](Renyi/BranchDeterminant.lean) |
| Lemma 3.3 | Lower triangular compression at $q=1$ for compatible rectangular blocks. Upper triangular compression for all real $q\ge2$ and at $q=\infty$. | [Rectangular trace norm](Renyi/TraceCompression.lean) · [fractional proof for $2<q<4$](Renyi/FangCompression.lean) · [duality for $q>4$](Renyi/KingDuality.lean) · [even indices and endpoints](Renyi/IntegerCompressionSquare.lean) · [operator norm](Renyi/OperatorCompression.lean) |
| Positive-block argument for Lemma 3.3(a), $q>4$ | A singular-value decomposition makes the off-diagonal block diagonal. A Schur complement, Hadamard’s determinant inequality and scalar aggregation give King's lower comparison for positive blocks at the conjugate order. Duality gives the upper triangular bound. | [Positive-block proof](Renyi/KingCompression.lean) · [determinant bound](Renyi/KingPinching.lean) · [moment transfer](Renyi/KingTransfer.lean) · [duality](Renyi/KingDuality.lean) · [King](https://arxiv.org/abs/quant-ph/0302069) · [Audenaert, Section 4.4](https://arxiv.org/abs/math/0702186) |
| Lemmas 5.3 and 5.4 | The scalar gradient formula, strict bounds for the exterior weights, and the three zero-block inequalities. The scalar tangent inequality uses the diagonal-block subadditivity proved by King and Nathanson. The dimension reduction uses the independently proved strict weight bounds. | [Gradient](Renyi/ScalarWeights.lean) · [strict weight bounds](Renyi/ScalarWeightBounds.lean) · [scalar support](Renyi/ScalarSupport.lean) · [zero blocks](Renyi/PositiveAntinorm.lean) · [King–Nathanson](https://arxiv.org/abs/math/0312194) |
| Lemma 5.5 | Compactness gives a violating minimizer if compression fails. The rectangular Schatten moment is differentiable even at singular matrices for $p>1/2$. Differentiation gives the stationary equations and weighted inequalities. | [Minimizer](Renyi/RatioMinimum.lean) · [differentiation](Renyi/SchattenDifferential.lean) · [stationarity](Renyi/Variational.lean) · [weighted bounds](Renyi/VariationalKernel.lean) |
| Lemma 5.6 and Theorem 5.7 | The stationary equations give the kernel and range inclusions. Compression to blocks of size equal to the rank of the middle block preserves all four nonzero Gram spectra with multiplicities. Padding yields the stated fixed-size comparison. | [Rank reduction](Renyi/RankReduction.lean) · [padding and comparison](Renyi/BoundedCompression.lean) · [complete implication](Renyi/RestrictedPartners.lean) |

The general two-by-two inequality (I2) remains open in this manuscript. It is an explicit premise of the relevant Lean declarations. The earlier reference to an unavailable companion note has been removed. For $0<p<1/2$ the public project records only the existence of qubit counterexamples.

The fractional triangular proof uses the log-determinant results in OpenAI’s amplitude-damping formalization, distributed with the pinned qubit dependency under Apache 2.0. The modules here transfer those comparisons to fractional Schatten moments. [Fang, Theorem 3](https://arxiv.org/abs/2609.14621) · [Upstream source](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb) · [License](../../01-classical-communication/Lean/third_party/Apache-2.0.txt)

## Reproduce the checks

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
cd 02-renyi-minimum-output-entropy/Lean
lake exe cache get
lake build
lake env lean RenyiAudit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Renyi RenyiAudit
```

The package pins Lean 4.34.0, mathlib, and the earlier qubit formalization. The default build checks the project and its audit. The audit checks that all local proof modules are imported and examines the transitive axioms of every public theorem in them. It accepts only `propext`, `Classical.choice`, and `Quot.sound`. The last command independently replays the compiled declarations in Lean's kernel.

The axiom reports for the all-orders qubit theorem and the measure-and-prepare theorem each contain only `propext`, `Classical.choice`, and `Quot.sound`.
