# Lean verification of the Rényi entropy manuscript

[Results by order](../README.md) · [Manuscript](../manuscript/qubit_renyi_additivity.pdf) · [All proof modules](Renyi.lean) · [Axiom audit](RenyiAudit.lean)

The main theorems concern a qubit-to-qubit channel. In the strong additivity statements its partner is an arbitrary finite-dimensional channel. The formalization optimizes over actual density matrices, including entangled inputs to the tensor product. Entropies are in bits. The declaration `Renyi.KingCompression.qubit_strong_additivity_ge_one` proves the strong additivity identity for every real $p\ge1$ with no channel restriction beyond the qubit input and output dimensions of the first factor. Its definition of the entropy uses the von Neumann minimum at $p=1$. [Unified theorem](Renyi/KingCompression.lean)

## Intermediate orders

Theorem 1.1 of the [manuscript](../manuscript/qubit_renyi_additivity.pdf) proves strong additivity for every qubit-to-qubit channel at $p=0$ and $1/2\le p\le\infty$. The new case is $1/2<p<1$. The proof in the paper is unconditional. **The formalization of that interval is partial.** It derives the channel identity from explicit analytic hypotheses. The Lean proofs for $p=0$, $p=1/2$ and $1\le p\le\infty$ are unconditional.

Start with [JointAdditivity.lean](Renyi/JointAdditivity.lean). All statements use $q=2p$. For an arbitrary partner with output dimension $d$, the channel argument uses square blocks of size $d$ and the scalar slice in size one. No universal bound on $d$ is imposed.

| Declaration in `Renyi.JointAdditivity` | Conclusion | Inputs beyond the order and dimensions |
| --- | --- | --- |
| `square_of_joint` | Theorem 1.2 for square blocks | Joint convexity for diagonal middle blocks and the scalar slice |
| `strong_additivity_of_joint` | Theorem 1.1 for an arbitrary finite-dimensional partner | The same convexity statements in sizes one and $d$ |
| `rectangular_of_inputs` | Theorem 1.2 for compatible rectangular blocks | Scalar integral data and spectral differentiation data in size one and the row dimension of the middle block |
| `strong_additivity_of_inputs` | Theorem 1.1 for an arbitrary finite-dimensional partner | Scalar integral data and spectral differentiation data in sizes one and $d$ |
| `tensor_powers_of_inputs` | Equation (1.3) for any number of copies | Scalar integral data and spectral differentiation data in all finite sizes |

### Analytic inputs still to formalize

The two predicates are defined in [CompressionInterpolation.lean](Renyi/CompressionInterpolation.lean). Proving them for the functions in Sections A.2–A.4 would complete this route to the intermediate-order theorem.

- **`InterpolationInputs`** packages the Stieltjes representations and integrability estimates for the three scalar kernels. The scalar parameter is $1/p-1$. When it is at least $1/2$, the proof needs the marginal identities. Below $1/2$, it uses a change of variables, the rotated pairing and weighted kernel identities. See [StieltjesData](Renyi/StieltjesKernel.lean) and [Hypotheses](Renyi/KernelToCost.lean).
- **`SpectralInputs`** asks for differentiability along positive definite chords and the second-derivative formula. Its witness [CompressionPoint](Renyi/CompressionHessian.lean) includes the two compressed spectra, the zero-corner identity and the tangent comparisons with their derivative and concavity data.

The axiom audit checks the proofs of the stated implications. A hypothesis remains visible in the theorem type even when the axiom report lists only the standard axioms.

### Proof of triangular compression

| Manuscript location | Formalized step |
| --- | --- |
| Theorem 1.2, sharpness | [`compression_sharp`](Renyi/Sharpness.lean) constructs equality for every nonnegative triple of block norms on a common diagonal coordinate. This construction has no analytic hypotheses. The full equality characterization in Proposition A.11 is given in the paper. |
| Section A.1 | [Unitary normal form](Renyi/TriangularNormalForm.lean), [simultaneous pinching](Renyi/OuterPinching.lean), [diagonal Gram moments](Renyi/DiagonalMoments.lean), [scalar continuity and homogeneity](Renyi/ScalarRegularity.lean) and the [perspective argument](Renyi/ScalarPerspective.lean) give [square compression from joint convexity](Renyi/TriangularCompression.lean). |
| Lemmas A.3 and A.5 | The [scalar kernel comparison](Renyi/KernelToCost.lean) yields the [two-compression estimate](Renyi/TwoCompressions.lean) using the ordinary and mixed spectral moments. |
| Proposition A.2 and Lemma A.4 | [Tangent estimates and divided differences](Renyi/TriangularHessian.lean) and [the Hessian calculation](Renyi/CompressionHessian.lean) give nonnegativity on spectral data. [Continuity](Renyi/CompressionContinuity.lean) extends convexity to the closed cone. |
| Section A.4 | [Jump identities and integral pairings](Renyi/StieltjesKernel.lean), the [Euler product comparison, rotation and Schur test](Renyi/KernelContraction.lean), and [the two density regimes](Renyi/KernelToCost.lean) implement the kernel argument subject to the integral data above. |

## Channel theorems

| Manuscript result | What Lean proves | Source |
| --- | --- | --- |
| Theorem 1.1 and Proposition 2.4, order zero | Strong additivity of the minimum logarithm of output rank. The proof handles mixed inputs to both channels and to their tensor product. | [`strong_additivity_order_zero`](Renyi/KrausMinRank.lean) · [rank argument](Renyi/MinRank.lean) · [entropy](Renyi/RankEntropy.lean) |
| Theorem 1.1, order one half | Strong additivity. The proof constructs the Schmidt branches, simultaneously triangularizes the coefficient matrices, applies rectangular trace-norm compression, and bounds the entropy of their average. | [`qubit_half_strongly_additive`](Renyi/HalfAdditivity.lean) · [branch bound](Renyi/HalfBranchBound.lean) |
| Theorem 1.1, order one | Strong additivity of the minimum output von Neumann entropy. The proof uses the qubit ensemble entropy bound from the pinned qubit formalization. | [`qubit_minimumOutputVonNeumannBits_stronglyAdditive`](Renyi/VonNeumann.lean) |
| Theorem 1.1, every integer order $p\ge2$ | Strong additivity. The proof expands the integer moment into closed walks and bounds each term by Schatten Hölder. It derives the upper compression used by the channel theorem. | [`qubit_integer_strongly_additive`](Renyi/IntegerAdditivity.lean) · [integer moment bound](Renyi/IntegerCompression.lean) · [rectangular padding](Renyi/SquarePadding.lean) |
| Theorem 1.1, all finite real orders $p\ge1$ | Strong additivity. For $1<p<2$ a determinant comparison yields upper triangular Schatten compression. For $p>2$ a positive-block comparison at the conjugate order $p/(p-1)$ gives the bound by duality. Lean supplies both matrix estimates and treats $p=1,2$ by their endpoint proofs. | [`qubit_strong_additivity_ge_one`](Renyi/KingCompression.lean) · [fractional triangular comparison](Renyi/FangCompression.lean) · [duality](Renyi/KingDuality.lean) |
| Theorem 1.1, order infinity | Strong additivity. A dimension-dependent factor in the moment estimate gives an entropy error that vanishes as the order tends to infinity. This proof closes independently of the fractional-order matrix inequality. | [`qubit_infinity_strongly_additive`](Renyi/FromCompression.lean) · [dimension estimate](Renyi/DimensionCompression.lean) · [limit](Renyi/InfinityDefect.lean) |
| Proposition 2.3, all orders | In arbitrary finite dimensions, the joint minimum output entropy is at least the partner's minimum. Any channel with a pure output is therefore strongly additive at every order. For a qubit-to-qubit channel of Choi rank at most two, Lean constructs the required pure output. | [Zero](Renyi/PureOutputZero.lean) · [finite orders other than one](Renyi/PureOutput.lean) · [one](Renyi/PureOutputOne.lean) · [CPTP formulation](Renyi/OneSpectralBridge.lean) · [infinity](Renyi/PureOutputEndpoint.lean) · [Kraus pencil](Renyi/SmallEnvironment.lean) |
| Theorem 1.1, $1/2<p<1$ | The channel proof combines triangular compression with the two-branch reduction. The formal statement still takes the analytic inputs listed [above](#intermediate-orders). | [`strong_additivity_of_inputs`](Renyi/JointAdditivity.lean) · [channel reduction](Renyi/FromCompression.lean) |
| Equation (1.3), $1/2<p<1$ | Iteration gives all tensor powers under those analytic inputs, with index $k$ representing $k+1$ uses. | [`tensor_powers_of_inputs`](Renyi/JointAdditivity.lean) · [induction](Renyi/ChannelConsequences.lean) |
| Unital qubit channels, $0<p<1$ | Strong additivity with every finite-dimensional partner. The only extra hypothesis is $\mathcal A(I)=I$. Lean proves the standard form and King’s decomposition into phase-damping channels whose rotated input marginal has equal diagonal entries, then applies the reverse Araki–Lieb–Thirring inequality to each branch. | [`strong_additivity`](Renyi/UnitalAdditivity.lean) · [canonical form](Renyi/UnitalCanonical.lean) · [balanced decomposition](Renyi/UnitalGeometry.lean) · [moment bound](Renyi/SchurMoment.lean) · [King, Lemma 4](https://arxiv.org/abs/quant-ph/0103156) |
| Entanglement-breaking channels, $0<p<1$ | Strong additivity with any finite-dimensional partner. Reverse Araki–Lieb–Thirring bounds the joint output moment of a measure-and-prepare representation. The theorem accepts arbitrary measurement effects and mixed prepared states. | [`strongly_additive_measure_prepare`](Renyi/MeasurePrepareAdditivity.lean) · [rank-one Kraus form](Renyi/MeasurePrepareForm.lean) · [frame inequality](Renyi/EntanglementBreaking.lean) |
| Depolarizing tensor squares, $0<p<1$ | An explicit four-Pauli Kraus channel satisfies the two-copy identity for every physical $-1/3\le\lambda\le1$. The spectrum comparison covers all pure inputs, then concavity handles mixed inputs. The result also applies after preprocessing by any channel that can produce a pure qubit state. | [`pauliChannel_square_additivity`](Renyi/DepolarizingPauli.lean) · [minimum moments](Renyi/DepolarizingMinimum.lean) · [preprocessing](Renyi/DepolarizingPreprocess.lean) |
| Actual two-copy output, $1/2<p<1$ | Choose a one-copy output $w$ of smallest determinant. Lean proves that an output $\sigma$ of two uses with $\det\sigma\le\det(w\otimes w)$ obeys the product lower bound at every intermediate order. Both endpoint moment comparisons follow from their unconditional channel theorems. | [`exists_benchmark` and `output_bound`](Renyi/TensorSquareSpectrum.lean) · [existence of a common one-copy optimizer](Renyi/QubitBenchmark.lean) |
| Four-eigenvalue test, $1/2<p<1$ | For spectra $x,y$ of trace one, suppose the purity of $x$ is at most that of $y$ and the half-order moment of $x$ is at least that of $y$. If the product of the eigenvalues of $x$ is at most that of $y$, then the moment of $x$ dominates at every intermediate order. A further criterion treats some larger determinants. | [`two_qubit` and `from_half_of_coefficients`](Renyi/SpectrumQuartic.lean) · [single-crossing proof](Renyi/SpectrumCrossing.lean) |
| Classical-input channels, $0<p<1$ | Strong additivity with any partner for channels that measure an input basis and prepare an arbitrary density matrix for each outcome. Concavity of the trace power applies to a mixture of products of actual one-copy outputs. | [`strongly_additive`](Renyi/ClassicalInput.lean) |

At order one the spectral Kraus formulation and the bundled CPTP formulation give the same minimum output von Neumann entropy in bits. Their correspondence preserves tensor products. The project also proves the two-sided limit for each finite spectrum, including zero eigenvalues, and convergence of the optimized minimum from below. [Agreement of the two formulations](Renyi/OneSpectralBridge.lean) · [Fixed-spectrum limit](Renyi/OneLimit.lean) · [Optimized limit](Renyi/PureOutputOne.lean)

## Matrix arguments

| Manuscript location | What Lean proves | Source |
| --- | --- | --- |
| Lemmas 2.1 and 2.2 | Binary spectra from trace and determinant, entropy monotonicity, and entrywise monotonicity of the scalar triangle's Schatten expression. | [Entropy bounds](Renyi/EntropyBounds.lean) · [scalar triangle](Renyi/ScalarTriangle.lean) |
| Lemma 3.1 and Proposition 3.2 | The two-plane split using the average of two unitaries, the averaged reduced-output identity, simultaneous triangularization, and the determinant comparison for the branch coefficients. | [Frame splitting](Renyi/FrameSplitting.lean) · [triangular branches](Renyi/TriangularBranches.lean) · [branch determinant](Renyi/BranchDeterminant.lean) |
| Theorem 1.2 at $q=1$ and Theorem 3.3 | Lower triangular compression at $q=1$ for compatible rectangular blocks. Upper triangular compression for all real $q\ge2$ and at $q=\infty$. | [Rectangular trace norm](Renyi/TraceCompression.lean) · [fractional proof for $2<q<4$](Renyi/FangCompression.lean) · [duality for $q>4$](Renyi/KingDuality.lean) · [even indices and endpoints](Renyi/IntegerCompressionSquare.lean) · [operator norm](Renyi/OperatorCompression.lean) |
| Positive-block argument for Theorem 3.3, $q>4$ | A singular-value decomposition makes the off-diagonal block diagonal. A Schur complement, Hadamard’s determinant inequality and scalar aggregation give King's lower comparison for positive blocks at the conjugate order. Duality gives the upper triangular bound. | [Positive-block proof](Renyi/KingCompression.lean) · [determinant bound](Renyi/KingPinching.lean) · [moment transfer](Renyi/KingTransfer.lean) · [duality](Renyi/KingDuality.lean) · [King](https://arxiv.org/abs/quant-ph/0302069) · [Audenaert, Section 4.4](https://arxiv.org/abs/math/0702186) |
| Auxiliary scalar estimates | The scalar gradient formula, strict bounds for the exterior weights, and the three zero-block inequalities. The scalar tangent inequality uses the diagonal-block subadditivity proved by King and Nathanson. The dimension reduction uses the independently proved strict weight bounds. | [Gradient](Renyi/ScalarWeights.lean) · [strict weight bounds](Renyi/ScalarWeightBounds.lean) · [scalar support](Renyi/ScalarSupport.lean) · [zero blocks](Renyi/PositiveAntinorm.lean) · [King–Nathanson](https://arxiv.org/abs/math/0312194) |
| Variational reduction | Compactness gives a violating minimizer if compression fails. The rectangular Schatten moment is differentiable even at singular matrices for $p>1/2$. Differentiation gives the stationary equations and weighted inequalities. | [Minimizer](Renyi/RatioMinimum.lean) · [differentiation](Renyi/SchattenDifferential.lean) · [stationarity](Renyi/Variational.lean) · [weighted bounds](Renyi/VariationalKernel.lean) |
| Reduction to square blocks | The stationary equations give the kernel and range inclusions. Compression to blocks of size equal to the rank of the middle block preserves all four nonzero Gram spectra with multiplicities. Padding yields the stated fixed-size comparison. | [Rank reduction](Renyi/RankReduction.lean) · [padding and comparison](Renyi/BoundedCompression.lean) · [complete implication](Renyi/RestrictedPartners.lean) |

The auxiliary variational reduction avoids padding to the largest of all four block dimensions in Lean. The [fixed-channel criterion](Renyi/ChannelPencil.lean) and the [size-two specialization](Renyi/RestrictedPartners.lean) are also available as independent sufficient conditions.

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

The [package root](Renyi.lean) imports all 151 proof modules. The [audit](RenyiAudit.lean) also prints selected axiom reports, including those for all five declarations in `Renyi.JointAdditivity`. The complete theorem count is computed at build time.
