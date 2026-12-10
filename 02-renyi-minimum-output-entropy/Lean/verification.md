# Lean verification of the Rényi entropy manuscript

[Results by order](../README.md) · [Manuscript](../manuscript/qubit_renyi_additivity.pdf) · [All imports](Renyi.lean) · [Axiom audit](RenyiAudit.lean)

## Channel theorems

| Manuscript result | Scope checked by Lean | Source |
| --- | --- | --- |
| Theorem 1.1, order one | For every qubit-to-qubit CPTP map and every finite-dimensional partner, the minimum output von Neumann entropy in bits is additive. The infimum runs over all density inputs and is attained. The proof uses the ensemble entropy bound from the pinned qubit normal-form development. | [VonNeumann.lean](Renyi/VonNeumann.lean), `qubit_minimumOutputVonNeumannBits_stronglyAdditive` |
| Proposition 4.1 and Theorem 1.1, order zero | Strong additivity for all qubit-to-qubit channels and unrestricted finite partners. The theorem takes the infimum of the base-two logarithm of output rank over actual positive trace-one matrices, including entangled inputs to the tensor product. | [KrausMinRank.lean](Renyi/KrausMinRank.lean), `strong_additivity_order_zero`; [rank proof](Renyi/MinRank.lean), [density inputs](Renyi/RankEntropy.lean) |
| Theorem 1.1, order one half | Strong additivity for arbitrary qubit-to-qubit and partner Kraus channels. The proof constructs the two Schmidt branches, triangularizes them using a common pair of unitaries, applies rectangular trace-norm compression, and uses concavity of the square-root trace to pass to their average. | [HalfAdditivity.lean](Renyi/HalfAdditivity.lean), `qubit_half_strongly_additive`; [Schmidt inputs](Renyi/HalfInput.lean), [branch bound](Renyi/HalfBranchBound.lean) |
| Proposition 2.3, pure-output channels | At all finite positive orders different from one and at infinity, the minimum output entropy of a tensor product is at least the second factor's minimum. This proves strong additivity whenever the first channel has a rank-one output, in arbitrary finite dimensions. The simultaneous-singularity argument for qubit channels of Choi rank at most two is checked separately. | [PureOutput.lean](Renyi/PureOutput.lean), [infinity endpoint](Renyi/PureOutputEndpoint.lean); [BlockAlgebra.lean](Renyi/BlockAlgebra.lean) |
| Theorem 5.2, branch argument below one | The entropy/moment equivalence, finite-mixture Jensen inequality, reduction from mixed to pure inputs, and the implication from two equally weighted branch outputs with sufficient moment lower bounds to channel additivity. The statement of `tensor_additive_of_two_branches` lists the branch witnesses and the bound required for each branch. | [ChannelConsequences.lean](Renyi/ChannelConsequences.lean) |
| Theorem 1.1, orders above one and infinity | The equivalence of minimum-entropy additivity and maximal-output Schatten-norm multiplicativity at finite $p>1$. The dimension-dependent uniform entropy bound, convergence of the optimized entropies to order infinity, and additivity at infinity given additivity at integer orders $2,3,\ldots$. | [ChannelConsequences.lean](Renyi/ChannelConsequences.lean), [InfinityEndpoint.lean](Renyi/InfinityEndpoint.lean) |
| Corollary 5.9, tensor powers | Induction yields additivity through the stated number of copies from additivity against partners of bounded output dimension. The derivation of that hypothesis from square-block compression is a separate part of Section 5. | [ChannelConsequences.lean](Renyi/ChannelConsequences.lean), `minEntropy_tensor_powers` |

## Matrix results and outstanding steps

| Manuscript location | Result checked by Lean | Source |
| --- | --- | --- |
| Lemma 2.1 | Binary spectra from the determinant of a positive trace-one complex matrix, monotonicity at the endpoints, and the minimum criterion at finite positive orders different from one. | [EntropyBounds.lean](Renyi/EntropyBounds.lean) |
| Lemma 2.2 | Entrywise monotonicity of the scalar triangle's Schatten expression, plus its spectral-maximum and trace-norm versions. | [ScalarTriangle.lean](Renyi/ScalarTriangle.lean) |
| Lemma 3.1 and Proposition 3.2 | The average-of-two-unitaries formula for the overlap of two isometric frames, the split on their joint range, and the averaged reduced output identity. Principal-coordinate formulas, simultaneous triangularization, and the weighted determinant estimate are checked. | [FrameSplitting.lean](Renyi/FrameSplitting.lean), [SplitPlanes.lean](Renyi/SplitPlanes.lean), [BlockAlgebra.lean](Renyi/BlockAlgebra.lean) |
| Lemma 3.3(b), $q=1$ | Reverse trace-norm compression for arbitrary compatible rectangular blocks. The proof includes contraction of the unnormalized partial trace and the necessary isometric padding. | [TraceCompression.lean](Renyi/TraceCompression.lean), `traceNorm_rectangular_triangle_compression` |
| Lemma 3.3(a), $q=2,4,\infty$ | The Hilbert–Schmidt identity, fourth-moment upper compression via Hilbert–Schmidt Cauchy–Schwarz, and upper compression in the Euclidean operator norm for compatible rectangular blocks. | [BlockAlgebra.lean](Renyi/BlockAlgebra.lean), [FourthCompression.lean](Renyi/FourthCompression.lean), [OperatorCompression.lean](Renyi/OperatorCompression.lean) |
| Lemma 5.4 | The reverse Minkowski inequality for positive matrices and the left-, middle-, and right-zero triangular Gram cases. | [PositiveAntinorm.lean](Renyi/PositiveAntinorm.lean) |
| Lemma 5.6 | Kernel and range inclusions from inequalities between positive powers of the Gram matrices. The explicit square triangle has block size equal to the rank of the middle block and preserves all four nonzero Gram spectra, including multiplicities. | [BlockAlgebra.lean](Renyi/BlockAlgebra.lean), [RankReduction.lean](Renyi/RankReduction.lean) |

The end-to-end channel proofs above cover $p=0,1/2,1$. For $p>1$, the manuscript uses Fang's Theorem 3 at $q=2p$. Its full range and the channel-level norm estimates at that range have not yet been formalized in this version. [Fang](https://arxiv.org/abs/2609.14621)

For $1/2<p<1$, (I2) is the reverse compression inequality for three arbitrary complex two-by-two blocks at $q=2p$. The manuscript now states this explicitly as a hypothesis. The general noncommuting base case, the scalar-gradient and variational arguments in Lemmas 5.3 and 5.5, and the complete implication from (I2) to the restricted-partner theorem are outside the present formal proof. Below $1/2$, the public project records only the existence of counterexamples in the qubit setting.

## Reproduce the checks

From the repository root, with [elan](https://github.com/leanprover/elan) installed, run

```sh
cd 02-renyi-minimum-output-entropy/Lean
lake exe cache get
lake build
lake env lean RenyiAudit.lean
lake env leanchecker -v Renyi
```

The package pins Lean 4.34.0, mathlib, and the earlier qubit formalization. The default build checks both the project and its axiom audit. The audit checks that all local proof modules are imported, checks the transitive axioms of their public theorems, and fails on an additional axiom. It also displays the individual axiom reports. The standard foundations that occur are `propext`, `Classical.choice`, and `Quot.sound`.
