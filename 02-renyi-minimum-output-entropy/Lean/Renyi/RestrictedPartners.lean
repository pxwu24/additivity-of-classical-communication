import Renyi.SmallPartners
import Renyi.ShapeWitness
import Renyi.RatioMinimum
import Renyi.SchattenDifferential
import Renyi.SmallEnvironment

/-! The variational reduction from rectangular to square blocks.
`Renyi.JointAdditivity` supplies the square comparison from joint convexity
and applies it at the output dimension of an arbitrary partner. -/
noncomputable section
namespace Renyi.RestrictedPartners
open Matrix RenyiChannels Renyi.HalfOrder Renyi.BoundedCompression Renyi.SmallPartners
open Renyi.GeneralCompression

/-- Compactness, differentiability and the stationary equations give a
weighted violating witness for every violating finite rectangular shape. -/
theorem weighted_witness {p : ℝ} (hp : 1/2 < p) (hp' : p < 1)
    (r s t u : Type*) [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u] :
    HasWeightedWitness p r s t u := by
  rintro ⟨L,M,N,hnot⟩
  have hpos : 0 < p := by linarith
  obtain ⟨δ,A,B,C,hd,hm,hn⟩ := RatioMinimum.exists_violating_minimizer hpos L M N hnot
  have h := ShapeWitness.weighted_minimizer hpos hp' hd A B C hm
    (SchattenDifferential.hasMassDerivative hp _) (SchattenDifferential.hasMassDerivative hp _)
    (SchattenDifferential.hasMassDerivative hp _) (SchattenDifferential.hasMassDerivative hp _)
  exact ⟨A,B,C,hn,h.2⟩

/-- The size-d square inequality suffices when one middle dimension is at most d. -/
theorem lower_compression_of_square {p : ℝ} (hp : 1/2 < p) (hp' : p < 1) {d : ℕ}
    (sq : SquareLower p d) {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]
    (shape : Fintype.card s ≤ d ∨ Fintype.card t ≤ d)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : LowerCompressionAt p L M N :=
  lower_of_bounded_shape (by linarith : p≠0) sq shape (weighted_witness hp hp' _ _ _ _) L M N

/-- The conditional channel theorem for bounded output dimension or bounded
Kraus rank. The given Kraus presentation of the partner need not be minimal. -/
theorem additive_with_bounded_partner {J P : Basis} {p : ℝ} (hp : 1/2 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (D : Channel J P) {d : ℕ} (sq : SquareLower p d)
    (hd : P.dim ≤ d ∨ HasKrausRepresentationAtMost D d) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D :=
  SmallPartners.additive_with_bounded_partner (by linarith) hp' C D sq hd
    (fun _ _ => weighted_witness hp hp' _ _ _ _)

/-- Specialization to two qubit channels using Theorem 1.2 in square size two. -/
theorem qubit_pair_additive_of_two_by_two {p : ℝ} (hp : 1/2 < p) (hp' : p < 1)
    (C D : Channel Qubit Qubit) (I2 : SquareLower p 2) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D :=
  additive_with_bounded_partner hp hp' C D I2 (Or.inl (by decide))

/-- Given compression in one square size, all copy numbers up to the
corresponding bound are additive. Index j represents j+1 copies. -/
theorem additive_through_copies {p : ℝ} (hp : 1/2 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (N : ℕ) (sq : SquareLower p (2^(N+1)))
    (j : ℕ) (hj : j ≤ N+1) :
    minEntropy p (C.copies j) = ((j+1 : ℕ):ℝ) * minEntropy p C :=
  SmallPartners.additive_through_copies (by linarith) hp' C N sq
    (fun _ _ _ _ => weighted_witness hp hp' _ _ _ _) j hj

/-- An unconditional weak-range class, independent of the representation used
to compute the tensor product. -/
theorem qubit_small_kraus_strongly_additive {J P : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (D : Channel J P) (hc : HasKrausRepresentationAtMost C 2) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  obtain ⟨E,henv,heq⟩ := hc
  obtain ⟨ρ,σ,hout,hpure⟩ := SmallEnvironment.exists_pure_output E henv
  exact PureOutput.pure_output_strong_additivity C D ⟨ρ,σ,(heq _).trans hout,hpure⟩ hp hp'

end Renyi.RestrictedPartners
