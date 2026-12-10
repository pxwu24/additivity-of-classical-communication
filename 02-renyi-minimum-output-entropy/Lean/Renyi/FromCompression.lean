import Renyi.GeneralBranches
import Renyi.GeneralInput
import Renyi.CompressionBranchUpper
import Renyi.CompressionBranchLower
import Renyi.GeneralCompression
import Renyi.InfinityDefect
import Renyi.DimensionCompression
import Renyi.FourthOrderBridge
import Renyi.PureOutputEndpoint

/-! Strong additivity from upper or lower compression on a common two-dimensional
matrix space. The order-two and order-infinity specializations are unconditional. -/
noncomputable section
namespace Renyi.FromCompression
open RenyiChannels Renyi.HalfOrder Renyi.PureOutput Renyi.CoefficientFrames
open Renyi.GeneralCompression Renyi.GeneralBranches Renyi.GeneralInput Matrix
open scoped Matrix Kronecker ComplexOrder BigOperators

/-- An inequality on triples of blocks in the span of two matrices. This
includes dependent generators, one-dimensional spaces, and zero blocks. -/
def OnPencils {m n : Type*}
    (pred : Matrix m n ℂ → Matrix m n ℂ → Matrix m n ℂ → Prop) : Prop :=
  ∀ (A B : Matrix m n ℂ) (a b c d e f : ℂ),
    pred (a • A + b • B) (c • A + d • B) (e • A + f • B)

/-- The reverse norm comparison is only required on two-dimensional spaces
of the partner's block shape, exactly as in the conditional theorem. -/
theorem qubit_additive_of_lower {J P : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (D : Channel J P)
    (compress : OnPencils (m := P.ι) (n := D.env.ι) (LowerCompressionAt p)) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  classical
  by_cases pure : ∃ (ρ : SpectralState Qubit) (σ : SpectralState Qubit),
      C.apply ρ.matrix = σ.matrix ∧ σ.IsPure
  · exact pure_output_strong_additivity C D pure hp hp'
  apply additive_of_schmidt_lower hp hp'
  intro U Y w hY hw hsum
  let X := coefficient C (U.val.col 0)
  let W := coefficient C (U.val.col 1)
  let L := coefficient D (Y.row 0)
  let N := coefficient D (Y.row 1)
  obtain ⟨F,hH,hA,hB,he⟩ := split_schmidt C D pure U Y w hY hsum
  obtain ⟨ρ₀,h₀⟩ := column_state C U 0
  obtain ⟨ρ₁,h₁⟩ := column_state C U 1
  have bound (S : ScalarTriangle.Mat) (hS : S*Sᴴ = W*Wᴴ) :
      minMoment p C * minMoment p D ≤ RenyiAntinorm.trPower p (jointOutput F.first S L N) := by
    obtain ⟨R⟩ := TriangularBranches.exists_rotations F.first S
    apply CompressionBranchLower.branch_lower hp hp' C D ρ₀ ρ₁ F.first S
      (h₀.trans F.first_gram.symm) (h₁.trans hS.symm) R Y w hY hw hsum
    apply compress
  have h₁' := bound _ F.plus_gram
  have h₂' := bound _ F.minus_gram
  have hmid := midpoint_power_lower p hp.le hp'.le _ _ _ (posSemidef_self_mul_conjTranspose _)
    (posSemidef_self_mul_conjTranspose _) he
  change minMoment p C * minMoment p D ≤ RenyiAntinorm.trPower p (jointOutput X W L N)
  change (RenyiAntinorm.trPower p (jointOutput F.first F.plus L N) + RenyiAntinorm.trPower p (jointOutput F.first F.minus L N)) / 2 ≤ RenyiAntinorm.trPower p (jointOutput X W L N) at hmid
  linarith only [h₁',h₂',hmid]

/-- A shape-dependent factor in the matrix moment comparison transfers intact
to the optimized tensor-channel moment. -/
theorem maxMoment_le_of_upper_factor {J P : Basis} {p : ℝ} (hp : 1 < p)
    (C : Channel Qubit Qubit) (D : Channel J P) (k : ℝ) (hk : 1 ≤ k)
    (compress : OnPencils (m := P.ι) (n := D.env.ι) (fun L M N =>
      gramMass p (fromBlocks L 0 M N) ≤ k * gramMass p (normTriangle p L M N))) :
    maxMoment p (C.tensor D) ≤ k * (maxMoment p C * maxMoment p D) := by
  classical
  by_cases pure : ∃ (ρ : SpectralState Qubit) (σ : SpectralState Qubit),
      C.apply ρ.matrix = σ.matrix ∧ σ.IsPure
  · have h := (tensor_additive_iff_maxOutputNorm_multiplicative hp C D).mp
      (pure_output_strong_additivity_above_one C D pure hp)
    have c : 0 < maxMoment p C := maxMoment_pos hp _
    have d : 0 < maxMoment p D := maxMoment_pos hp _
    have t : 0 < maxMoment p (C.tensor D) := maxMoment_pos hp _
    unfold maxOutputNorm at h
    have eq : maxMoment p (C.tensor D) = maxMoment p C * maxMoment p D := by
      rw [← Real.mul_rpow c.le d.le] at h
      exact (Real.rpow_left_inj t.le (mul_nonneg c.le d.le) (by positivity)).mp h
    rw [eq]
    exact le_mul_of_one_le_left (mul_nonneg c.le d.le) hk
  apply maxMoment_le_of_schmidt_bound hp
  intro U Y w hY hw hsum
  let X := coefficient C (U.val.col 0)
  let W := coefficient C (U.val.col 1)
  let L := coefficient D (Y.row 0)
  let N := coefficient D (Y.row 1)
  obtain ⟨F,hH,hA,hB,he⟩ := split_schmidt C D pure U Y w hY hsum
  obtain ⟨ρ₀,h₀⟩ := column_state C U 0
  obtain ⟨ρ₁,h₁⟩ := column_state C U 1
  have bound (S : ScalarTriangle.Mat) (hS : S*Sᴴ = W*Wᴴ) :
      RenyiAntinorm.trPower p (jointOutput F.first S L N) ≤ k * (maxMoment p C * maxMoment p D) := by
    apply CompressionBranchUpper.branch_upper hp C D ρ₀ ρ₁ F.first S
      (h₀.trans F.first_gram.symm) (h₁.trans hS.symm) Y w hY hw hsum k (zero_le_one.trans hk)
    intro a b c d e f
    simpa only [coefficientTriangle, HalfBranchBound.coefficient_combine] using compress (coefficient D (Y 0)) (coefficient D (Y 1)) a b c d e f
  have h₁' := bound _ F.plus_gram
  have h₂' := bound _ F.minus_gram
  have hm := midpoint_power_upper (O := Qubit.prod P) p hp.le _ _ _
    (posSemidef_self_mul_conjTranspose _) (posSemidef_self_mul_conjTranspose _)
    (posSemidef_self_mul_conjTranspose _) hA hB hH he
  change RenyiAntinorm.trPower p (jointOutput X W L N) ≤ _
  change RenyiAntinorm.trPower p (jointOutput X W L N) ≤ (RenyiAntinorm.trPower p (jointOutput F.first F.plus L N) + RenyiAntinorm.trPower p (jointOutput F.first F.minus L N)) / 2 at hm
  linarith only [h₁',h₂',hm]

/-- At any finite order above one, upper triangular compression implies full
qubit-to-qubit strong additivity at that order. -/
theorem qubit_additive_of_upper {J P : Basis} {p : ℝ} (hp : 1 < p)
    (C : Channel Qubit Qubit) (D : Channel J P)
    (compress : OnPencils (m := P.ι) (n := D.env.ι) (UpperCompressionAt p)) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  have h := maxMoment_le_of_upper_factor hp C D 1 le_rfl (by
    intro A B a b c d e f
    have hc := compress A B a b c d e f
    unfold UpperCompressionAt gramNorm at hc
    rw [one_mul]
    exact (Real.rpow_le_rpow_iff (gramMass_nonneg _ _) (gramMass_nonneg _ _)
      (inv_pos.mpr (by linarith : 0<2*p))).mp hc)
  rw [one_mul] at h
  have he := le_antisymm h (maxMoment_tensor_ge_product hp C D)
  apply (tensor_additive_iff_maxOutputNorm_multiplicative hp C D).mpr
  simp [maxOutputNorm, he, Real.mul_rpow (maxMoment_pos hp C).le (maxMoment_pos hp D).le]

/-- Unconditional strong additivity at order two. -/
theorem qubit_two_strongly_additive {J P : Basis} (C : Channel Qubit Qubit) (D : Channel J P) :
    minEntropy 2 (C.tensor D) = minEntropy 2 C + minEntropy 2 D := by
  apply qubit_additive_of_upper (by norm_num)
  intro A B a b c d e f
  apply FourthOrderBridge.upperCompression_two

/-- Unconditional strong additivity at infinity. The finite-moment defect is
the number of output rows of the block triangle, independent of the order. -/
theorem qubit_infinity_strongly_additive {J P : Basis} (C : Channel Qubit Qubit) (D : Channel J P) :
    InfinityEndpoint.minimum (C.tensor D) = InfinityEndpoint.minimum C + InfinityEndpoint.minimum D := by
  let k : ℝ := Fintype.card (P.ι ⊕ P.ι)
  have hk : 1 ≤ k := by
    change 1 ≤ (Fintype.card (P.ι ⊕ P.ι) : ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card (P.ι ⊕ P.ι) from Fintype.card_pos)
  apply InfinityDefect.additive_at_infinity_of_moment_factor C D k hk
  intro n
  rw [mul_assoc]
  apply maxMoment_le_of_upper_factor (by linarith [Nat.cast_nonneg (α := ℝ) n]) C D k hk
  intro A B a b c d e f
  apply DimensionCompression.dimension_compression (by positivity)

end Renyi.FromCompression
