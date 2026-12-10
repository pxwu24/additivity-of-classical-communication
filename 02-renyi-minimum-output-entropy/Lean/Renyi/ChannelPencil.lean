import Renyi.RestrictedPartners

/-! For a fixed partner it suffices to test the reverse Schatten inequality on
triples of coefficient matrices of that specific channel. The tensor-square
specialization tests just the input pencil of the single qubit channel. -/
noncomputable section
namespace Renyi.ChannelPencil
open Matrix RenyiChannels Renyi.HalfOrder Renyi.PureOutput Renyi.CoefficientFrames
open Renyi.GeneralBranches Renyi.GeneralInput Renyi.GeneralCompression Renyi.HalfBranchBound
open scoped Matrix ComplexOrder BigOperators

/-- The three matrices must all come from the same fixed Kraus isometry. -/
def CoefficientLower {J P : Basis} (p : ℝ) (D : Channel J P) : Prop :=
  ∀ x y z : J.ι → ℂ, LowerCompressionAt p (coefficient D x) (coefficient D y) (coefficient D z)

/-- For qubit input the coefficient range is the span of two fixed matrices. -/
theorem coefficientLower_iff_fixed_pencil {P : Basis} (p : ℝ) (D : Channel Qubit P) :
    CoefficientLower p D ↔
      ∀ a b c d e f : ℂ,
        let A := coefficient D (fun i => if i = 0 then 1 else 0)
        let B := coefficient D (fun i => if i = 1 then 1 else 0)
        LowerCompressionAt p (a • A + b • B) (c • A + d • B) (e • A + f • B) := by
  classical
  let E : Matrix (Fin 2) (Fin 2) ℂ := 1
  have e0 : E 0 = fun i => if i=0 then 1 else 0 := by ext i; fin_cases i <;> rfl
  have e1 : E 1 = fun i => if i=1 then 1 else 0 := by ext i; fin_cases i <;> rfl
  have expand (v : Fin 2 → ℂ) : combine E (v 0) (v 1) = v := by
    ext i; fin_cases i <;> simp [combine,E]
  constructor
  · intro h a b c d e f
    simpa only [←e0, ←e1, ←coefficient_combine] using
      h (combine E a b) (combine E c d) (combine E e f)
  · intro h x y z
    simpa only [←e0, ←e1, ←coefficient_combine,expand] using h (x 0) (x 1) (y 0) (y 1) (z 0) (z 1)

/-- A channel-specific sufficient condition valid for all first qubit channels.
No pure-output premise is required. -/
theorem additive_with_fixed_partner {J P : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (D : Channel J P) (compress : CoefficientLower p D) :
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
  obtain ⟨F,_,_,_,he⟩ := split_schmidt C D pure U Y w hY hsum
  obtain ⟨ρ₀,h₀⟩ := column_state C U 0
  obtain ⟨ρ₁,h₁⟩ := column_state C U 1
  have bound (S : ScalarTriangle.Mat) (hS : S*Sᴴ = W*Wᴴ) :
      minMoment p C * minMoment p D ≤ RenyiAntinorm.trPower p (jointOutput F.first S L N) := by
    obtain ⟨R⟩ := TriangularBranches.exists_rotations F.first S
    apply CompressionBranchLower.branch_lower hp hp' C D ρ₀ ρ₁ F.first S
      (h₀.trans F.first_gram.symm) (h₁.trans hS.symm) R Y w hY hw hsum
    let v := fun i j => combine Y (R.rotate F.first i j) (R.rotate S i j)
    simpa only [v,coefficient_combine,TriangularBranches.Rotations.block,L,N,Matrix.row] using
      compress (v 0 0) (v 1 0) (v 1 1)
  have h₁' := bound _ F.plus_gram
  have h₂' := bound _ F.minus_gram
  have hmid := midpoint_power_lower p hp.le hp'.le _ _ _ (posSemidef_self_mul_conjTranspose _)
    (posSemidef_self_mul_conjTranspose _) he
  change minMoment p C * minMoment p D ≤ RenyiAntinorm.trPower p (jointOutput X W L N)
  change (RenyiAntinorm.trPower p (jointOutput F.first F.plus L N) +
    RenyiAntinorm.trPower p (jointOutput F.first F.minus L N)) / 2 ≤
    RenyiAntinorm.trPower p (jointOutput X W L N) at hmid
  linarith only [h₁',h₂',hmid]

/-- Conditional additivity for two uses of one channel, tested only on that channel. -/
theorem tensor_square_of_fixed_pencil {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (compress : CoefficientLower p C) :
    minEntropy p (C.tensor C) = 2 * minEntropy p C := by
  rw [two_mul]
  exact additive_with_fixed_partner hp hp' C C compress

end Renyi.ChannelPencil
