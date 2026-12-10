import Renyi.HalfInput
import Renyi.HalfBranchBound
import Renyi.TriangularBranches
import Renyi.HalfOrder
import Renyi.HalfQubit
import Renyi.CoefficientFrames
import Renyi.SchmidtInputs

/-! The two Stinespring branches for all entangled qubit-partner inputs at order one half. -/
noncomputable section
namespace Renyi.HalfAdditivity
open RenyiChannels Renyi.HalfOrder Renyi.PureOutput Renyi.CoefficientFrames Matrix
open scoped Matrix Kronecker ComplexOrder BigOperators

private theorem unit_col (U : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    ∑ j, U.val.col i j * star (U.val.col i j) = 1 := by
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply, mul_comm] using
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i) hU

private theorem moment_of_split {J B : Basis} (C : Channel Qubit Qubit) (D : Channel J B)
    (hn : ¬ ∃ (ρ : SpectralState Qubit) (σ : SpectralState Qubit), C.apply ρ.matrix = σ.matrix ∧ σ.IsPure)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ)
    (lower : ∀ (T S : Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ), 0 ≤ δ →
      (T*Tᴴ).trace = 1 → (S*Sᴴ).trace = 1 → δ ≤ ‖T.det‖ → δ ≤ ‖S.det‖ →
      minMoment (1/2) D * Real.sqrt (1 + 2*δ) ≤
      (T ⊗ₖ coefficient D (Y.row 0) + S ⊗ₖ coefficient D (Y.row 1)).traceNorm) :
    minMoment (1/2) C * minMoment (1/2) D ≤ RenyiAntinorm.trPower (1/2)
      (jointOutput (coefficient C (U.val.col 0)) (coefficient C (U.val.col 1))
        (coefficient D (Y.row 0)) (coefficient D (Y.row 1))) := by
  let X := coefficient C (U.val.col 0)
  let W := coefficient C (U.val.col 1)
  let L := coefficient D (Y.row 0)
  let N := coefficient D (Y.row 1)
  obtain ⟨F⟩ := exists_coefficient_branches X W
    (HalfQubit.coefficient_gram_isUnit_of_no_pure_output C hn _ (unit_col U 0))
    (HalfQubit.coefficient_gram_isUnit_of_no_pure_output C hn _ (unit_col U 1))
  let c := minMoment (1/2) C
  let δ := (c^2 - 1)/2
  have hc : 1 ≤ c := minMoment_ge_one (by norm_num) C
  have hδ : 0 ≤ δ := by dsimp [δ]; nlinarith [sq_nonneg (c-1)]
  have hroot : Real.sqrt (1 + 2*δ) = c := by
    rw [show 1+2*δ=c^2 by dsimp [δ]; ring,Real.sqrt_sq (by linarith)]
  have onecopy (i : Fin 2) (T : Matrix (Fin 2) (Fin 2) ℂ)
      (eq : T*Tᴴ = coefficient C (U.val.col i) * (coefficient C (U.val.col i))ᴴ) :
      (T*Tᴴ).trace = 1 ∧ δ ≤ ‖T.det‖ := by
    let v := U.val.col i
    have ht : (vecMulVec v (star v)).trace = 1 := unit_col U i
    obtain ⟨ρ,hr⟩ := SpectralState.exists_of_density (I := Qubit) (vecMulVec v (star v))
      (posSemidef_vecMulVec_self_star _) ht
    have hout : C.apply ρ.matrix = T*Tᴴ := by rw [hr, partner_output_gram, eq]
    have hd := HalfQubit.half_minMoment_sq_le_one_add_two_norm_det C ρ T hout
    refine ⟨?_,?_⟩
    · rw [← hout,C.preserves_trace,ρ.matrix_trace]
    · dsimp [δ,c]
      linarith
  have hT := onecopy 0 F.first F.first_gram
  have branch (S : Matrix (Fin 2) (Fin 2) ℂ) (hh : S*Sᴴ=W*Wᴴ) :
      c * minMoment (1/2) D ≤ RenyiAntinorm.trPower (1/2) (jointOutput F.first S L N) := by
    have hS := onecopy 1 S hh
    have h := lower F.first S δ hδ hT.1 hS.1 hT.2 hS.2
    rw [hroot, mul_comm, traceNorm_eq_left_gram] at h
    exact h
  have h₁ := branch _ F.plus_gram
  have h₂ := branch _ F.minus_gram
  let A := jointOutput F.first F.plus L N
  let B' := jointOutput F.first F.minus L N
  let H := jointOutput X W L N
  have he : A + B' = H + H := F.tensor_reduced_output_split L N
  have hs : (1/2 : ℝ) • A + (1/2 : ℝ) • B' = H := by
    rw [← smul_add,he,smul_add,← add_smul]
    norm_num
  have conc := RenyiAntinorm.trPower_concave (p := 1/2) (by norm_num) (by norm_num)
    (A := A) (B := B') (posSemidef_self_mul_conjTranspose _) (posSemidef_self_mul_conjTranspose _)
    (s := 1/2) (t := 1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [hs] at conc
  change c * minMoment (1/2) D ≤ RenyiAntinorm.trPower (1/2) A at h₁
  change c * minMoment (1/2) D ≤ RenyiAntinorm.trPower (1/2) B' at h₂
  change c * minMoment (1/2) D ≤ RenyiAntinorm.trPower (1/2) H
  linarith

/-- Strong additivity at order one half for every finite-dimensional partner.
The only constraints on the channel arguments are Kraus completeness. -/
theorem qubit_half_strongly_additive {J B : Basis} (C : Channel Qubit Qubit) (D : Channel J B) :
    minEntropy (1/2) (C.tensor D) = minEntropy (1/2) C + minEntropy (1/2) D := by
  classical
  by_cases h : ∃ (ρ : SpectralState Qubit) (σ : SpectralState Qubit),
      C.apply ρ.matrix = σ.matrix ∧ σ.IsPure
  · exact pure_output_strong_additivity C D h (by norm_num) (by norm_num)
  apply HalfInput.additive_of_schmidt_gram
  intro U Y w hY hw hsum
  apply moment_of_split C D h U Y
  intro T S δ hδ hT hS hdT hdS
  obtain ⟨R⟩ := TriangularBranches.exists_rotations T S
  have ht := HalfBranchBound.triangular_pair_blocks D (R.rotate T) (R.rotate S) Y w hY hw hsum
    R.zero_first R.zero_second ((R.rotate_gram_trace T).trans hT)
    ((R.rotate_gram_trace S).trans hS) δ hδ (by rw [R.rotate_det_norm]; exact hdT)
    (by rw [R.rotate_det_norm]; exact hdS)
  rw [← R.traceNorm_triangle]
  exact ht

end Renyi.HalfAdditivity
