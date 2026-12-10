import Renyi.HalfInput
import Renyi.CoefficientFrames
import Renyi.HalfQubit

/-! Normalized branches for arbitrary Schmidt data and Jensen bounds for their
positive real matrix powers. -/
noncomputable section
namespace Renyi.GeneralBranches
open RenyiChannels Renyi.HalfOrder Renyi.PureOutput Renyi.CoefficientFrames Matrix
open scoped Matrix Kronecker ComplexOrder BigOperators

private theorem statePower {O : Basis} (σ : SpectralState O) (p : ℝ) :
    RenyiAntinorm.trPower p σ.matrix = RenyiBounds.moment p σ.w := by
  rw [RenyiAntinorm.trPower_eq_sum_eigenvalues _ σ.matrix_positive, state_moment_eq_spectral]

/-- Upper Jensen bound at a midpoint of density matrices, at arbitrary orders above one. -/
theorem midpoint_power_upper {O : Basis} (p : ℝ) (hp : 1 ≤ p)
    (A B H : Matrix O.ι O.ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hH : H.PosSemidef) (tA : A.trace=1) (tB : B.trace=1) (tH : H.trace=1)
    (he : H = (1/2 : ℂ) • (A + B)) :
    RenyiAntinorm.trPower p H ≤ (RenyiAntinorm.trPower p A + RenyiAntinorm.trPower p B) / 2 := by
  obtain ⟨α,hα⟩ := SpectralState.exists_of_density (I := O) A hA tA
  obtain ⟨β,hβ⟩ := SpectralState.exists_of_density (I := O) B hB tB
  obtain ⟨η,hη⟩ := SpectralState.exists_of_density (I := O) H hH tH
  let f : Bool → SpectralState O := fun b => if b then α else β
  have hmix : η.matrix = ∑ i : Bool, (1/2 : ℝ) • (f i).matrix := by
    rw [hη,he]
    simp [f, hα, hβ, smul_add]
    ext i j
    simp [Complex.real_smul]
  have h := moment_mixture_upper hp η f (fun _ => 1/2) (by intro; norm_num) (by norm_num) hmix
  simp [f] at h
  rw [← hη,← hα,← hβ,statePower,statePower,statePower]
  linarith

/-- Lower Jensen bound at the same midpoint below one. -/
theorem midpoint_power_lower {i : Type*} [Fintype i] [DecidableEq i] (p : ℝ) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (A B H : Matrix i i ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (he : H = (1/2 : ℂ) • (A + B)) :
    (RenyiAntinorm.trPower p A + RenyiAntinorm.trPower p B) / 2 ≤ RenyiAntinorm.trPower p H := by
  have h := RenyiAntinorm.trPower_concave hp hp' hA hB (s := 1/2) (t := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have hm : (1/2 : ℝ) • A + (1/2 : ℝ) • B = H := by
    rw [← smul_add, he]
    ext i j
    simp [Complex.real_smul, mul_add]
  rw [hm] at h
  linarith

private theorem unit_col (U : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    ∑ j, U.val.col i j * star (U.val.col i j) = 1 := by
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply, mul_comm] using
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i) hU

/-- The two original column Grams are realized one-copy channel outputs. -/
theorem column_state (C : Channel Qubit Qubit) (U : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    ∃ ρ : SpectralState Qubit, C.apply ρ.matrix =
      coefficient C (U.val.col i) * (coefficient C (U.val.col i))ᴴ := by
  let v := U.val.col i
  obtain ⟨ρ,hr⟩ := SpectralState.exists_of_density (I := Qubit) (vecMulVec v (star v))
      (posSemidef_vecMulVec_self_star _) (show (vecMulVec v (star v)).trace=1 from unit_col U i)
  exact ⟨ρ,by rw [hr, partner_output_gram]⟩

/-- All Schmidt inputs in the channel problem have normalized square branches.
The partner rows may include a zero Schmidt weight. -/
theorem split_schmidt {J B : Basis} (C : Channel Qubit Qubit) (D : Channel J B)
    (hn : ¬ ∃ (ρ : SpectralState Qubit) (σ : SpectralState Qubit), C.apply ρ.matrix = σ.matrix ∧ σ.IsPure)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ)
    (hY : Y*Yᴴ = diagonal (fun j => (w j : ℂ))) (hsum : ∑ j,w j=1) :
    let X := coefficient C (U.val.col 0)
    let W := coefficient C (U.val.col 1)
    let L := coefficient D (Y.row 0)
    let N := coefficient D (Y.row 1)
    let H := jointOutput X W L N
    ∃ F : Branches X W,
      let A := jointOutput F.first F.plus L N
      let B' := jointOutput F.first F.minus L N
      H.trace = 1 ∧ A.trace = 1 ∧ B'.trace = 1 ∧ H = (1/2 : ℂ) • (A+B') := by
  dsimp only
  let X := coefficient C (U.val.col 0)
  let W := coefficient C (U.val.col 1)
  let L := coefficient D (Y.row 0)
  let N := coefficient D (Y.row 1)
  obtain ⟨F⟩ := exists_coefficient_branches X W
    (HalfQubit.coefficient_gram_isUnit_of_no_pure_output C hn _ (unit_col U 0))
    (HalfQubit.coefficient_gram_isUnit_of_no_pure_output C hn _ (unit_col U 1))
  have cross (i j : Fin 2) : ((coefficient D (Y.row i)) * (coefficient D (Y.row j))ᴴ).trace =
      (diagonal (fun k => (w k : ℂ))) i j := by
    rw [SchmidtInputs.coefficient_cross_trace, ← hY]
    rfl
  have ht (i : Fin 2) : (coefficient C (U.val.col i) * (coefficient C (U.val.col i))ᴴ).trace=1 := by
    rw [SchmidtInputs.coefficient_cross_trace,unit_col]
  have hLN : (L*Nᴴ).trace=0 := by simpa [L,N] using cross 0 1
  have hH : (jointOutput X W L N).trace = 1 := by
    simp only [jointOutput, X,W,L,N, conjTranspose_add,conjTranspose_kronecker,
      Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_add,
      Matrix.trace_kronecker, cross, ht, diagonal_apply_eq]
    have hw : (w 0 : ℂ) + (w 1 : ℂ) = 1 := by exact_mod_cast (Fin.sum_univ_two w).symm.trans hsum
    simpa using hw
  have h := F.tensor_density_midpoint L N hLN hH
  exact ⟨F,hH,h.2.1,h.2.2.2.1,h.2.2.2.2⟩

end Renyi.GeneralBranches
