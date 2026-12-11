import Renyi.EntanglementBreaking

/-! Reverse moment bound for coherent Schur multipliers. The controls can be
chosen freely and their conditional Kraus amplitudes can be rectangular. -/
noncomputable section
namespace Renyi.SchurMoment
open Matrix RenyiAntinorm Renyi.EntanglementBreaking
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι b e : Type*} [Fintype ι] [DecidableEq ι] [Fintype b] [DecidableEq b]
  [Fintype e] [DecidableEq e]

theorem schur_lower {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (H : HermitianMat ι ℂ)
    (hH : 0 ≤ H) (F : ι → Matrix b e ℂ) :
    (∑ i, ((H ^ p).mat i i).re * trPower p (F i * (F i)ᴴ)) ≤
    trPower p (blockDiagonal F * ((1 : Matrix e e ℂ) ⊗ₖ H.mat) * (blockDiagonal F)ᴴ) := by
  let B := HermitianMat.kronecker (1 : HermitianMat e ℂ) H
  have hB : 0 ≤ B := HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.one.kronecker (HermitianMat.zero_le_iff.mp hH))
  let T (i : ι) : HermitianMat e ℂ := ⟨(F i)ᴴ * F i,(posSemidef_conjTranspose_mul_self _).isHermitian⟩
  have hT (i : ι) : 0 ≤ T i := HermitianMat.zero_le_iff.mpr (posSemidef_conjTranspose_mul_self _)
  have hF : (blockDiagonal F)ᴴ * blockDiagonal F = (blocks T).mat := by
    rw [blockDiagonal_conjTranspose,← blockDiagonal_mul]
    rfl
  have alt := rectangular_ALT hp hp' (blockDiagonal F) B hB
  rw [hF,← mat_power p (blocks_nonneg T hT),blocks_power] at alt
  have he : (B^p).mat = (1 : Matrix e e ℂ) ⊗ₖ (H^p).mat := by
    dsimp only [B]
    rw [HermitianMat.rpow_kron p zero_le_one hH,HermitianMat.one_rpow]
    rfl
  rw [he,Matrix.trace_mul_comm] at alt
  change (((1 : Matrix e e ℂ) ⊗ₖ (H^p).mat) * blockDiagonal (fun i => ((T i)^p).mat)).trace.re ≤ _ at alt
  rw [block_weighted_trace,Complex.re_sum] at alt
  apply le_trans _ alt
  apply Finset.sum_le_sum
  intro i _
  have h := Complex.nonneg_iff.mp ((HermitianMat.zero_le_iff.mp (HermitianMat.rpow_nonneg hH (p := p))).diag_nonneg (i := i))
  rw [gram_trace_switch hp.ne' (F i),Complex.mul_re,←h.2,zero_mul,sub_zero,mat_power p (hT i)]
  exact le_rfl

end Renyi.SchurMoment
