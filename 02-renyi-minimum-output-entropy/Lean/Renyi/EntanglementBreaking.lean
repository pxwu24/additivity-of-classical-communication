import Renyi.FrameALT
import Renyi.FrameBlocks

/-! A reverse moment bound for a finite frame of pure preparations with
arbitrary conditional partner states. The frame can be rectangular and all
states can be singular. -/
noncomputable section
namespace Renyi.EntanglementBreaking
open Matrix RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι o b : Type*} [Fintype ι] [DecidableEq ι] [Fintype o] [DecidableEq o]
    [Fintype b] [DecidableEq b]

theorem frame_lower {p k : ℝ} (hp : 0<p) (hp' : p≤1) (V : Matrix o ι ℂ)
    (τ : ι → Matrix b b ℂ) (hτ : ∀ i, (τ i).PosSemidef) (hk : ∀ i, k ≤ trPower p (τ i)) :
    k * trPower p (V*Vᴴ) ≤ trPower p (∑ i, (vecMulVec (fun x => V x i) (star (fun x => V x i))) ⊗ₖ τ i) := by
  let T (i : ι) : HermitianMat b ℂ := ⟨τ i,(hτ i).isHermitian⟩
  have hT (i : ι) : 0 ≤ T i := HermitianMat.zero_le_iff.mpr (hτ i)
  let G : HermitianMat ι ℂ := ⟨Vᴴ*V,(posSemidef_conjTranspose_mul_self V).isHermitian⟩
  have hG : 0 ≤ G := HermitianMat.zero_le_iff.mpr (posSemidef_conjTranspose_mul_self V)
  let g := (G^p).mat
  have hg : g.PosSemidef := HermitianMat.zero_le_iff.mp (HermitianMat.rpow_nonneg hG)
  have w : (((1 : Matrix b b ℂ) ⊗ₖ (Vᴴ*V)) ^ p) = (1 : Matrix b b ℂ) ⊗ₖ g := by
    let H := HermitianMat.kronecker (1 : HermitianMat b ℂ) G
    have hH : 0 ≤ H := HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.one.kronecker (posSemidef_conjTranspose_mul_self V))
    change H.mat ^ p = _
    rw [← mat_power p hH]
    dsimp only [H]
    rw [HermitianMat.rpow_kron p zero_le_one hG,HermitianMat.one_rpow]
    rfl
  have alt := rectangular_ALT hp hp' (liftedFrame (b := b) V) (blocks T) (blocks_nonneg T hT)
  rw [lifted_gram,w,blocks_power] at alt
  change (((1 : Matrix b b ℂ) ⊗ₖ g) * blockDiagonal (fun i => ((T i)^p).mat)).trace.re ≤
    trPower p (liftedFrame (b := b) V * blockDiagonal τ * (liftedFrame (b := b) V)ᴴ) at alt
  rw [lifted_sandwich,block_weighted_trace,Complex.re_sum] at alt
  apply le_trans _ alt
  rw [gram_trace_switch hp.ne' V]
  have htr : trPower p (Vᴴ*V) = ∑ i, (g i i).re := by
    change _ = ∑ i, ((G^p).mat i i).re
    rw [mat_power p hG,trPower,Matrix.trace,Complex.re_sum]
    rfl
  rw [htr,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hg0 := Complex.nonneg_iff.mp (hg.diag_nonneg (i := i))
  rw [Complex.mul_re,← hg0.2,zero_mul,sub_zero,mat_power p (hT i)]
  exact (mul_le_mul_of_nonneg_right (hk i) hg0.1).trans_eq (mul_comm _ _)

end Renyi.EntanglementBreaking
