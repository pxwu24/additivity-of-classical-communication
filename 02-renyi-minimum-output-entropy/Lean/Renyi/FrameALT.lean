import Renyi.GeneralInput
import QuantumInfo.ForMathlib.HermitianMat.Rpow

/-! A rectangular reverse Araki–Lieb–Thirring inequality. -/
noncomputable section
namespace Renyi.EntanglementBreaking
open Matrix RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {d e : Type*} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]

lemma mat_power (p : ℝ) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    (A ^ p).mat = A.mat ^ p := by
  rw [HermitianMat.rpow_eq_cfc,HermitianMat.mat_cfc,CFC.rpow_eq_cfc_real (HermitianMat.zero_le_iff.mp hA).nonneg]

lemma gram_trace_switch {p : ℝ} (hp : p ≠ 0) (V : Matrix e d ℂ) :
    trPower p (V * Vᴴ) = trPower p (Vᴴ * V) := by
  rw [trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose _),
    trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self _)]
  exact PureOutput.complementary_moment V hp

theorem rectangular_ALT {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (V : Matrix e d ℂ) (B : HermitianMat d ℂ) (hB : 0 ≤ B) :
    (((Vᴴ * V) ^ p * (B ^ p).mat).trace).re ≤ trPower p (V*B.mat*Vᴴ) := by
  let A : HermitianMat d ℂ := ⟨Vᴴ*V,(posSemidef_conjTranspose_mul_self V).isHermitian⟩
  have hA : 0 ≤ A := HermitianMat.zero_le_iff.mpr (posSemidef_conjTranspose_mul_self V)
  let T := B^(1/2 : ℝ)
  have hT : 0 ≤ T := HermitianMat.rpow_nonneg hB
  have sq (s : ℝ) (hs : s ≠ 0) : (T^s).mat * (T^s).mat = (B^s).mat := by
    dsimp only [T]
    rw [← HermitianMat.rpow_mul hB,← HermitianMat.mat_rpow_add hB (by simpa [← add_mul] using hs)]
    congr 2
    ring
  have hsq : T.mat * T.mat = B.mat := by simpa using sq 1 one_ne_zero
  have ht := HermitianMat.lieb_thirring_le_one hA hT hp hp'
  have lhs : ((A^p).conj (T^p).mat).trace = (((Vᴴ*V)^p * (B^p).mat).trace).re := by
    rw [HermitianMat.trace_eq_re_trace,HermitianMat.conj_apply_mat,HermitianMat.conjTranspose_mat,
      Matrix.trace_mul_cycle, sq p hp.ne',mat_power p hA,Matrix.trace_mul_comm]
    rfl
  have rhs : ((A.conj T.mat)^p).trace = trPower p (V*B.mat*Vᴴ) := by
    let W := V*T.mat
    have hW : Wᴴ*W = (A.conj T.mat).mat := by
      change (V*T.mat)ᴴ*(V*T.mat) = T.mat*(Vᴴ*V)*T.matᴴ
      simp [Matrix.mul_assoc]
    have hW' : W*Wᴴ = V*B.mat*Vᴴ := by
      simp only [W,conjTranspose_mul,HermitianMat.conjTranspose_mat,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T.mat T.mat,hsq]
    rw [HermitianMat.trace_eq_re_trace,mat_power p (HermitianMat.conj_nonneg _ hA)]
    change trPower p (A.conj T.mat).mat = _
    rw [← hW, ← gram_trace_switch hp.ne' W, hW']
  rwa [lhs,rhs] at ht

end Renyi.EntanglementBreaking
