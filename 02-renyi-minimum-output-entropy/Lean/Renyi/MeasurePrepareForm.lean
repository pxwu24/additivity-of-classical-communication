import Renyi.MeasurePrepare
import QuantumInfo.ForMathlib.HermitianMat.Sqrt

/-! A channel given by positive measurement effects and arbitrary positive
prepared matrices admits an actual rank-one Kraus representation. -/
noncomputable section
namespace Renyi.MeasurePrepare
open Matrix HermitianMat RenyiChannels
open scoped Matrix ComplexOrder MatrixOrder BigOperators

private theorem psd_outer_sum {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ)
    (hA : A.PosSemidef) : ∃ v : d → d → ℂ, A = ∑ i, vecMulVec (v i) (star (v i)) := by
  let H : HermitianMat d ℂ := ⟨A,hA.isHermitian⟩
  let S := H.sqrt.mat
  have hs : S*Sᴴ=A := by
    rw [show Sᴴ=S from H.sqrt.H]
    exact HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hA)
  refine ⟨fun i a => S a i,?_⟩
  rw [←hs]
  ext a b
  simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]

private theorem rank_one_action {i o : Type*} [Fintype i] (u : o → ℂ) (v : i → ℂ) (X : Matrix i i ℂ) :
    vecMulVec u (star v) * X * (vecMulVec u (star v))ᴴ =
      (vecMulVec v (star v) * X).trace • vecMulVec u (star u) := by
  rw [Matrix.vecMulVec_mul u _ X,Matrix.conjTranspose_vecMulVec,star_star,
    Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,Matrix.vecMulVec_mul,
    Matrix.trace_vecMulVec, dotProduct_comm v]

theorem admitsRankOneKraus_of_measure_prepare {I O : Basis} (C : Channel I O)
    (outcomes : Basis) (E : outcomes.ι → Matrix I.ι I.ι ℂ) (R : outcomes.ι → Matrix O.ι O.ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (hR : ∀ a, (R a).PosSemidef)
    (h : ∀ X, C.apply X = ∑ a, ((E a)*X).trace • R a) : AdmitsRankOneKraus C := by
  choose v hv using fun a => psd_outer_sum (E a) (hE a)
  choose u hu using fun a => psd_outer_sum (R a) (hR a)
  let env := outcomes.prod (I.prod O)
  let K (j : env.ι) := vecMulVec (u j.1 j.2.2) (star (v j.1 j.2.1))
  have act (X : Matrix I.ι I.ι ℂ) : C.apply X = ∑ j, K j * X * (K j)ᴴ := by
    rw [h]
    change _ = ∑ j : outcomes.ι × (I.ι × O.ι), K j * X * (K j)ᴴ
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [hv,hu,Matrix.sum_mul,Matrix.trace_sum,Finset.sum_smul,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => (rank_one_action (u a k) (v a j) X).symm
  have hcom : ∑ j, (K j)ᴴ*K j = 1 := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro X
    rw [Matrix.mul_one, ← C.preserves_trace X,act,Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [Matrix.mul_assoc]
  let C' : Channel I O := ⟨env,K,hcom⟩
  exact ⟨C',⟨fun j => u j.1 j.2.2,fun j => v j.1 j.2.1,fun _ => rfl⟩,act⟩

end Renyi.MeasurePrepare
