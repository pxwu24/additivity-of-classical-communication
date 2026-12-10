import Renyi.PureOutput
import Renyi.KrausMinRank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! At order zero, fixing the first channel's output and environment
indices yields a nonzero partner branch for a suitable choice of those indices. Its coefficient matrix is a submatrix
of the joint coefficient matrix. -/

namespace Renyi.PureOutputZero
open Matrix Module LinearMap RenyiChannels Renyi.PureOutput Renyi.RankEntropy Renyi.KrausMinRank
open scoped TensorProduct ComplexOrder Kronecker
noncomputable section

/-- A submatrix of the joint Kraus coefficient matrix is the partner coefficient
at the associated branch input, for arbitrary joint pure input amplitudes. -/
theorem coefficient_submatrix {I O J P : RenyiChannels.Basis} (C : Channel I O) (D : Channel J P)
    (ψ : I.ι × J.ι → ℂ) (e : C.env.ι) (a : O.ι) :
    (krausCoeff (C.tensor D).K ψ).submatrix (fun b => (a,b)) (fun k => (e,k)) =
      krausCoeff D.K (branchInput C ψ e a) := by
  ext b k
  change ((C.K e ⊗ₖ D.K k) *ᵥ ψ) (a,b) = (D.K k *ᵥ branchInput C ψ e a) b
  simp only [branchInput,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Trace preservation of the first channel guarantees a nonzero partner
branch for every nonzero joint input. -/
theorem exists_nonzero_branch {I O J : RenyiChannels.Basis} (C : Channel I O)
    (ψ : I.ι × J.ι → ℂ) (hψ : ψ ≠ 0) :
    ∃ (e : C.env.ι) (a : O.ι), branchInput C ψ e a ≠ 0 := by
  classical
  by_contra! h
  apply hψ
  funext ⟨i,j⟩
  let v := fun i : I.ι => ψ (i,j)
  have he : coeffLM C.K v = 0 := by
    ext a e
    exact congrFun (h e a) j
  have hv : v = 0 := (coeff_injective C.K C.complete) (he.trans (map_zero (coeffLM C.K)).symm)
  exact congrFun hv i

theorem rank_tensor_ge_partner {I O J P : RenyiChannels.Basis} (C : Channel I O) (D : Channel J P) :
    densityRank D.K ≤ densityRank (C.tensor D).K := by
  rw [densityRank,density_min_rank_eq_pure,densityRank,density_min_rank_eq_pure]
  apply le_csInf
  · obtain ⟨x,hx⟩ := exists_ne (0 : I.ι × J.ι → ℂ)
    exact ⟨_,x,hx,rfl⟩
  · rintro n ⟨ψ,hψ,rfl⟩
    obtain ⟨e,a,hb⟩ := exists_nonzero_branch C ψ hψ
    have h := (krausCoeff (C.tensor D).K ψ).rank_submatrix_le (fun b => (a,b)) (fun k => (e,k))
    rw [coefficient_submatrix C D ψ e a] at h
    refine le_trans ?_ h
    exact csInf_le (OrderBot.bddBelow _) ⟨_,hb,rfl⟩

/-- The minimum output order-zero entropy of a tensor product is at least
the partner's, with no input, output or environment dimension restrictions. -/
theorem minimumOutputZero_tensor_ge_partner {I O J P : RenyiChannels.Basis}
    (C : Channel I O) (D : Channel J P) :
    minimumOutputZero D.K ≤ minimumOutputZero (C.tensor D).K := by
  rw [minimumOutputZero_eq_log_rank _ (densityRank_pos D.K D.complete),
    minimumOutputZero_eq_log_rank _ (densityRank_pos _ (C.tensor D).complete)]
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact_mod_cast densityRank_pos D.K D.complete
  · exact_mod_cast rank_tensor_ge_partner C D

/-- The rank of a tensor-product matrix is at most the product of the two
factor ranks; the range lies in the image of the tensor of the factor ranges. -/
theorem rank_kronecker_le {m n r s : Type*} [Fintype m] [Fintype n] [Fintype r] [Fintype s]
    (A : Matrix m n ℂ) (B : Matrix r s ℂ) : (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  classical
  let f := Matrix.toLin' A
  let g := Matrix.toLin' B
  let bI := (Pi.basisFun ℂ n).tensorProduct (Pi.basisFun ℂ s)
  let bO := (Pi.basisFun ℂ m).tensorProduct (Pi.basisFun ℂ r)
  have hT : Matrix.toLin bI bO (A ⊗ₖ B) = TensorProduct.map f g :=
    Matrix.toLin_kronecker (Pi.basisFun ℂ n) (Pi.basisFun ℂ s)
      (Pi.basisFun ℂ m) (Pi.basisFun ℂ r) A B
  have hA : A.rank = finrank ℂ (range f) :=
    Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ m) (Pi.basisFun ℂ n)
  have hB : B.rank = finrank ℂ (range g) :=
    Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ r) (Pi.basisFun ℂ s)
  rw [Matrix.rank_eq_finrank_range_toLin (A ⊗ₖ B) bO bI,hT,hA,hB,TensorProduct.range_map,
    ← TensorProduct.range_mapIncl,← Module.finrank_tensorProduct]
  exact LinearMap.finrank_range_le _

private theorem exists_density_rank_attainer {I O : RenyiChannels.Basis} (C : Channel I O) :
    ∃ ρ : SpectralState I, (C.apply ρ.matrix).rank = densityRank C.K := by
  let S := {n : ℕ | ∃ x : I.ι → ℂ, x ≠ 0 ∧ (krausCoeff C.K x).rank = n}
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := exists_ne (0 : I.ι → ℂ)
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,hr⟩ := csInf_mem hS
  obtain ⟨A,hA,ht,hk⟩ := pure_rank_attained_on_density C.K x hx
  obtain ⟨ρ,hρ⟩ := SpectralState.exists_of_density (I:=I) A hA ht
  refine ⟨ρ,?_⟩
  rw [hρ,densityRank,density_min_rank_eq_pure]
  exact hk.trans hr

private theorem densityRank_le_state {I O : RenyiChannels.Basis} (C : Channel I O) (ρ : SpectralState I) :
    densityRank C.K ≤ (C.apply ρ.matrix).rank :=
  csInf_le (OrderBot.bddBelow _) ⟨ρ.matrix,ρ.matrix_positive,ρ.matrix_trace,rfl⟩

/-- Unrestricted product inputs give the usual upper bound for minimum rank. -/
theorem rank_tensor_le_product {I O J P : RenyiChannels.Basis} (C : Channel I O) (D : Channel J P) :
    densityRank (C.tensor D).K ≤ densityRank C.K * densityRank D.K := by
  obtain ⟨ρ,hρ⟩ := exists_density_rank_attainer C
  obtain ⟨σ,hσ⟩ := exists_density_rank_attainer D
  have hm := densityRank_le_state (C.tensor D) (ρ.tensor σ)
  rw [SpectralState.tensor_matrix,Channel.tensor_apply] at hm
  exact hm.trans ((rank_kronecker_le _ _).trans_eq (by rw [hρ,hσ]))

/-- A qudit channel with a rank-one output has strong order-zero additivity,
with an arbitrary finite partner and optimization over every density matrix. -/
theorem pure_output_strong_additivity_zero {I O J P : RenyiChannels.Basis} (C : Channel I O) (D : Channel J P)
    (pureOutput : ∃ ρ : SpectralState I, (C.apply ρ.matrix).rank = 1) :
    minimumOutputZero (C.tensor D).K = minimumOutputZero C.K + minimumOutputZero D.K := by
  obtain ⟨ρ,hr⟩ := pureOutput
  have hC : densityRank C.K = 1 :=
    le_antisymm ((densityRank_le_state C ρ).trans_eq hr) (densityRank_pos C.K C.complete)
  have hT : densityRank (C.tensor D).K = densityRank D.K := by
    apply le_antisymm _ (rank_tensor_ge_partner C D)
    simpa only [hC,one_mul] using rank_tensor_le_product C D
  rw [minimumOutputZero_eq_log_rank _ (densityRank_pos _ (C.tensor D).complete),
    minimumOutputZero_eq_log_rank _ (densityRank_pos C.K C.complete),
    minimumOutputZero_eq_log_rank _ (densityRank_pos D.K D.complete),hT,hC]
  simp

/-- The same assertion with the spectral pure-output hypothesis used throughout
the finite-order channel formalization. -/
theorem spectral_pure_output_additivity_zero {I O J P : RenyiChannels.Basis}
    (C : Channel I O) (D : Channel J P)
    (pureOutput : ∃ (ρ : SpectralState I) (σ : SpectralState O),
      C.apply ρ.matrix = σ.matrix ∧ σ.IsPure) :
    minimumOutputZero (C.tensor D).K = minimumOutputZero C.K + minimumOutputZero D.K := by
  obtain ⟨ρ,σ,hout,i,hi⟩ := pureOutput
  apply pure_output_strong_additivity_zero C D
  refine ⟨ρ,le_antisymm ?_ ((densityRank_pos C.K C.complete).trans_le (densityRank_le_state C ρ))⟩
  let v := σ.U.col i
  have hm : σ.matrix = vecMulVec v (star v) := by
    ext a b
    rw [SpectralState.matrix,Matrix.mul_apply]
    simp [Matrix.mul_diagonal,hi,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,v,Matrix.col,
      apply_ite Complex.ofReal]
  rw [hout,hm]
  exact Matrix.rank_vecMulVec_le _ _

end
end Renyi.PureOutputZero
