import Renyi.RankEntropy
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.FinCases

/-! Coordinate identification of the tensor-pencil rank theorem with the
ordinary Kronecker product of trace-preserving Kraus families. -/
namespace Renyi.KrausMinRank
open Module LinearMap Matrix Renyi.MinRank Renyi.RankEntropy
open scoped TensorProduct Kronecker ComplexOrder BigOperators
noncomputable section

variable {i o e f : Type*} [Fintype i] [Fintype o] [Fintype e] [Fintype f]

/-- Coefficient matrices, linear in the pure input. -/
def coeffLM (K : e → Matrix o i ℂ) : (i → ℂ) →ₗ[ℂ] Matrix o e ℂ where
  toFun := krausCoeff K
  map_add' x y := by ext a b; simp [krausCoeff,Matrix.mulVec_add]
  map_smul' c x := by ext a b; simp [krausCoeff,Matrix.mulVec_smul]

def coeffEnd [DecidableEq e] (K : e → Matrix o i ℂ) :
    (i → ℂ) →ₗ[ℂ] ((e → ℂ) →ₗ[ℂ] (o → ℂ)) :=
  (Matrix.toLin' : Matrix o e ℂ ≃ₗ[ℂ] _).toLinearMap.comp (coeffLM K)

theorem coeff_injective [DecidableEq i] (K : e → Matrix o i ℂ)
    (hK : ∑ t, (K t)ᴴ * K t = 1) : Function.Injective (coeffLM K) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hzero (t : e) : (K t) *ᵥ x = 0 := by
    ext a
    exact congrArg (fun X : Matrix o e ℂ => X a t) hx
  calc x = (1 : Matrix i i ℂ) *ᵥ x := by simp
       _ = (∑ t, (K t)ᴴ * K t) *ᵥ x := by rw [hK]
       _ = 0 := by simp [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, hzero]

theorem coeffEnd_injective [DecidableEq i] [DecidableEq e] (K : e → Matrix o i ℂ)
    (hK : ∑ t, (K t)ᴴ * K t = 1) : Function.Injective (coeffEnd K) :=
  Matrix.toLin'.injective.comp (coeff_injective K hK)

abbrev split2 := LinearEquiv.finTwoArrow ℂ ℂ

def twoRows [DecidableEq e] (P : Matrix (Fin 2) e ℂ) :
    (e → ℂ) →ₗ[ℂ] ℂ × ℂ := split2.toLinearMap.comp (Matrix.toLin' P)

def qubitEmb [DecidableEq e] (K : e → Matrix (Fin 2) (Fin 2) ℂ) :
    (ℂ × ℂ) →ₗ[ℂ] ((e → ℂ) →ₗ[ℂ] ℂ × ℂ) :=
  ((LinearMap.llcomp ℂ _ _ _) split2.toLinearMap).comp
    ((coeffEnd K).comp split2.symm.toLinearMap)

theorem qubitEmb_injective [DecidableEq e] (K : e → Matrix (Fin 2) (Fin 2) ℂ)
    (hK : ∑ t, (K t)ᴴ * K t = 1) : Function.Injective (qubitEmb K) := by
  intro a b h
  apply split2.symm.injective
  apply coeffEnd_injective K hK
  apply LinearMap.ext
  intro v
  exact split2.injective (DFunLike.congr_fun h v)

/-- Repackage the output of a two-row tensor into its two partner rows. -/
def outEquiv (F : Type*) [AddCommGroup F] [Module ℂ F] :
    (Fin 2 → ℂ) ⊗[ℂ] F ≃ₗ[ℂ] F × F :=
  ((TensorProduct.comm ℂ _ _).trans (TensorProduct.piScalarRight ℂ ℂ F (Fin 2))).trans
    (LinearEquiv.finTwoArrow ℂ F)

theorem outEquiv_tmul {F : Type*} [AddCommGroup F] [Module ℂ F] (a : Fin 2 → ℂ) (x : F) :
    outEquiv F (a ⊗ₜ[ℂ] x) = (a 0 • x,a 1 • x) := by
  simp [outEquiv]

/-- Rank of the actual sum of two Kronecker matrices in two-row coordinates. -/
theorem rank_kronecker_pencil [DecidableEq e] [DecidableEq f]
    (P Q : Matrix (Fin 2) e ℂ) (X Y : Matrix o f ℂ) :
    (P ⊗ₖ X + Q ⊗ₖ Y).rank = finrank ℂ (LinearMap.range
      (tensorPencil (twoRows P) (twoRows Q) (Matrix.toLin' X) (Matrix.toLin' Y))) := by
  classical
  let u := TensorProduct.map (Matrix.toLin' P) (Matrix.toLin' X) +
    TensorProduct.map (Matrix.toLin' Q) (Matrix.toLin' Y)
  let E := outEquiv (o → ℂ)
  have he : E.toLinearMap.comp u =
      tensorPencil (twoRows P) (twoRows Q) (Matrix.toLin' X) (Matrix.toLin' Y) := by
    apply TensorProduct.ext'
    intro a x
    rw [LinearMap.comp_apply]
    simp only [u,LinearMap.add_apply,TensorProduct.map_tmul,map_add,LinearEquiv.coe_coe,
      E,outEquiv_tmul,tensorPencil_tmul]
    rfl
  have hm : (P ⊗ₖ X + Q ⊗ₖ Y).rank = finrank ℂ (LinearMap.range u) := by
    let bI := (Pi.basisFun ℂ e).tensorProduct (Pi.basisFun ℂ f)
    let bO := (Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ o)
    rw [Matrix.rank_eq_finrank_range_toLin _ bO bI, map_add]
    have hmap (p : Matrix (Fin 2) e ℂ) (x : Matrix o f ℂ) :
        Matrix.toLin bI bO (p ⊗ₖ x) = TensorProduct.map (Matrix.toLin' p) (Matrix.toLin' x) := by
      exact Matrix.toLin_kronecker (Pi.basisFun ℂ e) (Pi.basisFun ℂ f)
        (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ o) p x
    rw [hmap,hmap]
  rw [hm,← he,LinearMap.range_comp,LinearEquiv.finrank_map_eq]

/-- The Kraus matrices of the physical tensor product. -/
def productKraus (K : e → Matrix (Fin 2) (Fin 2) ℂ) (M : f → Matrix o i ℂ) :
    e × f → Matrix (Fin 2 × o) (Fin 2 × i) ℂ := fun k => K k.1 ⊗ₖ M k.2

/-- Coordinates of every input to the product, including entangled ones. -/
def inputRows (x : Fin 2 × i → ℂ) : (i → ℂ) × (i → ℂ) :=
  (fun a => x (0,a),fun a => x (1,a))

def joinRows (x : (i → ℂ) × (i → ℂ)) : Fin 2 × i → ℂ := fun z => ![x.1 z.2,x.2 z.2] z.1

omit [Fintype i] in
theorem inputRows_joinRows (x : (i → ℂ) × (i → ℂ)) : inputRows (joinRows x) = x := rfl

omit [Fintype i] in
theorem joinRows_inputRows (x : Fin 2 × i → ℂ) : joinRows (inputRows x) = x := by
  funext ⟨r,a⟩
  fin_cases r <;> rfl

omit [Fintype o] [Fintype e] [Fintype f] in
/-- Pure-output coefficient matrices of the product Kraus family are the
sum of the two Kronecker terms determined by the slices of the input. -/
theorem productCoeff_eq (K : e → Matrix (Fin 2) (Fin 2) ℂ) (M : f → Matrix o i ℂ)
    (x : Fin 2 × i → ℂ) :
    krausCoeff (productKraus K M) x =
      krausCoeff K (split2.symm (1,0)) ⊗ₖ krausCoeff M (inputRows x).1 +
      krausCoeff K (split2.symm (0,1)) ⊗ₖ krausCoeff M (inputRows x).2 := by
  classical
  ext ⟨r,a⟩ ⟨u,v⟩
  simp only [krausCoeff,productKraus,Matrix.kronecker_apply,Matrix.add_apply,
    Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
  change (∑ j, (K u r 0 * M v a j) * x (0,j)) + (∑ j, (K u r 1 * M v a j) * x (1,j)) =
    (K u r 0 * 1 + K u r 1 * 0) * (∑ j, M v a j * x (0,j)) +
    (K u r 0 * 0 + K u r 1 * 1) * (∑ j, M v a j * x (1,j))
  simp [Finset.mul_sum,mul_assoc]

/-- Rank compatibility between reshaped Kraus matrices and the tensor pencil. -/
theorem productCoeff_rank [DecidableEq e] [DecidableEq f]
    (K : e → Matrix (Fin 2) (Fin 2) ℂ) (M : f → Matrix o i ℂ) (x : Fin 2 × i → ℂ) :
    (krausCoeff (productKraus K M) x).rank =
      finrank ℂ (LinearMap.range (jointCoeff (qubitEmb K) (coeffEnd M) (inputRows x))) := by
  rw [productCoeff_eq,rank_kronecker_pencil]
  rfl

/-- Minimum rank of an output over the full set of density matrices. -/
def densityRank (K : e → Matrix o i ℂ) : ℕ :=
  sInf {k : ℕ | ∃ ρ : Matrix i i ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
    (krausAction K ρ).rank = k}

private theorem inf_reindex {A B : Type*} [Zero A] [Zero B]
    (p : A → ℕ) (q : B → ℕ) (g : A → B) (h : B → A)
    (gh : ∀ x, g (h x) = x) (hg : ∀ x, h (g x) = x)
    (g0 : g 0 = 0) (h0 : h 0 = 0) (link : ∀ x, p x = q (g x)) :
    sInf {k : ℕ | ∃ x : A, x ≠ 0 ∧ p x = k} =
    sInf {k : ℕ | ∃ x : B, x ≠ 0 ∧ q x = k} := by
  congr 1
  ext k
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨g x,?_,(link x).symm⟩
    intro he
    exact hx (by rw [← hg x,he,h0])
  · rintro ⟨y,hy,rfl⟩
    refine ⟨h y,?_,by rw [link,gh]⟩
    intro he
    exact hy (by rw [← gh y,he,g0])

private theorem rank_coeff [DecidableEq e] (K : e → Matrix o i ℂ) (x : i → ℂ) :
    (krausCoeff K x).rank = finrank ℂ (LinearMap.range (coeffEnd K x)) := by
  exact Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ o) (Pi.basisFun ℂ e)

theorem densityRank_coeff [DecidableEq e] [Nonempty i] (K : e → Matrix o i ℂ) :
    densityRank K = inputMinRank (coeffEnd K) := by
  rw [densityRank,density_min_rank_eq_pure,inputMinRank]
  simp_rw [rank_coeff K]

theorem densityRank_qubit [DecidableEq e] (K : e → Matrix (Fin 2) (Fin 2) ℂ) :
    densityRank K = inputMinRank (qubitEmb K) := by
  rw [densityRank,density_min_rank_eq_pure,inputMinRank]
  apply inf_reindex _ _ split2 split2.symm split2.apply_symm_apply split2.symm_apply_apply
    (map_zero _) (map_zero _)
  intro x
  change _ = finrank ℂ (LinearMap.range (split2.toLinearMap.comp (coeffEnd K (split2.symm (split2 x)))))
  rw [split2.symm_apply_apply,LinearMap.range_comp,LinearEquiv.finrank_map_eq,rank_coeff]

theorem densityRank_product [DecidableEq e] [DecidableEq f] [Nonempty i]
    (K : e → Matrix (Fin 2) (Fin 2) ℂ) (M : f → Matrix o i ℂ) :
    densityRank (productKraus K M) = inputMinRank (jointCoeff (qubitEmb K) (coeffEnd M)) := by
  rw [densityRank,density_min_rank_eq_pure,inputMinRank]
  apply inf_reindex _ _ inputRows joinRows inputRows_joinRows joinRows_inputRows rfl _ (productCoeff_rank K M)
  exact (joinRows_inputRows 0)

/-- Minimum output rank is multiplicative for a qubit-to-qubit CPTP channel
and every finite Kraus-form channel with nonempty input dimension. -/
theorem minimum_output_rank_multiplicative [DecidableEq i] [Nonempty i]
    (K : e → Matrix (Fin 2) (Fin 2) ℂ) (M : f → Matrix o i ℂ)
    (hK : ∑ t, (K t)ᴴ * K t = 1) (hM : ∑ t, (M t)ᴴ * M t = 1) :
    densityRank (productKraus K M) = densityRank K * densityRank M := by
  classical
  rw [densityRank_product,densityRank_qubit,densityRank_coeff M]
  exact input_min_rank_multiplicative _ _ (qubitEmb_injective K hK) (coeffEnd_injective M hM)

theorem densityRank_pos [DecidableEq i] [Nonempty i] (K : e → Matrix o i ℂ)
    (hK : ∑ t, (K t)ᴴ * K t = 1) : 0 < densityRank K := by
  classical
  rw [densityRank,density_min_rank_eq_pure]
  let S := {k : ℕ | ∃ x : i → ℂ, x ≠ 0 ∧ (krausCoeff K x).rank = k}
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := exists_ne (0 : i → ℂ)
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := csInf_mem hS
  change 0 < sInf S
  rw [← he]
  apply Nat.pos_of_ne_zero
  intro hz
  rw [rank_coeff] at hz
  have hz' : coeffEnd K x = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  exact hx ((coeffEnd_injective K hK) (hz'.trans (map_zero (coeffEnd K)).symm))

/-- Strong additivity of minimum output order-zero entropy in base two. -/
theorem minimum_output_order_zero_additive [DecidableEq i] [Nonempty i]
    (K : e → Matrix (Fin 2) (Fin 2) ℂ) (M : f → Matrix o i ℂ)
    (hK : ∑ t, (K t)ᴴ * K t = 1) (hM : ∑ t, (M t)ᴴ * M t = 1) :
    Real.logb 2 (densityRank (productKraus K M) : ℝ) =
      Real.logb 2 (densityRank K : ℝ) + Real.logb 2 (densityRank M : ℝ) := by
  rw [minimum_output_rank_multiplicative K M hK hM,Nat.cast_mul]
  apply Real.logb_mul
  · exact_mod_cast (densityRank_pos K hK).ne'
  · exact_mod_cast (densityRank_pos M hM).ne'

/-- Literal infimum of order-zero output entropy over all densities. -/
def minimumOutputZero (K : e → Matrix o i ℂ) : ℝ :=
  sInf {s : ℝ | ∃ ρ : Matrix i i ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
    Real.logb 2 ((krausAction K ρ).rank : ℝ) = s}

theorem minimumOutputZero_eq_log_rank [Nonempty i] (K : e → Matrix o i ℂ)
    (hp : 0 < densityRank K) :
    minimumOutputZero K = Real.logb 2 (densityRank K : ℝ) := by
  classical
  let R := {k : ℕ | ∃ ρ : Matrix i i ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
    (krausAction K ρ).rank = k}
  have hR : R.Nonempty := by
    obtain ⟨x,hx⟩ := exists_ne (0 : i → ℂ)
    obtain ⟨ρ,hρ,htr,hr⟩ := pure_rank_attained_on_density K x hx
    exact ⟨_,ρ,hρ,htr,hr⟩
  have hr : densityRank K ∈ R := csInf_mem hR
  obtain ⟨ρ,hρ,htr,he⟩ := hr
  unfold minimumOutputZero
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨ρ,hρ,htr,by rw [he]⟩
  · rintro _ ⟨σ,hσ,ht,rfl⟩
    have hk : (krausAction K σ).rank ∈ R := ⟨σ,hσ,ht,rfl⟩
    have hn : densityRank K ≤ (krausAction K σ).rank := csInf_le (OrderBot.bddBelow _) hk
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast hp
    · exact_mod_cast hn

/-- Equality of the three actual entropy infima, over all PSD trace-one inputs
of each factor and the full physical tensor-product input. -/
theorem strong_additivity_order_zero [DecidableEq i] [Nonempty i]
    (K : e → Matrix (Fin 2) (Fin 2) ℂ) (M : f → Matrix o i ℂ)
    (hK : ∑ t, (K t)ᴴ * K t = 1) (hM : ∑ t, (M t)ᴴ * M t = 1) :
    minimumOutputZero (productKraus K M) = minimumOutputZero K + minimumOutputZero M := by
  have hP : 0 < densityRank (productKraus K M) := by
    rw [minimum_output_rank_multiplicative K M hK hM]
    exact Nat.mul_pos (densityRank_pos K hK) (densityRank_pos M hM)
  rw [minimumOutputZero_eq_log_rank _ hP,minimumOutputZero_eq_log_rank _ (densityRank_pos K hK),
    minimumOutputZero_eq_log_rank _ (densityRank_pos M hM)]
  exact minimum_output_order_zero_additive K M hK hM

end
end Renyi.KrausMinRank
