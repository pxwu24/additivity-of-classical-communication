import Renyi.MinRank
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-! Order zero in Stinespring coefficient coordinates. The input of the first
factor is a pair of complex numbers. An arbitrary joint input is a pair of
vectors of the partner input space; no product condition is imposed. The two
coefficient embeddings may in particular come from Stinespring isometries. -/
namespace Renyi.RankEntropy
open Module LinearMap Matrix Renyi.MinRank
open scoped TensorProduct ComplexOrder BigOperators

variable {E D F H : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup H] [Module ℂ H]

/-- Minimum of ranks over all nonzero vectors in the specified input space. -/
noncomputable def inputMinRank {I J O : Type*}
    [Zero I] [AddCommGroup J] [Module ℂ J] [AddCommGroup O] [Module ℂ O]
    (C : I → (J →ₗ[ℂ] O)) : ℕ :=
  sInf {k | ∃ x : I, x ≠ 0 ∧ finrank ℂ (LinearMap.range (C x)) = k}

/-- After choosing the standard input qubit basis, every joint pure input is
a pair of partner vectors. Its output/environment coefficient is this map. -/
noncomputable def jointCoeff (U : (ℂ × ℂ) →ₗ[ℂ] (E →ₗ[ℂ] ℂ × ℂ))
    (W : H →ₗ[ℂ] (D →ₗ[ℂ] F)) (x : H × H) : E ⊗[ℂ] D →ₗ[ℂ] F × F :=
  tensorPencil (U (1,0)) (U (0,1)) (W x.1) (W x.2)

private theorem basisExpand (U : (ℂ × ℂ) →ₗ[ℂ] (E →ₗ[ℂ] ℂ × ℂ)) (a b : ℂ) :
    a • U (1,0) + b • U (0,1) = U (a,b) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

private theorem basisIndep (U : (ℂ × ℂ) →ₗ[ℂ] (E →ₗ[ℂ] ℂ × ℂ)) (hU : Function.Injective U)
    (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) : a • U (1,0) + b • U (0,1) ≠ 0 := by
  rw [basisExpand]
  intro hz
  have hp : (a,b) = (0 : ℂ × ℂ) := hU (by simpa using hz)
  exact h.elim (fun ha => ha (congrArg Prod.fst hp)) (fun hb => hb (congrArg Prod.snd hp))

/-- A vanishing two-term tensor with independent first coefficients has
both partner coefficients zero. -/
theorem tensorPencil_eq_zero_iff (A B : E →ₗ[ℂ] ℂ × ℂ) (X Y : D →ₗ[ℂ] F)
    (hi : ∀ a b : ℂ, a ≠ 0 ∨ b ≠ 0 → a • A + b • B ≠ 0) :
    tensorPencil A B X Y = 0 ↔ X = 0 ∧ Y = 0 := by
  constructor
  · intro h
    have hz (v : E) (t : D) : column A B X Y v t = 0 :=
      DFunLike.congr_fun h (v ⊗ₜ[ℂ] t)
    have he (l : Module.Dual ℂ F) (t : D) :
        l (X t) = 0 ∧ l (Y t) = 0 := by
      by_contra! hn
      apply hi (l (X t)) (l (Y t)) (by by_cases hx : l (X t) = 0; exact Or.inr (hn hx); exact Or.inl hx)
      apply LinearMap.ext
      intro v
      have h₁ := congrArg (fun z : F × F => l z.1) (hz v t)
      have h₂ := congrArg (fun z : F × F => l z.2) (hz v t)
      exact Prod.ext (by simpa [column,mul_comm] using h₁)
        (by simpa [column,mul_comm] using h₂)
    constructor
    · exact LinearMap.ext (fun t => (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
        (fun l => (he l t).1))
    · exact LinearMap.ext (fun t => (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
        (fun l => (he l t).2))
  · rintro ⟨rfl,rfl⟩
    apply TensorProduct.ext'
    intros; simp [column]

/-- Exact minimum rank of all entangled inputs under two Stinespring
coefficient embeddings. Injectivity is the only property of the isometries
used by this rank identity. -/
theorem input_min_rank_multiplicative [FiniteDimensional ℂ F] [Nontrivial H]
    (U : (ℂ × ℂ) →ₗ[ℂ] (E →ₗ[ℂ] ℂ × ℂ)) (W : H →ₗ[ℂ] (D →ₗ[ℂ] F))
    (hU : Function.Injective U) (hW : Function.Injective W) :
    inputMinRank (jointCoeff U W) = inputMinRank U * inputMinRank W := by
  classical
  let A := U (1,0)
  let B := U (0,1)
  have hi := basisIndep U hU
  have hk : ∀ x : H, W x = 0 ↔ x = 0 := fun x => ⟨fun hx => hW (by simpa using hx),
    fun hx => by simp [hx]⟩
  have hv : LinearMap.range W ≠ ⊥ := by
    intro hh
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx ((hk x).mp (DFunLike.congr_fun (LinearMap.range_eq_bot.mp hh) x))
  have e₁ : inputMinRank U = sInf (pencilRanks A B) := by
    unfold inputMinRank
    congr 1
    ext k
    constructor
    · rintro ⟨⟨a,b⟩,hz,hr⟩
      exact ⟨a,b,by rw [show a • A + b • B = U (a,b) from basisExpand U a b];
                     exact fun h => hz (hU (by simpa using h)),
        by rw [show a • A + b • B = U (a,b) from basisExpand U a b]; exact hr⟩
    · rintro ⟨a,b,hn,hr⟩
      refine ⟨(a,b),?_,by rw [← show a • A + b • B = U (a,b) from basisExpand U a b]; exact hr⟩
      intro hz
      apply hn
      rw [show a • A + b • B = U (a,b) from basisExpand U a b, hz, map_zero]
  have e₂ : inputMinRank W = sInf (partnerRanks (LinearMap.range W)) := by
    unfold inputMinRank
    congr 1
    ext k
    constructor
    · rintro ⟨x,hn,hr⟩
      exact ⟨W x,⟨x,rfl⟩,fun h => hn ((hk x).mp h),hr⟩
    · rintro ⟨_,⟨x,rfl⟩,hn,hr⟩
      exact ⟨x,fun h => hn ((hk x).mpr h),hr⟩
  have e₃ : inputMinRank (jointCoeff U W) = sInf (productRanks A B (LinearMap.range W)) := by
    unfold inputMinRank
    congr 1
    ext k
    constructor
    · rintro ⟨⟨x,y⟩,hn,hr⟩
      refine ⟨W x,⟨x,rfl⟩,W y,⟨y,rfl⟩,?_,hr⟩
      intro h
      have hxy := (tensorPencil_eq_zero_iff A B _ _ hi).mp h
      exact hn (Prod.ext ((hk x).mp hxy.1) ((hk y).mp hxy.2))
    · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,hn,hr⟩
      refine ⟨(x,y),?_,hr⟩
      intro hh
      apply hn
      apply (tensorPencil_eq_zero_iff A B _ _ hi).mpr
      exact ⟨(hk x).mpr (congrArg Prod.fst hh),(hk y).mpr (congrArg Prod.snd hh)⟩
  rw [e₁,e₂,e₃]
  exact minimum_rank_formula A B (LinearMap.range W) hi hv


/-- Joining a finite ensemble's coefficient matrices along their
environmental indices. -/
def pack {o e j : Type*} (C : j → Matrix o e ℂ) : Matrix o (j × e) ℂ :=
  fun a k => C k.1 a k.2

/-- Adding the output density matrices of an ensemble is the same as
taking the output Gram matrix of its joined coefficient matrix. Weights
are incorporated into the (possibly unnormalized) members of the ensemble. -/
theorem ensemble_gram {o e j : Type*} [Fintype e] [Fintype j] (C : j → Matrix o e ℂ) :
    (∑ k, C k * (C k)ᴴ) = pack C * (pack C)ᴴ := by
  ext a b
  simp [Matrix.sum_apply,Matrix.mul_apply,pack,Fintype.sum_prod_type]

theorem rank_le_ensemble_rank {o e j : Type*} [Fintype o] [Fintype e] [Fintype j]
    (C : j → Matrix o e ℂ) (k : j) :
    (C k).rank ≤ (∑ j, C j * (C j)ᴴ).rank := by
  classical
  rw [ensemble_gram,Matrix.rank_self_mul_conjTranspose]
  exact Matrix.rank_submatrix_le (pack C) _root_.id (fun t => (k,t))

/-- An ensemble includes every one-term pure ensemble. Conversely each
nonzero member gives a lower bound on the rank of the ensemble output. -/
theorem minimum_ensemble_rank_eq_pure {I o e : Type*} [Zero I] [Nontrivial I]
    [Fintype o] [Fintype e] (C : I → Matrix o e ℂ) :
    sInf {k : ℕ | ∃ n : ℕ, ∃ x : Fin n → I, (∃ i, x i ≠ 0) ∧
      (∑ i, C (x i) * (C (x i))ᴴ).rank = k} =
    sInf {k : ℕ | ∃ x : I, x ≠ 0 ∧ (C x).rank = k} := by
  classical
  have hp : ({k : ℕ | ∃ x : I, x ≠ 0 ∧ (C x).rank = k} : Set ℕ).Nonempty := by
    obtain ⟨x,hx⟩ := exists_ne (0 : I)
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,hk⟩ := csInf_mem hp
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨1,fun _ => x,⟨0,hx⟩,?_⟩
    simpa using hk
  · rintro _ ⟨n,z,⟨i,hi⟩,rfl⟩
    exact ((isLeast_csInf hp).2 ⟨z i,hi,rfl⟩).trans
      (rank_le_ensemble_rank (fun j => C (z j)) i)

section matrices
variable {I J O : Type*} [Zero I] [Nontrivial I]
  [AddCommGroup J] [Module ℂ J] [AddCommGroup O] [Module ℂ O]
variable {j o : Type*} [Fintype j] [Fintype o] [DecidableEq j]
variable (bJ : Module.Basis j ℂ J) (bO : Module.Basis o ℂ O)

/-- Minimum rank of all finite ensembles of pure input coefficient matrices
in the chosen output/environment coordinates. -/
noncomputable def ensembleMinRank (C : I → (J →ₗ[ℂ] O)) : ℕ :=
  sInf {k : ℕ | ∃ n : ℕ, ∃ x : Fin n → I, (∃ i, x i ≠ 0) ∧
    (∑ i, (LinearMap.toMatrix bJ bO (C (x i))) *
      (LinearMap.toMatrix bJ bO (C (x i)))ᴴ).rank = k}

theorem ensembleMinRank_eq_inputMinRank (C : I → (J →ₗ[ℂ] O)) :
    ensembleMinRank bJ bO C = inputMinRank C := by
  classical
  unfold ensembleMinRank inputMinRank
  rw [minimum_ensemble_rank_eq_pure (fun x => LinearMap.toMatrix bJ bO (C x))]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  have hm (x : I) : (LinearMap.toMatrix bJ bO (C x)).rank =
      finrank ℂ (LinearMap.range (C x)) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ bO bJ,Matrix.toLin_toMatrix]
  simp_rw [hm]

end matrices

/-- The order-zero rank formula for all finite ensembles of joint inputs. -/
theorem ensemble_min_rank_multiplicative [FiniteDimensional ℂ F] [Nontrivial H]
    {j₁ o₁ j₂ o₂ j₃ o₃ : Type*}
    [Fintype j₁] [DecidableEq j₁] [Fintype o₁]
    [Fintype j₂] [DecidableEq j₂] [Fintype o₂]
    [Fintype j₃] [DecidableEq j₃] [Fintype o₃]
    (bE : Module.Basis j₁ ℂ E) (bQ : Module.Basis o₁ ℂ (ℂ × ℂ))
    (bD : Module.Basis j₂ ℂ D) (bF : Module.Basis o₂ ℂ F)
    (bED : Module.Basis j₃ ℂ (E ⊗[ℂ] D)) (bQF : Module.Basis o₃ ℂ (F × F))
    (U : (ℂ × ℂ) →ₗ[ℂ] (E →ₗ[ℂ] ℂ × ℂ)) (W : H →ₗ[ℂ] (D →ₗ[ℂ] F))
    (hU : Function.Injective U) (hW : Function.Injective W) :
    ensembleMinRank bED bQF (jointCoeff U W) = ensembleMinRank bE bQ U * ensembleMinRank bD bF W := by
  simp only [ensembleMinRank_eq_inputMinRank]
  exact input_min_rank_multiplicative U W hU hW

section kraus
variable {ii oo ee : Type*} [Fintype ii] [Fintype oo] [Fintype ee]

/-- Coefficient matrix of the pure input x for the Kraus family K. -/
def krausCoeff (K : ee → Matrix oo ii ℂ) (x : ii → ℂ) : Matrix oo ee ℂ :=
  fun a e => (K e *ᵥ x) a

def krausAction (K : ee → Matrix oo ii ℂ) (ρ : Matrix ii ii ℂ) : Matrix oo oo ℂ :=
  ∑ e, K e * ρ * (K e)ᴴ

omit [Fintype oo] in
/-- For any input Gram factor T, the channel output is exactly the sum
of the output Grams of its columns. -/
theorem krausAction_gram {j : Type*} [Fintype j]
    (K : ee → Matrix oo ii ℂ) (T : Matrix ii j ℂ) :
    krausAction K (T * Tᴴ) =
      ∑ k, krausCoeff K (T.col k) * (krausCoeff K (T.col k))ᴴ := by
  classical
  unfold krausAction
  calc
    _ = ∑ i, (K i * T) * (K i * T)ᴴ := by simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      ext a b
      simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        krausCoeff,Matrix.mulVec,dotProduct]
      exact Finset.sum_comm

open scoped MatrixOrder

/-- Every density input admits the Gram factor used in the ensemble proof. -/
theorem density_gram {ρ : Matrix ii ii ℂ} [DecidableEq ii]
    (hρ : ρ.PosSemidef) : ∃ T : Matrix ii ii ℂ, ρ = T * Tᴴ := by
  refine ⟨CFC.sqrt ρ,?_⟩
  have hh := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
  rw [hh,← sq,CFC.sq_sqrt ρ hρ.nonneg]

set_option maxHeartbeats 900000 in
/-- The minimum pure output rank lower-bounds the output rank of any
positive input of trace one, for an actual Kraus family. -/
theorem min_pure_le_density_rank (K : ee → Matrix oo ii ℂ)
    {ρ : Matrix ii ii ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    sInf {k : ℕ | ∃ x : ii → ℂ, x ≠ 0 ∧ (krausCoeff K x).rank = k} ≤
      (krausAction K ρ).rank := by
  classical
  obtain ⟨T,hT⟩ := density_gram hρ
  obtain ⟨i,hi⟩ : ∃ i, T.col i ≠ 0 := by
    by_contra! h
    have hzero : T = 0 := by
      ext a b
      exact congrFun (h b) a
    simp [hT,hzero] at ht
  rw [hT,krausAction_gram]
  have hm : (krausCoeff K (T.col i)).rank ∈
      {k : ℕ | ∃ x : ii → ℂ, x ≠ 0 ∧ (krausCoeff K x).rank = k} := ⟨_,hi,rfl⟩
  exact (csInf_le (OrderBot.bddBelow _) hm).trans (rank_le_ensemble_rank (fun k => krausCoeff K (T.col k)) i)

/-- Every pure input vector can be normalized at the density-matrix level
without changing its output rank. -/
theorem pure_rank_attained_on_density (K : ee → Matrix oo ii ℂ)
    (x : ii → ℂ) (hx : x ≠ 0) :
    ∃ ρ : Matrix ii ii ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (krausAction K ρ).rank = (krausCoeff K x).rank := by
  classical
  let L := Matrix.replicateCol Unit x
  let P := L * Lᴴ
  have hL : L ≠ 0 := by
    intro h
    apply hx
    funext i
    exact congrArg (fun A : Matrix ii Unit ℂ => A i ()) h
  have hp : P.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose L
  have ht : P.trace ≠ 0 := fun h => hL ((Matrix.trace_mul_conjTranspose_self_eq_zero_iff).mp h)
  have ht' := Complex.nonneg_iff.mp hp.trace_nonneg
  have hre : (P.trace.re : ℂ) = P.trace := Complex.ext rfl ht'.2
  have hpos : 0 ≤ P.trace⁻¹ := by
    rw [← hre,← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr ht'.1)
  refine ⟨P.trace⁻¹ • P,hp.smul hpos,?_,?_⟩
  · rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht]
  · have hlin : krausAction K (P.trace⁻¹ • P) = P.trace⁻¹ • krausAction K P := by
      simp [krausAction,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
    rw [hlin,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero ht))]
    change (krausAction K (L * Lᴴ)).rank = _
    rw [krausAction_gram]
    have hcol (k : Unit) : L.col k = x := rfl
    simp [hcol]

/-- All positive trace-one input matrices are allowed, and a pure input
attains the least output rank. This result holds for every finite Kraus family. -/
theorem density_min_rank_eq_pure [Nonempty ii] (K : ee → Matrix oo ii ℂ) :
    sInf {k : ℕ | ∃ ρ : Matrix ii ii ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (krausAction K ρ).rank = k} =
    sInf {k : ℕ | ∃ x : ii → ℂ, x ≠ 0 ∧ (krausCoeff K x).rank = k} := by
  classical
  have hp : ({k : ℕ | ∃ x : ii → ℂ, x ≠ 0 ∧ (krausCoeff K x).rank = k} : Set ℕ).Nonempty := by
    obtain ⟨x,hx⟩ := exists_ne (0 : ii → ℂ)
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := csInf_mem hp
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨ρ,hρ,ht,hr⟩ := pure_rank_attained_on_density K x hx
    exact ⟨ρ,hρ,ht,hr.trans he⟩
  · rintro _ ⟨ρ,hρ,ht,rfl⟩
    exact min_pure_le_density_rank K hρ ht

end kraus
end Renyi.RankEntropy
