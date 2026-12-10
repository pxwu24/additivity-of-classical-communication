import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Module

/-! The column space of a tensor pencil with a two-row first factor.
A column at a decomposable input is a pair of vectors. Its span is the
full column space since decomposable inputs span a tensor product. -/
namespace Renyi.MinRank
open Module LinearMap

variable {K E D F : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup D] [Module K D]
  [AddCommGroup F] [Module K F]

/-- A full pencil has a vector killed by its first map but not its second.
Otherwise the second map factors through the first and an eigenvalue
of the resulting endomorphism produces a nonsurjective pencil member. -/
theorem exists_kernel_witness [IsAlgClosed K]
    (A B : E →ₗ[K] K × K)
    (hp : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → Function.Surjective (a • A + b • B)) :
    ∃ v : E, A v = 0 ∧ B v ≠ 0 := by
  classical
  by_contra! hn
  have ha : Function.Surjective A := by simpa using hp 1 0 (Or.inl one_ne_zero)
  obtain ⟨j, hj⟩ := A.exists_rightInverse_of_surjective (range_eq_top.mpr ha)
  have hj' : ∀ z, A (j z) = z := LinearMap.ext_iff.mp hj
  let T := B.comp j
  have hfac (v : E) : T (A v) = B v := by
    have hz := hn (j (A v) - v) (by simp [hj'])
    simpa [T, sub_eq_zero] using hz
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T
  have hs := hp (-c) 1 (Or.inr one_ne_zero)
  have hTs : Function.Surjective (T - c • (LinearMap.id : (K × K) →ₗ[K] K × K)) := by
    intro z
    obtain ⟨v, hv⟩ := hs z
    refine ⟨A v, ?_⟩
    simpa [hfac, sub_eq_add_neg, add_comm] using hv
  have hi := LinearMap.injective_iff_surjective.mpr hTs
  exact (Module.End.hasEigenvalue_iff.mp hc) (by
    rw [Module.End.eigenspace_def]
    exact LinearMap.ker_eq_bot.mpr hi)

/-- The columns obtained by applying a tensor pencil to pure tensors. -/
def column (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F) (v : E) (t : D) : F × F :=
  ((A v).1 • X t + (B v).1 • Y t, (A v).2 • X t + (B v).2 • Y t)

def columnSpace (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F) : Submodule K (F × F) :=
  Submodule.span K {z | ∃ v t, column A B X Y v t = z}

theorem column_mem (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F) (v : E) (t : D) :
    column A B X Y v t ∈ columnSpace A B X Y :=
  Submodule.subset_span ⟨v, t, rfl⟩

/-- Rank-nullity on the column space. The two independent diagonal blocks
need only be supplied through their inclusions into kernel and image. -/
theorem rank_ge_of_two_blocks [FiniteDimensional K F]
    (S : Submodule K (F × F)) (p : (F × F) →ₗ[K] F)
    (U V : Submodule K F) (J : U →ₗ[K] S)
    (hJ : Function.Injective J) (hpJ : ∀ u, p (J u) = 0)
    (hV : V ≤ LinearMap.range (p.comp S.subtype)) :
    finrank K U + finrank K V ≤ finrank K S := by
  let f := p.comp S.subtype
  let j : U →ₗ[K] LinearMap.ker f := J.codRestrict _ hpJ
  have hj : Function.Injective j := fun _ _ h => hJ (congrArg Subtype.val h)
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  have hv := Submodule.finrank_mono hV
  have he := f.finrank_range_add_finrank_ker
  change finrank K U ≤ finrank K (LinearMap.ker f) at hk
  change finrank K V ≤ finrank K (LinearMap.range f) at hv
  omega

/-- The nonzero second coefficient case of the factor-two lower bound. -/
theorem columnSpace_ge_twice_of_right [IsAlgClosed K] [FiniteDimensional K F]
    (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F) (V : Submodule K (D →ₗ[K] F))
    (r : ℕ) (hV : ∀ f ∈ V, f ≠ 0 → r ≤ finrank K (LinearMap.range f))
    (hX : X ∈ V) (hY : Y ∈ V) (hy : Y ≠ 0)
    (hp : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → Function.Surjective (a • A + b • B)) :
    2 * r ≤ finrank K (columnSpace A B X Y) := by
  classical
  obtain ⟨v, hAv, hBv⟩ := exists_kernel_witness A B hp
  let b := B v
  have hb : b.1 ≠ 0 ∨ b.2 ≠ 0 := by
    by_contra! h
    exact hBv (Prod.ext h.1 h.2)
  let d : (K × K) →ₗ[K] K := b.1 • LinearMap.snd K K K - b.2 • LinearMap.fst K K K
  let p : (F × F) →ₗ[K] F := b.1 • LinearMap.snd K F F - b.2 • LinearMap.fst K F F
  let i : F →ₗ[K] F × F := (b.1 • LinearMap.id).prod (b.2 • LinearMap.id)
  have hi (u : F) : i u = (b.1 • u, b.2 • u) := rfl
  have hpi (u : F) : p (i u) = 0 := by simp [p,hi,smul_smul,mul_comm]
  have hiinj : Function.Injective i := by
    intro x y h
    rcases hb with h₁ | h₂
    · exact smul_right_injective F h₁ (congrArg Prod.fst h)
    · exact smul_right_injective F h₂ (congrArg Prod.snd h)
  let S := columnSpace A B X Y
  let J : LinearMap.range Y →ₗ[K] S :=
    (i.comp (LinearMap.range Y).subtype).codRestrict S (by
      rintro ⟨_, t, rfl⟩
      simpa [i,b, column, hAv] using column_mem A B X Y v t)
  have hJ (u : LinearMap.range Y) : (J u : F × F) = i (u : F) := rfl
  have hJinj : Function.Injective J := by
    intro x y h
    exact Subtype.ext (hiinj (congrArg Subtype.val h))
  have hJp (u : LinearMap.range Y) : p (J u) = 0 := by rw [hJ]; exact hpi _
  obtain ⟨t, ht⟩ : ∃ t, Y t ≠ 0 := by
    by_contra! h
    exact hy (LinearMap.ext h)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K ht
  obtain ⟨u, hu⟩ : ∃ u, d u ≠ 0 := by
    rcases hb with h | h
    · exact ⟨(0,1), by simpa [d] using h⟩
    · exact ⟨(1,0), by simpa [d] using h⟩
  obtain ⟨w, hw⟩ := hp (l (X t)) (l (Y t)) (Or.inr (by rw [hl]; exact one_ne_zero)) u
  let G : D →ₗ[K] F := d (A w) • X + d (B w) • Y
  have hG : G ≠ 0 := by
    intro hg
    have hz := congrArg l (DFunLike.congr_fun hg t)
    have he : d (((l (X t)) • A + (l (Y t)) • B) w) = 0 := by
      simpa [G, mul_comm] using hz
    exact hu (hw ▸ he)
  have hGV : G ∈ V := V.add_mem (V.smul_mem _ hX) (V.smul_mem _ hY)
  have hproj (k : D) : p (column A B X Y w k) = G k := by
    simp [G,column,p,d]
    module
  have hR : LinearMap.range G ≤ LinearMap.range (p.comp S.subtype) := by
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨_,column_mem A B X Y w k⟩,hproj k⟩
  have hdim := rank_ge_of_two_blocks S p _ _ J hJinj hJp hR
  have h₁ := hV Y hY hy
  have h₂ := hV G hGV hG
  change 2 * r ≤ finrank K S
  omega

theorem columnSpace_swap (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F) :
    columnSpace B A Y X = columnSpace A B X Y := by
  simp only [columnSpace, column, add_comm]

theorem columnSpace_ge_twice [IsAlgClosed K] [FiniteDimensional K F]
    (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F) (V : Submodule K (D →ₗ[K] F))
    (r : ℕ) (hV : ∀ f ∈ V, f ≠ 0 → r ≤ finrank K (LinearMap.range f))
    (hX : X ∈ V) (hY : Y ∈ V) (hxy : X ≠ 0 ∨ Y ≠ 0)
    (hp : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → Function.Surjective (a • A + b • B)) :
    2 * r ≤ finrank K (columnSpace A B X Y) := by
  rcases hxy with h | h
  · rw [← columnSpace_swap]
    exact columnSpace_ge_twice_of_right B A Y X V r hV hY hX h
      (fun a b hab => by simpa only [add_comm] using hp b a hab.symm)
  · exact columnSpace_ge_twice_of_right A B X Y V r hV hX hY h hp

/-- Irrespective of the first pencil, one nonzero projected block of a
nonzero tensor pencil already has at least the partner's minimum rank. -/
theorem columnSpace_ge_partner [FiniteDimensional K F]
    (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F) (V : Submodule K (D →ₗ[K] F))
    (r : ℕ) (hV : ∀ f ∈ V, f ≠ 0 → r ≤ finrank K (LinearMap.range f))
    (hX : X ∈ V) (hY : Y ∈ V) (hS : columnSpace A B X Y ≠ ⊥) :
    r ≤ finrank K (columnSpace A B X Y) := by
  classical
  obtain ⟨v,t,ht⟩ : ∃ v t, column A B X Y v t ≠ 0 := by
    by_contra! h
    apply hS
    exact le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨v,t,rfl⟩; simp [h])) bot_le
  let S := columnSpace A B X Y
  have row (P : (F × F) →ₗ[K] F) (a b : K)
      (eqn : ∀ k, P (column A B X Y v k) = (a • X + b • Y) k)
      (hn : P (column A B X Y v t) ≠ 0) : r ≤ finrank K S := by
    let G := a • X + b • Y
    have hG : G ≠ 0 := fun h => hn (by rw [eqn]; exact DFunLike.congr_fun h t)
    have hr : LinearMap.range G ≤ LinearMap.range (P.comp S.subtype) := by
      rintro _ ⟨k,rfl⟩
      exact ⟨⟨_,column_mem A B X Y v k⟩,eqn k⟩
    exact (hV _ (V.add_mem (V.smul_mem _ hX) (V.smul_mem _ hY)) hG).trans
      ((Submodule.finrank_mono hr).trans (P.comp S.subtype).finrank_range_le)
  by_cases h : (column A B X Y v t).1 = 0
  · exact row (LinearMap.snd K F F) _ _ (fun _ => rfl)
      (fun h₂ => ht (Prod.ext h h₂))
  · exact row (LinearMap.fst K F F) _ _ (fun _ => rfl) h

/-- Upper bound for a product with arbitrary two-row first coefficient. -/
theorem product_upper_two [FiniteDimensional K F]
    (A B : E →ₗ[K] K × K) (X : D →ₗ[K] F) :
    finrank K (columnSpace A B X 0) ≤ 2 * finrank K (LinearMap.range X) := by
  let U := LinearMap.range X
  let i := U.subtype.prodMap U.subtype
  have hs : columnSpace A B X 0 ≤ LinearMap.range i := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,t,rfl⟩
    exact ⟨((A v).1 • X.rangeRestrict t, (A v).2 • X.rangeRestrict t),
      by simp [i, column]⟩
  have h := (Submodule.finrank_mono hs).trans i.finrank_range_le
  simpa [Module.finrank_prod, two_mul, U] using h

/-- The minimum-rank statement in the full two-row pencil case. -/
theorem isLeast_full_pencil_ranks [IsAlgClosed K] [FiniteDimensional K F]
    (A B : E →ₗ[K] K × K) (V : Submodule K (D →ₗ[K] F)) (r : ℕ)
    (hV : IsLeast {k | ∃ f ∈ V, f ≠ 0 ∧ finrank K (LinearMap.range f) = k} r)
    (hp : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → Function.Surjective (a • A + b • B)) :
    IsLeast {k | ∃ X ∈ V, ∃ Y ∈ V, (X ≠ 0 ∨ Y ≠ 0) ∧
      finrank K (columnSpace A B X Y) = k} (2*r) := by
  have hlo : ∀ f ∈ V, f ≠ 0 → r ≤ finrank K (LinearMap.range f) :=
    fun f hf hn => hV.2 ⟨f,hf,hn,rfl⟩
  obtain ⟨x,hx,hn,hr⟩ := hV.1
  constructor
  · refine ⟨x,hx,0,V.zero_mem,Or.inl hn,le_antisymm ?_ ?_⟩
    · simpa [hr] using product_upper_two A B x
    · exact columnSpace_ge_twice A B x 0 V r hlo hx V.zero_mem (Or.inl hn) hp
  · rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
    exact columnSpace_ge_twice A B x y V r hlo hx hy hxy hp

open scoped TensorProduct

/-- The tensor pencil, as a linear map, using the two coordinates of its
first output factor. The displayed bilinear map is its action on pure inputs. -/
def tensorPencil (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F) :
    E ⊗[K] D →ₗ[K] F × F :=
  TensorProduct.lift (LinearMap.mk₂ K (column A B X Y)
    (by intros; ext <;> simp [column,add_smul,add_add_add_comm])
    (by intros; ext <;> simp [column,smul_smul,smul_add])
    (by intros; ext <;> simp [column,smul_add,add_add_add_comm])
    (by intros; ext <;> simp [column,smul_add,smul_smul,mul_comm]))

@[simp] theorem tensorPencil_tmul (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F)
    (v : E) (t : D) :
    tensorPencil A B X Y (v ⊗ₜ[K] t) = column A B X Y v t := rfl

theorem range_tensorPencil (A B : E →ₗ[K] K × K) (X Y : D →ₗ[K] F) :
    LinearMap.range (tensorPencil A B X Y) = columnSpace A B X Y := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact column_mem A B X Y a b
    | add x y hx hy => simpa using (columnSpace A B X Y).add_mem hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,t,rfl⟩
    exact ⟨v ⊗ₜ[K] t,rfl⟩

private theorem singleColumn (A B : E →ₗ[K] K × K) (X : D →ₗ[K] F)
    (a b : K) (v : E) (t : D) :
    column A B (a • X) (b • X) v t =
      ((((a • A + b • B) v).1 • X t), (((a • A + b • B) v).2 • X t)) := by
  ext <;> simp [column,add_smul,smul_smul,mul_comm]

private theorem product_is_nonzero (A B : E →ₗ[K] K × K) (X : D →ₗ[K] F)
    (a b : K) (hP : a • A + b • B ≠ 0) (hX : X ≠ 0) :
    columnSpace A B (a • X) (b • X) ≠ ⊥ := by
  classical
  obtain ⟨v,hv⟩ : ∃ v, (a • A + b • B) v ≠ 0 := by
    by_contra! h
    exact hP (LinearMap.ext h)
  obtain ⟨t,ht⟩ : ∃ t, X t ≠ 0 := by
    by_contra! h
    exact hX (LinearMap.ext h)
  intro h
  have hz := column_mem A B (a • X) (b • X) v t
  rw [h,Submodule.mem_bot,singleColumn] at hz
  apply hv
  exact Prod.ext ((smul_eq_zero.mp (congrArg Prod.fst hz)).resolve_right ht)
    ((smul_eq_zero.mp (congrArg Prod.snd hz)).resolve_right ht)

/-- A product whose first coefficient has rank one has rank at most that of
its second coefficient, including for nonsquare and singular coefficients. -/
theorem product_upper_one [FiniteDimensional K F] (A B : E →ₗ[K] K × K)
    (X : D →ₗ[K] F) (a b : K) (hP : a • A + b • B ≠ 0)
    (hr : finrank K (LinearMap.range (a • A + b • B)) = 1) :
    finrank K (columnSpace A B (a • X) (b • X)) ≤ finrank K (LinearMap.range X) := by
  classical
  let P := a • A + b • B
  obtain ⟨v,hv⟩ : ∃ v, P v ≠ 0 := by
    by_contra! h
    exact hP (LinearMap.ext h)
  let p := P.rangeRestrict v
  have hp : p ≠ 0 := fun h => hv (congrArg Subtype.val h)
  let i : F →ₗ[K] F × F := ((P v).1 • LinearMap.id).prod ((P v).2 • LinearMap.id)
  let j := i.comp (LinearMap.range X).subtype
  have hs : columnSpace A B (a • X) (b • X) ≤ LinearMap.range j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,t,rfl⟩
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' p hp).mp hr (P.rangeRestrict w)
    have he : c • P v = P w := congrArg Subtype.val hc
    rw [singleColumn]
    change (((P w).1) • X t, ((P w).2) • X t) ∈ _
    rw [← he]
    exact ⟨c • X.rangeRestrict t, by simp [j,i,smul_smul]⟩
  exact (Submodule.finrank_mono hs).trans j.finrank_range_le

/-- Minimum-rank multiplicativity for the tensor pencil of an arbitrary
two-dimensional subspace of complex two-row maps and any partner subspace.
The first independent pair is a basis of the first subspace. The two
minimum hypotheses specify the factors' minimum nonzero ranks.
The conclusion is again a minimum, with attainment. -/
theorem minimum_rank_multiplicative [IsAlgClosed K] [FiniteDimensional K F]
    (A B : E →ₗ[K] K × K) (V : Submodule K (D →ₗ[K] F)) (m r : ℕ)
    (indep : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → a • A + b • B ≠ 0)
    (hU : IsLeast {k | ∃ a b : K, a • A + b • B ≠ 0 ∧
      finrank K (LinearMap.range (a • A + b • B)) = k} m)
    (hV : IsLeast {k | ∃ f ∈ V, f ≠ 0 ∧ finrank K (LinearMap.range f) = k} r) :
    IsLeast {k | ∃ X ∈ V, ∃ Y ∈ V, tensorPencil A B X Y ≠ 0 ∧
      finrank K (LinearMap.range (tensorPencil A B X Y)) = k} (m*r) := by
  classical
  obtain ⟨a,b,hab,hr⟩ := hU.1
  obtain ⟨f,hf,hfn,hfr⟩ := hV.1
  have hm1 : 1 ≤ m := by
    rw [← hr,Submodule.one_le_finrank_iff,LinearMap.range_eq_bot.ne]
    exact hab
  have hdim : finrank K (K × K) = 2 := by simp [Module.finrank_prod]
  have hm2 : m ≤ 2 := by
    rw [← hr,← hdim]
    exact Submodule.finrank_le _
  have hrmin : ∀ f ∈ V, f ≠ 0 → r ≤ finrank K (LinearMap.range f) :=
    fun k hk hn => hV.2 ⟨k,hk,hn,rfl⟩
  have lower (X Y : D →ₗ[K] F) (hx : X ∈ V) (hy : Y ∈ V)
      (hn : columnSpace A B X Y ≠ ⊥) : m*r ≤ finrank K (columnSpace A B X Y) := by
    by_cases hm : m = 1
    · simpa [hm] using columnSpace_ge_partner A B X Y V r hrmin hx hy hn
    · have hm : m = 2 := by omega
      have hp (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0) : Function.Surjective (x • A + y • B) := by
        apply LinearMap.range_eq_top.mp
        by_contra h
        have hlt := Submodule.finrank_lt h
        have hle := hU.2 (show finrank K (LinearMap.range (x • A + y • B)) ∈ _
          from ⟨x,y,indep x y hxy,rfl⟩)
        omega
      have hxy : X ≠ 0 ∨ Y ≠ 0 := by
        by_contra! hz
        apply hn
        apply le_antisymm _ bot_le
        apply Submodule.span_le.mpr
        rintro _ ⟨v,t,rfl⟩
        simp [hz.1,hz.2,column]
      simpa [hm] using columnSpace_ge_twice A B X Y V r hrmin hx hy hxy hp
  constructor
  · have hn := product_is_nonzero A B f a b hab hfn
    refine ⟨a • f,V.smul_mem _ hf,b • f,V.smul_mem _ hf,?_,?_⟩
    · intro hz
      apply hn
      rw [← range_tensorPencil,hz,LinearMap.range_zero]
    · rw [range_tensorPencil]
      apply le_antisymm _ (lower _ _ (V.smul_mem _ hf) (V.smul_mem _ hf) hn)
      by_cases hm : m = 1
      · simpa [hm,hfr] using product_upper_one A B f a b hab (hr.trans hm)
      · have hm : m = 2 := by omega
        have he : columnSpace A B (a • f) (b • f) =
            columnSpace (a • A + b • B) 0 f 0 := by
          simp only [columnSpace,singleColumn]
          congr 1
          ext z
          constructor <;> rintro ⟨v,t,ht⟩ <;> exact ⟨v,t, by simpa [column] using ht⟩
        rw [he,hm,← hfr]
        exact product_upper_two _ _ _
  · rintro _ ⟨x,hx,y,hy,hn,rfl⟩
    rw [range_tensorPencil]
    apply lower x y hx hy
    rw [← range_tensorPencil]
    exact fun h => hn (LinearMap.range_eq_bot.mp h)

/-- Ranks of all nonzero elements of the first coefficient pencil. -/
def pencilRanks (A B : E →ₗ[K] K × K) : Set ℕ :=
  {k | ∃ a b : K, a • A + b • B ≠ 0 ∧ finrank K (LinearMap.range (a • A + b • B)) = k}

/-- Ranks of all nonzero partner coefficients. -/
def partnerRanks (V : Submodule K (D →ₗ[K] F)) : Set ℕ :=
  {k | ∃ f ∈ V, f ≠ 0 ∧ finrank K (LinearMap.range f) = k}

/-- Ranks of the nonzero coefficients in the tensor product subspace. -/
def productRanks (A B : E →ₗ[K] K × K) (V : Submodule K (D →ₗ[K] F)) : Set ℕ :=
  {k | ∃ X ∈ V, ∃ Y ∈ V, tensorPencil A B X Y ≠ 0 ∧
    finrank K (LinearMap.range (tensorPencil A B X Y)) = k}

private theorem pencilRanks_nonempty (A B : E →ₗ[K] K × K)
    (indep : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → a • A + b • B ≠ 0) :
    (pencilRanks A B).Nonempty := ⟨_,1,0,indep 1 0 (Or.inl one_ne_zero),rfl⟩

private theorem partnerRanks_nonempty (V : Submodule K (D →ₗ[K] F)) (hV : V ≠ ⊥) :
    (partnerRanks V).Nonempty := by
  obtain ⟨f,hf,hn⟩ := V.ne_bot_iff.mp hV
  exact ⟨_,f,hf,hn,rfl⟩

/-- Minimum rank multiplicativity, with the minima defined as natural infima. -/
theorem minimum_rank_formula [IsAlgClosed K] [FiniteDimensional K F]
    (A B : E →ₗ[K] K × K) (V : Submodule K (D →ₗ[K] F))
    (indep : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → a • A + b • B ≠ 0)
    (hV : V ≠ ⊥) :
    sInf (productRanks A B V) = sInf (pencilRanks A B) * sInf (partnerRanks V) :=
  (minimum_rank_multiplicative A B V _ _ indep (isLeast_csInf (pencilRanks_nonempty A B indep))
    (isLeast_csInf (partnerRanks_nonempty V hV))).csInf_eq

/-- The order-zero entropy of the coefficient model, with logarithms to base 2. -/
theorem order_zero_entropy_additive [IsAlgClosed K] [FiniteDimensional K F]
    (A B : E →ₗ[K] K × K) (V : Submodule K (D →ₗ[K] F))
    (indep : ∀ a b : K, a ≠ 0 ∨ b ≠ 0 → a • A + b • B ≠ 0) (hV : V ≠ ⊥) :
    Real.logb 2 ((sInf (productRanks A B V) : ℕ) : ℝ) =
      Real.logb 2 ((sInf (pencilRanks A B) : ℕ) : ℝ) + Real.logb 2 ((sInf (partnerRanks V) : ℕ) : ℝ) := by
  obtain ⟨a,b,hn,he⟩ := csInf_mem (pencilRanks_nonempty A B indep)
  obtain ⟨f,_,hfn,hfe⟩ := csInf_mem (partnerRanks_nonempty V hV)
  have hl : sInf (pencilRanks A B) ≠ 0 := by
    rw [← he]
    exact fun h => hn (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have hr : sInf (partnerRanks V) ≠ 0 := by
    rw [← hfe]
    exact fun h => hfn (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  rw [minimum_rank_formula A B V indep hV, Nat.cast_mul,
    Real.logb_mul (by exact_mod_cast hl) (by exact_mod_cast hr)]

open scoped ComplexOrder
/-- A pure Stinespring coefficient matrix and its output have equal rank. -/
theorem rank_pure_output {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι κ ℂ) : (C * C.conjTranspose).rank = C.rank := by
  classical
  exact Matrix.rank_self_mul_conjTranspose C

end Renyi.MinRank
