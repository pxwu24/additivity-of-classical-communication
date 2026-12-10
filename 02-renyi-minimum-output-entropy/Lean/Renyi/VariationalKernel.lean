import Renyi.RankReduction
import QubitAdditivity.BetaBlocks
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Lagrange

/-! # The kernel lemma from the three variational equations

All matrices may be rectangular. The three stationary block identities enter
as hypotheses; the two Gram identities, operator comparisons and rank-sized
compression are their algebraic consequences. -/

set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Renyi.VariationalKernel
open Matrix Polynomial
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {r s t u : Type*}
  [Fintype r] [Fintype s] [Fintype t] [Fintype u]
  [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]

/-- Functional calculus respects rectangular intertwiners of Hermitian matrices.
Interpolation on the union of the spectra also permits negative powers at zero. -/
private theorem cfc_intertwine {A : Matrix r r ℂ} {B : Matrix s s ℂ}
    (X : Matrix r s ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : X * B = A * X) (f : ℝ → ℝ) : X * cfc f B = cfc f A * X := by
  classical
  let S := (Set.toFinite (spectrum ℝ A ∪ spectrum ℝ B)).toFinset
  let P := Lagrange.interpolate S id f
  have he {x : ℝ} (hx : x ∈ spectrum ℝ A ∪ spectrum ℝ B) : P.eval x = f x :=
    Lagrange.eval_interpolate_at_node f Function.injective_id.injOn (by simpa [S] using hx)
  rw [cfc_congr' (fun x hx => (he (Or.inr hx)).symm), cfc_polynomial P B (show IsSelfAdjoint B from hB),
      cfc_congr' (fun x hx => (he (Or.inl hx)).symm), cfc_polynomial P A (show IsSelfAdjoint A from hA)]
  have hpow (n : ℕ) : X * B^n = A^n * X := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, h, Matrix.mul_assoc]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Matrix.mul_add, Matrix.add_mul, hP, hQ]
  | monomial n a => simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.mul_smul, Matrix.smul_mul, hpow]

private theorem mul_rpow_pred {A : Matrix r r ℂ} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    A * A ^ (p-1) = A ^ p := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg, CFC.rpow_eq_cfc_real hA.nonneg]
  conv_lhs => lhs; rw [← cfc_id' (R := ℝ) A (show IsSelfAdjoint A from hA.1)]
  rw [← cfc_mul (fun x : ℝ => x) (fun x : ℝ => x ^ (p-1)) A continuousOn_id ((Set.toFinite _).continuousOn _)]
  apply cfc_congr'
  intro x _
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hp.ne']
  · rw [Real.rpow_sub_one hx]
    field_simp

/-- The rectangular gradient matrix of a Schatten trace power, with exponent
parameter `p=q/2`. -/
def slope (X : Matrix r s ℂ) (p : ℝ) : Matrix r s ℂ := X * (Xᴴ * X) ^ (p-1)

/-- Both Gram identities for the gradient matrix, also for singular matrices. -/
theorem slope_grams (X : Matrix r s ℂ) {p : ℝ} (hp : 0 < p) :
    Xᴴ * slope X p = (Xᴴ*X)^p ∧ slope X p * Xᴴ = (X*Xᴴ)^p := by
  have hR := Matrix.posSemidef_conjTranspose_mul_self X
  have hL := Matrix.posSemidef_self_mul_conjTranspose X
  have hturn : (Xᴴ*X) ^ (p-1) * Xᴴ = Xᴴ * (X*Xᴴ) ^ (p-1) := by
    rw [CFC.rpow_eq_cfc_real hR.nonneg, CFC.rpow_eq_cfc_real hL.nonneg]
    exact (cfc_intertwine Xᴴ hR.1 hL.1 (Matrix.mul_assoc _ _ _).symm _).symm
  constructor
  · rw [slope, ← Matrix.mul_assoc, mul_rpow_pred hR hp]
  · rw [slope, Matrix.mul_assoc, hturn, ← Matrix.mul_assoc, mul_rpow_pred hL hp]

/-- A real power of a positive block diagonal matrix acts on each block. -/
private theorem rpow_blocks {A : Matrix r r ℂ} {B : Matrix s s ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (fromBlocks A 0 0 B).PosSemidef) (p : ℝ) :
    (fromBlocks A 0 0 B)^p = fromBlocks (A^p) 0 0 (B^p) := by
  rw [CFC.rpow_eq_cfc_real h.nonneg, CFC.rpow_eq_cfc_real hA.nonneg,
    CFC.rpow_eq_cfc_real hB.nonneg, QubitAdditivity.BetaBlocks.cfc_diagonal A B hA.1 hB.1]

/-- The upper left corner of the right Gram power dominates the upper left
block's Gram power. The lower right corner of the left Gram power gives the
corresponding estimate for the lower right block. -/
theorem triangle_corner_dominance
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) :
    let Z := fromBlocks L (0 : Matrix r u ℂ) M N
    (Lᴴ*L)^p ≤ ((Zᴴ*Z)^p).toBlocks₁₁ ∧ (N*Nᴴ)^p ≤ ((Z*Zᴴ)^p).toBlocks₂₂ := by
  let Z := fromBlocks L (0 : Matrix r u ℂ) M N
  let F : Matrix (r ⊕ s) (t ⊕ u) ℂ := fromBlocks L 0 0 0
  let G : Matrix (r ⊕ s) (t ⊕ u) ℂ := fromBlocks 0 0 M N
  let P : Matrix (r ⊕ s) (t ⊕ u) ℂ := fromBlocks 0 0 0 N
  let Q : Matrix (r ⊕ s) (t ⊕ u) ℂ := fromBlocks L 0 M 0
  have hF : Fᴴ*F = fromBlocks (Lᴴ*L) 0 0 0 := by
    simp [F, fromBlocks_conjTranspose, fromBlocks_multiply]
  have hP : P*Pᴴ = fromBlocks 0 0 0 (N*Nᴴ) := by
    simp [P, fromBlocks_conjTranspose, fromBlocks_multiply]
  have hr : Fᴴ*F + Gᴴ*G = Zᴴ*Z := by
    simp [F, G, Z, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add]
  have hl : P*Pᴴ + Q*Qᴴ = Z*Zᴴ := by
    simp [P, Q, Z, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add, add_comm]
  have h₁ := CFC.rpow_le_rpow (p := p) ⟨hp.le, hp'⟩
    (le_add_of_nonneg_right (a := Fᴴ*F) (posSemidef_conjTranspose_mul_self G).nonneg)
  have h₂ := CFC.rpow_le_rpow (p := p) ⟨hp.le, hp'⟩
    (le_add_of_nonneg_right (a := P*Pᴴ) (posSemidef_self_mul_conjTranspose Q).nonneg)
  have hFp := hF ▸ posSemidef_conjTranspose_mul_self F
  have hPp := hP ▸ posSemidef_self_mul_conjTranspose P
  rw [hr, hF, rpow_blocks (posSemidef_conjTranspose_mul_self L) PosSemidef.zero hFp p] at h₁
  rw [hl, hP, rpow_blocks PosSemidef.zero (posSemidef_self_mul_conjTranspose N) hPp p] at h₂
  exact ⟨(Matrix.le_iff.mp h₁).submatrix Sum.inl, (Matrix.le_iff.mp h₂).submatrix Sum.inr⟩

/-- The three block identities of the variational equations (5.5), with the
weights already multiplied by the minimizing ratio. -/
def StationaryBlocks (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    (p α β γ : ℝ) : Prop :=
  let Z := fromBlocks L (0 : Matrix r u ℂ) M N
  let G := slope Z p
  G.toBlocks₁₁ = α • slope L p ∧ G.toBlocks₂₁ = β • slope M p ∧ G.toBlocks₂₂ = γ • slope N p

omit [Fintype t] [DecidableEq t] in
private theorem move_weight {A B : Matrix t t ℂ} {α β : ℝ} (h : A ≤ α • A + β • B) :
    (β • B - (1-α) • A).PosSemidef := by
  change (α • A + β • B - A).PosSemidef at h
  convert! h using 1
  rw [sub_smul, one_smul]
  abel

/-- The two weighted Löwner bounds of the kernel lemma follow from the three stationary
block equations alone. In the manuscript, `α=δu`, `β=δv` and `γ=δw`. -/
theorem weighted_bounds_of_stationary
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) {p α β γ : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (h : StationaryBlocks L M N p α β γ) :
    (β • ((Mᴴ*M)^p) - (1-α) • ((Lᴴ*L)^p)).PosSemidef ∧
    (β • ((M*Mᴴ)^p) - (1-γ) • ((N*Nᴴ)^p)).PosSemidef := by
  let Z := fromBlocks L (0 : Matrix r u ℂ) M N
  let G := slope Z p
  obtain ⟨h₁₁, h₂₁, h₂₂⟩ := h
  change G.toBlocks₁₁ = _ at h₁₁
  change G.toBlocks₂₁ = _ at h₂₁
  change G.toBlocks₂₂ = _ at h₂₂
  have hright : (Zᴴ*G).toBlocks₁₁ = Lᴴ * G.toBlocks₁₁ + Mᴴ * G.toBlocks₂₁ := by
    rw [← fromBlocks_toBlocks G]
    simp [Z, fromBlocks_conjTranspose, fromBlocks_multiply]
  have hleft : (G*Zᴴ).toBlocks₂₂ = G.toBlocks₂₁ * Mᴴ + G.toBlocks₂₂ * Nᴴ := by
    rw [← fromBlocks_toBlocks G]
    simp [Z, fromBlocks_conjTranspose, fromBlocks_multiply]
  obtain ⟨hR, hL⟩ := triangle_corner_dominance L M N hp hp'
  change (Lᴴ*L)^p ≤ ((Zᴴ*Z)^p).toBlocks₁₁ at hR
  change (N*Nᴴ)^p ≤ ((Z*Zᴴ)^p).toBlocks₂₂ at hL
  rw [← (slope_grams Z hp).1] at hR
  rw [← (slope_grams Z hp).2] at hL
  change (Lᴴ*L)^p ≤ (Zᴴ*G).toBlocks₁₁ at hR
  change (N*Nᴴ)^p ≤ (G*Zᴴ).toBlocks₂₂ at hL
  rw [hright, h₁₁, h₂₁, Matrix.mul_smul, Matrix.mul_smul, (slope_grams L hp).1,
    (slope_grams M hp).1] at hR
  rw [hleft, h₂₁, h₂₂, Matrix.smul_mul, Matrix.smul_mul, (slope_grams M hp).2,
    (slope_grams N hp).2, add_comm] at hL
  exact ⟨move_weight hR, move_weight hL⟩

/-- The rank-sized triangle is obtained directly from the three variational
equations with subunit exterior weights. All four nonzero Gram spectra and all
four positive Schatten moments are preserved by the same compressed blocks. -/
theorem rank_reduction_of_stationary
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) {p α β γ : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hα : α < 1) (hγ : γ < 1)
    (h : StationaryBlocks L M N p α β γ) :
    ∃ L' M' N' : Matrix (Fin M.rank) (Fin M.rank) ℂ,
      RankReduction.triangleSpectra L M N = RankReduction.triangleSpectra L' M' N' ∧
      ∀ v : ℝ, v ≠ 0 → RankReduction.triangleTracePowers v L M N =
        RankReduction.triangleTracePowers v L' M' N' := by
  obtain ⟨hL, hN⟩ := weighted_bounds_of_stationary L M N hp hp' h
  exact RankReduction.exists_square_triangle_of_weighted_gram_rpow L M N
    (sub_pos.mpr hα) (sub_pos.mpr hγ) hp.ne' hL hN

end Renyi.VariationalKernel
