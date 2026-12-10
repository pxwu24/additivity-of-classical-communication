import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Reverse Minkowski for positive matrices at Schatten orders in (0,1].
Every power in the statement is the real matrix power from continuous
functional calculus; matrices may have a nontrivial kernel.
-/

namespace RenyiAntinorm
open Matrix
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Power sum of a positive matrix. Taking the real part expresses the
automatically real, nonnegative trace as an element of the ordered field. -/
noncomputable def trPower (p : ℝ) (A : Matrix n n ℂ) : ℝ := (A ^ p).trace.re

/-- Positive Schatten antinorm. -/
noncomputable def antinorm (p : ℝ) (A : Matrix n n ℂ) : ℝ := (trPower p A) ^ p⁻¹

omit [DecidableEq n] in
private theorem trace_mono {A B : Matrix n n ℂ} (h : A ≤ B) :
    A.trace.re ≤ B.trace.re :=
  (Complex.le_def.mp ((Matrix.tracePositiveLinearMap n ℝ ℂ).monotone h)).1

theorem trPower_nonneg (p : ℝ) (A : Matrix n n ℂ) : 0 ≤ trPower p A := by
  simpa [trPower] using trace_mono (CFC.rpow_nonneg (a := A) (y := p))

theorem trPower_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {A B : Matrix n n ℂ} (h : A ≤ B) :
    trPower p A ≤ trPower p B := trace_mono (CFC.rpow_le_rpow ⟨hp,hp'⟩ h)

theorem trPower_smul {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : trPower p (r • A) = r ^ p * trPower p A := by
  have hpow : (r • A)^p = (r^p) • (A^p) := by
    have hc := (Real.continuous_rpow_const hp.le)
    rw [CFC.rpow_eq_cfc_real (smul_nonneg hr hA.nonneg), CFC.rpow_eq_cfc_real hA.nonneg]
    calc
      _ = cfc (fun x : ℝ => (r*x)^p) A :=
        (cfc_comp_const_mul r (fun x : ℝ => x^p) A hc.continuousOn hA.isHermitian).symm
      _ = cfc (fun x : ℝ => r^p * x^p) A :=
        cfc_congr fun x hx => Real.mul_rpow hr (spectrum_nonneg_of_nonneg hA.nonneg hx)
      _ = _ := cfc_const_mul (r^p) (fun x : ℝ => x^p) A hc.continuousOn
  simp [trPower, hpow, Matrix.trace_smul, Complex.real_smul]

theorem trPower_concave {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s+t=1) :
    s * trPower p A + t * trPower p B ≤ trPower p (s • A + t • B) := by
  have h := (CFC.concaveOn_rpow (A := Matrix n n ℂ) ⟨hp,hp'⟩).2
    hA.nonneg hB.nonneg hs ht hst
  simpa [trPower, Matrix.trace_add, Matrix.trace_smul, Complex.real_smul] using trace_mono h

/-- Reverse Minkowski on arbitrary positive semidefinite matrices, including
zero and singular summands. It also covers p=1. -/
theorem antinorm_add {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    antinorm p A + antinorm p B ≤ antinorm p (A+B) := by
  let a := antinorm p A
  let b := antinorm p B
  have ha : 0 ≤ a := Real.rpow_nonneg (trPower_nonneg _ _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (trPower_nonneg _ _) _
  have hm {X Y : Matrix n n ℂ} (h : X ≤ Y) : antinorm p X ≤ antinorm p Y :=
    Real.rpow_le_rpow (trPower_nonneg _ _) (trPower_mono hp.le hp' h) (inv_nonneg.mpr hp.le)
  rcases ha.eq_or_lt with ha | ha
  · change a+b ≤ _
    rw [← ha, zero_add]
    exact hm (le_add_of_nonneg_left hA.nonneg)
  rcases hb.eq_or_lt with hb | hb
  · change a+b ≤ _
    rw [← hb, add_zero]
    exact hm (le_add_of_nonneg_right hB.nonneg)
  have hab : 0 < a+b := add_pos ha hb
  have normalize {X : Matrix n n ℂ} {u : ℝ} (hX : X.PosSemidef)
      (hu : 0 < u) (he : u = antinorm p X) : trPower p (u⁻¹ • X) = 1 := by
    have hu' : u ^ p = trPower p X := he ▸ Real.rpow_inv_rpow (trPower_nonneg _ _) hp.ne'
    rw [trPower_smul hp (inv_nonneg.mpr hu.le) hX, Real.inv_rpow hu.le, ← hu',
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hu _).ne']
  have hs : a / (a+b) + b/(a+b) = 1 := by rw [← add_div, div_self hab.ne']
  have H := trPower_concave hp.le hp'
    (smul_nonneg (inv_nonneg.mpr ha.le) hA.nonneg).posSemidef
    (smul_nonneg (inv_nonneg.mpr hb.le) hB.nonneg).posSemidef
    (div_nonneg ha.le hab.le) (div_nonneg hb.le hab.le) hs
  rw [normalize hA ha rfl, normalize hB hb rfl, mul_one, mul_one, hs] at H
  have hau : a/(a+b) * a⁻¹ = (a+b)⁻¹ := by field_simp
  have hbu : b/(a+b) * b⁻¹ = (a+b)⁻¹ := by field_simp
  rw [smul_smul, smul_smul, hau, hbu, ← smul_add,
    trPower_smul hp (inv_nonneg.mpr hab.le) (hA.add hB), Real.inv_rpow hab.le, ← div_eq_inv_mul] at H
  have H' : (a+b)^p ≤ trPower p (A+B) := by
    simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hab p)).mp H
  change a+b ≤ (trPower p (A+B)) ^ p⁻¹
  calc
    a+b = ((a+b)^p)^p⁻¹ := (Real.rpow_rpow_inv hab.le hp.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hab.le _) H' (inv_nonneg.mpr hp.le)


/-- Spectral identification with the power sum used to define finite-order
Rényi entropy and Schatten norms. Every eigenvalue appears with multiplicity. -/
theorem trPower_eq_sum_eigenvalues (p : ℝ) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    trPower p A = ∑ i, hA.isHermitian.eigenvalues i ^ p := by
  unfold trPower
  rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal, Function.comp_apply,
    Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]

/-- The horizontal and vertical coefficient matrices occurring when an outer
block of a block triangle vanishes. -/
theorem horizontal_gram {j k : Type*} [Fintype j] [Fintype k] (A : Matrix n j ℂ)
    (B : Matrix n k ℂ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    antinorm p (A * Aᴴ) + antinorm p (B * Bᴴ) ≤
      antinorm p (fromCols A B * (fromCols A B)ᴴ) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  exact antinorm_add hp hp' (posSemidef_self_mul_conjTranspose _) (posSemidef_self_mul_conjTranspose _)

theorem vertical_gram {j k : Type*} [Fintype j] [Fintype k] (A : Matrix j n ℂ)
    (B : Matrix k n ℂ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    antinorm p (Aᴴ * A) + antinorm p (Bᴴ * B) ≤
      antinorm p ((fromRows A B)ᴴ * fromRows A B) := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  exact antinorm_add hp hp' (posSemidef_conjTranspose_mul_self _) (posSemidef_conjTranspose_mul_self _)

private theorem posSemidef_blockDiag {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hX, hY, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
  simpa only [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.conjTranspose_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] using
    posSemidef_conjTranspose_mul_self (fromBlocks X 0 0 Y)

/-- The zero-middle-block case. On a block diagonal the power sum is additive. -/
theorem trPower_blockDiag {m : Type*} [Fintype m] [DecidableEq m]
    (p : ℝ) {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    trPower p (fromBlocks A 0 0 B) = trPower p A + trPower p B := by
  let hT := posSemidef_blockDiag hA hB
  rw [trPower_eq_sum_eigenvalues _ hT, trPower_eq_sum_eigenvalues _ hA,
    trPower_eq_sum_eigenvalues _ hB]
  have h := congrArg Polynomial.roots (charpoly_fromBlocks_zero₁₂ (M₁₁ := A)
    (M₂₂ := B) (M₂₁ := (0 : Matrix m n ℂ)))
  rw [Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
    hT.isHermitian.roots_charpoly_eq_eigenvalues, hA.isHermitian.roots_charpoly_eq_eigenvalues,
    hB.isHermitian.roots_charpoly_eq_eigenvalues] at h
  have hh := congrArg (fun t : Multiset ℂ => (t.map (fun z => z.re^p)).sum) h
  simpa only [Finset.sum_eq_multiset_sum, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using hh


@[simp] theorem trPower_zero {p : ℝ} (hp : p ≠ 0) : trPower p (0 : Matrix n n ℂ) = 0 := by
  have h : (0 : Matrix n n ℂ) ^ p = 0 := CFC.zero_rpow hp
  simp [trPower, h]

theorem trPower_add_lower {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (antinorm p A + antinorm p B)^p ≤ trPower p (A+B) := by
  have h := Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (trPower_nonneg p A) _)
    (Real.rpow_nonneg (trPower_nonneg p B) _)) (antinorm_add hp hp' hA hB) hp.le
  simpa only [antinorm, Real.rpow_inv_rpow (trPower_nonneg p (A+B)) hp.ne'] using h

section zeroBlock
variable {i j k l : Type*} [Fintype i] [Fintype j] [Fintype k] [Fintype l]
  [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]

omit [DecidableEq j] [DecidableEq l] in
/-- With zero upper-left block, the lower bound is the power sum of the
scalar row of compressed Schatten norms, evaluated explicitly. -/
theorem zero_left_triangle {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (M : Matrix k j ℂ) (N : Matrix k l ℂ) :
    (antinorm p (M*Mᴴ) + antinorm p (N*Nᴴ))^p ≤
      let Z := fromBlocks (0 : Matrix i j ℂ) (0 : Matrix i l ℂ) M N
      trPower p (Z * Zᴴ) := by
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.conjTranspose_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [trPower_blockDiag p Matrix.PosSemidef.zero
    ((posSemidef_self_mul_conjTranspose M).add (posSemidef_self_mul_conjTranspose N)),
    trPower_zero hp.ne', zero_add]
  exact trPower_add_lower hp hp' (posSemidef_self_mul_conjTranspose _) (posSemidef_self_mul_conjTranspose _)

omit [DecidableEq i] [DecidableEq k] in
/-- With zero lower-right block, use the right Gram matrix of the remaining
column. Its nonzero singular values give the same Schatten power sum. -/
theorem zero_right_triangle {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (L : Matrix i j ℂ) (M : Matrix k j ℂ) :
    (antinorm p (Lᴴ*L) + antinorm p (Mᴴ*M))^p ≤
      let Z := fromBlocks L (0 : Matrix i l ℂ) M (0 : Matrix k l ℂ)
      trPower p (Zᴴ * Z) := by
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.conjTranspose_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [trPower_blockDiag p
    ((posSemidef_conjTranspose_mul_self L).add (posSemidef_conjTranspose_mul_self M))
    Matrix.PosSemidef.zero, trPower_zero hp.ne', add_zero]
  exact trPower_add_lower hp hp' (posSemidef_conjTranspose_mul_self _) (posSemidef_conjTranspose_mul_self _)

omit [DecidableEq j] [DecidableEq l] in
/-- With zero middle block, the compressed power sum is attained exactly. -/
theorem zero_middle_triangle (p : ℝ) (L : Matrix i j ℂ) (N : Matrix k l ℂ) :
    let Z := fromBlocks L (0 : Matrix i l ℂ) (0 : Matrix k j ℂ) N
    trPower p (Z * Zᴴ) = trPower p (L*Lᴴ) + trPower p (N*Nᴴ) := by
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.conjTranspose_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact trPower_blockDiag p (posSemidef_self_mul_conjTranspose _) (posSemidef_self_mul_conjTranspose _)

end zeroBlock

end RenyiAntinorm
