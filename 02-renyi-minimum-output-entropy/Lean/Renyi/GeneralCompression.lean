import Renyi.HalfOrder
import Renyi.CoefficientMoments

/-! Pointwise Schatten norm compression for the three actual coefficient
blocks of one branch implies the requisite channel power-sum comparison.
The two directions reflect the maximum above one and the minimum below one. -/

namespace Renyi.GeneralCompression
open Matrix RenyiChannels RenyiAntinorm Renyi.PureOutput Renyi.HalfOrder
open Renyi.ScalarTriangle Renyi.CoefficientMoments
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator

noncomputable def gramMass {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r]
    (p : ℝ) (B : Matrix r c ℂ) : ℝ := trPower p (B * Bᴴ)

/-- The Schatten norm at order 2p when 2p≥1, and its usual spectral
expression for all positive 2p. -/
noncomputable def gramNorm {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r]
    (p : ℝ) (B : Matrix r c ℂ) : ℝ := (gramMass p B) ^ (2*p)⁻¹

noncomputable def normTriangle {r s t u : Type*} [Fintype r] [Fintype s]
    [Fintype t] [Fintype u] [DecidableEq r] [DecidableEq s]
    (p : ℝ) (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : Mat :=
  triangle (gramNorm p L) (gramNorm p M) (gramNorm p N)

/-- The forward compression hypothesis as an inequality for the given three
matrices. The hypothesis may be supplied only on the shapes of interest. -/
def UpperCompressionAt {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] (p : ℝ)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : Prop :=
  gramNorm p (fromBlocks L 0 M N) ≤ gramNorm p (normTriangle p L M N)

/-- Reverse compression on just the indicated matrices. -/
def LowerCompressionAt {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] (p : ℝ)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : Prop :=
  gramNorm p (normTriangle p L M N) ≤ gramNorm p (fromBlocks L 0 M N)

noncomputable def sizeTriangle {J P : Basis} (D : Channel J P) (u v w : J.ι → ℂ) : Mat :=
  triangle (coefficientSize (coefficient D u)) (coefficientSize (coefficient D v))
    (coefficientSize (coefficient D w))

theorem gramMass_nonneg {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r]
    (p : ℝ) (B : Matrix r c ℂ) : 0 ≤ gramMass p B := trPower_nonneg _ _

theorem gramNorm_nonneg {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r]
    (p : ℝ) (B : Matrix r c ℂ) : 0 ≤ gramNorm p B :=
  Real.rpow_nonneg (gramMass_nonneg _ _) _

/-- Right-Gram eigenvalues in the scalar API and left-Gram matrix powers in
the rectangular API give precisely the same spectral norm. -/
theorem gramNorm_scalar {p : ℝ} (hp : 0 < p) (T : Mat) :
    gramNorm p T = schatten (2*p) T := by
  unfold gramNorm gramMass
  rw [scalar_moment_eq_schatten_pow hp T, Real.rpow_rpow_inv _ (mul_pos (by norm_num) hp).ne']
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg
    ((posSemidef_conjTranspose_mul_self T).eigenvalues_nonneg i) _) _

private theorem scaled_root {p k s : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hs : 0 ≤ s) :
    (k * s^(2*p)) ^ (2*p)⁻¹ = k ^ (2*p)⁻¹ * s := by
  rw [Real.mul_rpow hk (Real.rpow_nonneg hs _), Real.rpow_rpow_inv hs (mul_pos (by norm_num) hp).ne']

/-- Scalar compression bound independent of any matrix compression theorem.
This step compares only two scalar triangles, after the individual Kraus
coefficient estimates have been applied. -/
theorem coefficient_scalar_upper {J P : Basis} {p : ℝ} (hp : 1 < p)
    (D : Channel J P) (u v w : J.ι → ℂ) :
    gramMass p (normTriangle p (coefficient D u) (coefficient D v) (coefficient D w)) ≤
      maxMoment p D * gramMass p (sizeTriangle D u v w) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 0 < 2*p := mul_pos (by norm_num) hp0
  have hk := (maxMoment_pos hp D).le
  let a := maxMoment p D ^ (2*p)⁻¹
  have ha : 0 ≤ a := Real.rpow_nonneg hk _
  have each (x : J.ι → ℂ) : gramNorm p (coefficient D x) ≤ a * coefficientSize (coefficient D x) := by
    have h := Real.rpow_le_rpow (gramMass_nonneg p (coefficient D x))
      (coefficient_moment_upper D hp x) (inv_nonneg.mpr hq.le)
    exact h.trans_eq (scaled_root hp0 hk (Real.sqrt_nonneg _))
  have h := schatten_triangle_mono hq (gramNorm_nonneg _ _) (gramNorm_nonneg _ _)
    (gramNorm_nonneg _ _) (each u) (each v) (each w)
  rw [scalar_triangle_homogeneous hq ha] at h
  change schatten (2*p) (normTriangle p (coefficient D u) (coefficient D v) (coefficient D w)) ≤
    a * schatten (2*p) (sizeTriangle D u v w) at h
  rw [← gramNorm_scalar hp0, ← gramNorm_scalar hp0] at h
  change _ ^ (2*p)⁻¹ ≤ (maxMoment p D) ^ (2*p)⁻¹ * (gramMass p (sizeTriangle D u v w)) ^ (2*p)⁻¹ at h
  rw [← Real.mul_rpow hk (gramMass_nonneg _ _)] at h
  exact (Real.rpow_le_rpow_iff (gramMass_nonneg _ _)
    (mul_nonneg hk (gramMass_nonneg _ _)) (inv_pos.mpr hq)).mp h

/-- A multiplicative defect in the matrix power sum is carried through
unchanged to the normalized scalar coefficient bound. -/
theorem coefficient_branch_upper_defect {J P : Basis} {p : ℝ} (hp : 1 < p)
    (D : Channel J P) (u v w : J.ι → ℂ) (k : ℝ) (hk : 0 ≤ k)
    (hcompress : gramMass p (coefficientTriangle D u v w) ≤ k *
      gramMass p (normTriangle p (coefficient D u) (coefficient D v) (coefficient D w))) :
    gramMass p (coefficientTriangle D u v w) ≤
      k * (maxMoment p D * gramMass p (sizeTriangle D u v w)) :=
  hcompress.trans (mul_le_mul_of_nonneg_left (coefficient_scalar_upper hp D u v w) hk)

/-- Above one, every normalized branch satisfying the indicated direct
matrix inequality has the forward moment bound. The conclusion also holds
for unnormalized and zero coefficient blocks. -/
theorem coefficient_branch_upper {J P : Basis} {p : ℝ} (hp : 1 < p)
    (D : Channel J P) (u v w : J.ι → ℂ)
    (hcompress : UpperCompressionAt p (coefficient D u) (coefficient D v) (coefficient D w)) :
    gramMass p (coefficientTriangle D u v w) ≤ maxMoment p D * gramMass p (sizeTriangle D u v w) := by
  have hp0 := zero_lt_one.trans hp
  have hq : 0 < 2*p := mul_pos (by norm_num) hp0
  apply le_trans _ (coefficient_scalar_upper hp D u v w)
  exact (Real.rpow_le_rpow_iff (gramMass_nonneg _ _) (gramMass_nonneg _ _) (inv_pos.mpr hq)).mp hcompress

/-- Below one the identical scalar-triangle comparison runs in reverse.
Only the local reverse matrix inequality is assumed. -/
theorem coefficient_branch_lower {J P : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (D : Channel J P) (u v w : J.ι → ℂ)
    (hcompress : LowerCompressionAt p (coefficient D u) (coefficient D v) (coefficient D w)) :
    minMoment p D * gramMass p (sizeTriangle D u v w) ≤ gramMass p (coefficientTriangle D u v w) := by
  have hq : 0 < 2*p := mul_pos (by norm_num) hp
  have hk : 0 ≤ minMoment p D := zero_le_one.trans (minMoment_ge_one hp' D)
  let a := minMoment p D ^ (2*p)⁻¹
  have ha : 0 ≤ a := Real.rpow_nonneg hk _
  have each (x : J.ι → ℂ) : a * coefficientSize (coefficient D x) ≤ gramNorm p (coefficient D x) := by
    rw [show a * coefficientSize (coefficient D x) =
      (minMoment p D * coefficientSize (coefficient D x)^(2*p)) ^ (2*p)⁻¹ from
      (scaled_root hp hk (Real.sqrt_nonneg _)).symm]
    exact Real.rpow_le_rpow (mul_nonneg hk (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      (coefficient_moment_lower D hp hp' x) (inv_nonneg.mpr hq.le)
  change gramNorm p (normTriangle p _ _ _) ≤ gramNorm p (coefficientTriangle D u v w) at hcompress
  rw [gramNorm_scalar hp] at hcompress
  have h := (schatten_triangle_mono hq (mul_nonneg ha (Real.sqrt_nonneg _))
    (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg ha (Real.sqrt_nonneg _))
    (each u) (each v) (each w)).trans hcompress
  rw [scalar_triangle_homogeneous hq ha] at h
  change a * schatten (2*p) (sizeTriangle D u v w) ≤ gramNorm p (coefficientTriangle D u v w) at h
  rw [← gramNorm_scalar hp] at h
  change (minMoment p D) ^ (2*p)⁻¹ * (gramMass p (sizeTriangle D u v w)) ^ (2*p)⁻¹ ≤ _ ^ (2*p)⁻¹ at h
  rw [← Real.mul_rpow hk (gramMass_nonneg _ _)] at h
  exact (Real.rpow_le_rpow_iff (mul_nonneg hk (gramMass_nonneg _ _))
    (gramMass_nonneg _ _) (inv_pos.mpr hq)).mp h

end Renyi.GeneralCompression
