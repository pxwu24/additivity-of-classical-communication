import Renyi.GeneralCompression
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! The scalar aggregation in Fang's triangular norm compression proof.
The first argument records the central block, and the exterior arguments
are the second and third. Zero central coordinates are allowed. -/

noncomputable section
namespace Renyi.FangAggregation
open scoped BigOperators
open Matrix

variable {ι : Type*} [Fintype ι]

/-- The weighted arithmetic mean of the coordinate ratios is bounded by
the ratio of their power norms. This form of finite Hölder also handles
coordinates with zero weight. -/
theorem ratio_mean_le {p X Y : ℝ} (hp : 1 < p) (hX : 0 < X) (hY : 0 ≤ Y)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hYmass : (∑ i, y i^p) ≤ Y^p)
    (htotal : ∑ i, (x i)^p / X^p = 1) :
    (∑ i, ((x i)^p / X^p) * (y i / x i)) ≤ Y / X := by
  have hXp := Real.rpow_pos_of_pos hX p
  have hw (i : ι) : 0 ≤ x i^p / X^p := div_nonneg (Real.rpow_nonneg (hx i) _) hXp.le
  have hr (i : ι) : 0 ≤ y i / x i := div_nonneg (hy i) (hx i)
  apply (Real.rpow_le_rpow_iff (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hr i)))
    (div_nonneg hY hX.le) (by linarith : 0 < p)).mp
  have jensen := (convexOn_rpow hp.le).map_sum_le (fun i (_ : i ∈ Finset.univ) => hw i)
    htotal (fun i (_ : i ∈ Finset.univ) => (hr i : y i / x i ∈ Set.Ici 0))
  simp only [smul_eq_mul] at jensen
  refine jensen.trans ?_
  rw [Real.div_rpow hY hX.le]
  calc
    (∑ i, (x i ^ p / X ^ p) * (y i / x i) ^ p) ≤ ∑ i, y i ^ p / X ^ p := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.div_rpow (hy i) (hx i)]
      rcases (hx i).eq_or_lt with hx0 | hpos
      · simp [← hx0, Real.zero_rpow (by linarith : p ≠ 0), div_nonneg (Real.rpow_nonneg (hy i) _) hXp.le]
      · exact (show x i ^ p / X ^ p * (y i ^ p / x i ^ p) = y i ^ p / X ^ p by
          field_simp [(Real.rpow_pos_of_pos hpos p).ne']).le
    _ ≤ Y^p / X^p := by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hYmass hXp.le

/-- Fang (28), after pinching to scalar triangles. The right-hand exterior
norm bounds may be enlarged to the original matrix norms. -/
theorem sum_gain_le {p : ℝ} (hp : 1 < p) (f : ℝ → ℝ → ℝ → ℝ)
    (hh : ∀ t x y z : ℝ, 0 < t → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      f (t*x) (t*y) (t*z) = t^p * f x y z)
    (h0 : ∀ y z : ℝ, 0 ≤ y → 0 ≤ z → f 0 y z = 0)
    (hc : ConcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0) (fun a : ℝ × ℝ => f 1 a.1 a.2))
    (hm : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ c → b ≤ d → f 1 a b ≤ f 1 c d)
    (x y z : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hXmass : (∑ i, x i ^ p) = X^p) (hYmass : (∑ i, y i^p) ≤ Y^p)
    (hZmass : (∑ i, z i^p) ≤ Z^p) : (∑ i, f (x i) (y i) (z i)) ≤ f X Y Z := by
  classical
  have hp0 : 0 < p := by linarith
  rcases hX.eq_or_lt with hzX | hposX
  · subst X
    rw [Real.zero_rpow hp0.ne'] at hXmass
    have hzero (i : ι) : x i = 0 := by
      apply (Real.rpow_eq_zero (hx i) hp0.ne').mp
      apply le_antisymm _ (Real.rpow_nonneg (hx i) _)
      rw [← hXmass]
      exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hx j) _) (Finset.mem_univ i)
    simp [hzero, h0, hy, hz, hY, hZ]
  let w (i : ι) := x i ^ p / X^p
  let v (i : ι) : ℝ × ℝ := (y i / x i, z i / x i)
  have hXp : 0 < X^p := Real.rpow_pos_of_pos hposX p
  have hwt : ∑ i, w i = 1 := by dsimp [w]; rw [← Finset.sum_div, hXmass, div_self hXp.ne']
  have hw (i : ι) : 0 ≤ w i := div_nonneg (Real.rpow_nonneg (hx i) _) hXp.le
  have hv (i : ι) : v i ∈ Set.Ici 0 ×ˢ Set.Ici 0 :=
    ⟨div_nonneg (hy i) (hx i), div_nonneg (hz i) (hx i)⟩
  have hj := hc.le_map_sum (fun i (_ : i ∈ Finset.univ) => hw i) hwt
    (fun i (_ : i ∈ Finset.univ) => hv i)
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hj
  have hmon := hm
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hv i).1))
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hv i).2))
    (ratio_mean_le hp hposX hY x y hx hy hYmass hwt)
    (ratio_mean_le hp hposX hZ x z hx hz hZmass hwt)
  have hom (s u v : ℝ) (hs : 0 < s) (hu : 0 ≤ u) (hv' : 0 ≤ v) :
      f s u v = s^p * f 1 (u/s) (v/s) := by
    simpa [mul_one, mul_div_cancel₀ _ hs.ne', mul_div_cancel_left₀ _ hs.ne'] using
      hh s 1 (u/s) (v/s) hs zero_le_one (div_nonneg hu hs.le) (div_nonneg hv' hs.le)
  calc
    (∑ i, f (x i) (y i) (z i)) = X^p * ∑ i, w i * f 1 (v i).1 (v i).2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases (hx i).eq_or_lt with hi | hi
      · simp [w,v,← hi,h0 _ _ (hy i) (hz i),Real.zero_rpow hp0.ne']
      · rw [hom _ _ _ hi (hy _) (hz _)]
        dsimp [w,v]; field_simp
    _ ≤ X^p * f 1 (Y/X) (Z/X) := mul_le_mul_of_nonneg_left (hj.trans hmon) hXp.le
    _ = f X Y Z := (hom _ _ _ hposX hY hZ).symm

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- The diagonal p-moment of a positive semidefinite matrix is bounded by
its spectral p-moment. Applied after unitary rotation, this gives the exterior
moment caps in the eigenbasis of the central block. -/
theorem sum_diag_rpow_le [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {p : ℝ} (hp : 1 ≤ p) : (∑ i, (A i i).re ^ p) ≤ RenyiAntinorm.trPower p A := by
  classical
  let U := hA.1.eigenvectorUnitary
  let w (i j : ι) := ‖U.val i j‖ ^ 2
  have hr (i : ι) : ∑ j, w i j = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℂ => (M i i).re)
      (Matrix.mem_unitaryGroup_iff.mp U.property)
    simpa [w, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow] using h
  have hc (j : ι) : ∑ i, w i j = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℂ => (M j j).re)
      (Matrix.mem_unitaryGroup_iff'.mp U.property)
    simpa [w, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow] using h
  have hd (i : ι) : (A i i).re = ∑ j, w i j * hA.1.eigenvalues j := by
    conv_lhs => rw [hA.1.spectral_theorem]
    change ((U.val * diagonal (fun j => (hA.1.eigenvalues j : ℂ)) * U.valᴴ) i i).re = _
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_right_comm]
    simp [w,U,RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [RenyiAntinorm.trPower_eq_sum_eigenvalues p hA]
  calc
    (∑ i, (A i i).re ^ p) ≤ ∑ i, ∑ j, w i j * (hA.1.eigenvalues j)^p := by
      apply Finset.sum_le_sum
      intro i _
      rw [hd]
      exact (convexOn_rpow hp).map_sum_le (fun j _ => sq_nonneg ‖U.val i j‖)
        (hr i) (fun j _ => hA.eigenvalues_nonneg j)
    _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul,hc,one_mul]

end Renyi.FangAggregation
