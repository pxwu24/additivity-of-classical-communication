import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# Integral and sign estimates for the triangular compression proof

The two marginal identities give a Schur estimate on arbitrary product measure
spaces. In the signed case, pairing opposite coordinates converts the logarithmic
kernel into a nonnegative matrix kernel. The signs depend on an Euler product
comparison on the positive half-line.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology Real

namespace Renyi.KernelContraction
section Schur

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

private theorem marginal_square
    (K : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) (u : X → ℂ)
    (meas : Measurable (fun p : X × Y => K p.1 p.2))
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u)
    (hk : ∀ x y, 0 ≤ K x y) (pf : ∀ x, 0 < f x) (pg : ∀ y, 0 < g y)
    (row : ∀ x, (∫ y, K x y * g y ∂ν) = f x)
    (iu : Integrable (fun x => ‖u x‖ ^ 2) μ) :
    Integrable (fun p : X × Y => K p.1 p.2 * g p.2 * (‖u p.1‖ ^ 2 / f p.1)) (μ.prod ν) ∧
      (∫ p, K p.1 p.2 * g p.2 * (‖u p.1‖ ^ 2 / f p.1) ∂μ.prod ν) =
        ∫ x, ‖u x‖ ^ 2 ∂μ := by
  let A (p : X × Y) := K p.1 p.2 * g p.2 * (‖u p.1‖ ^ 2 / f p.1)
  have hA (x : X) : (∫ y, A (x, y) ∂ν) = ‖u x‖ ^ 2 := by
    dsimp only [A]
    rw [integral_mul_const, row, mul_div_cancel₀ _ (pf x).ne']
  have hint : Integrable A (μ.prod ν) := by
    have hma : Measurable A :=
      (meas.mul (hg.comp measurable_snd)).mul
        (((hu.comp measurable_fst).norm.pow_const 2).div (hf.comp measurable_fst))
    refine (integrable_prod_iff hma.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      have ir : Integrable (fun y => K x y * g y) ν := by
        by_contra h
        exact (pf x).ne' ((row x).symm.trans (integral_undef h))
      exact ir.mul_const (‖u x‖ ^ 2 / f x)
    · refine iu.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← hA x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hk x y) (pg y).le)
        (div_nonneg (sq_nonneg _) (pf x).le))).symm
  refine ⟨hint, ?_⟩
  change (∫ p, A p ∂μ.prod ν) = _
  rw [integral_prod _ hint]
  simp_rw [hA]

private theorem schur_scalar {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * x * y ≤ b * (x ^ 2 / a) + a * (y ^ 2 / b) := by
  field_simp
  nlinarith [sq_nonneg (b * x - a * y)]

/-- The Schur estimate in the bilinear form required for block kernel positivity.
The two marginal equations fix the norm bound at one. -/
theorem schur_pairing
    (K : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) (u : X → ℂ) (v : Y → ℂ)
    (meas : Measurable (fun p : X × Y => K p.1 p.2))
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v)
    (hk : ∀ x y, 0 ≤ K x y) (pf : ∀ x, 0 < f x) (pg : ∀ y, 0 < g y)
    (row : ∀ x, (∫ y, K x y * g y ∂ν) = f x)
    (col : ∀ y, (∫ x, K x y * f x ∂μ) = g y)
    (iu : Integrable (fun x => ‖u x‖ ^ 2) μ)
    (iv : Integrable (fun y => ‖v y‖ ^ 2) ν) :
    2 * ‖∫ p, (K p.1 p.2 : ℂ) * star (u p.1) * v p.2 ∂μ.prod ν‖ ≤
      (∫ x, ‖u x‖ ^ 2 ∂μ) + (∫ y, ‖v y‖ ^ 2 ∂ν) := by
  obtain ⟨ia, ea⟩ := marginal_square K f g u meas hf hg hu hk pf pg row iu
  obtain ⟨ib, eb⟩ := marginal_square (fun y x => K x y) g f v
    (meas.comp measurable_swap) hg hf hv (fun y x => hk x y) pg pf col iv
  let h (p : X × Y) := (K p.1 p.2 : ℂ) * star (u p.1) * v p.2
  let A (p : X × Y) := K p.1 p.2 * g p.2 * (‖u p.1‖ ^ 2 / f p.1)
  let B (p : X × Y) := K p.1 p.2 * f p.1 * (‖v p.2‖ ^ 2 / g p.2)
  have iab : Integrable (fun p => A p + B p) (μ.prod ν) := ia.add ib.swap
  have bd (p : X × Y) : 2 * ‖h p‖ ≤ A p + B p := by
    rcases p with ⟨x,y⟩
    simp only [h, A, B, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hk x y)]
    convert mul_le_mul_of_nonneg_left (schur_scalar (x:=‖u x‖) (y:=‖v y‖) (pf x) (pg y))
      (hk x y) using 1 <;> ring
  have hm : Measurable h :=
    ((Complex.measurable_ofReal.comp meas).mul (continuous_star.measurable.comp (hu.comp measurable_fst))).mul
      (hv.comp measurable_snd)
  have ih : Integrable h (μ.prod ν) :=
    iab.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p =>
      (show ‖h p‖ ≤ 2 * ‖h p‖ by linarith [norm_nonneg (h p)]).trans (bd p))
  have eb' : (∫ p, B p ∂μ.prod ν) = ∫ y, ‖v y‖ ^ 2 ∂ν :=
    (integral_prod_swap (fun p : Y × X => K p.2 p.1 * f p.2 * (‖v p.1‖ ^ 2 / g p.1))).trans eb
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm h) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← integral_const_mul, ← ea, ← eb']
  have ia' : Integrable A (μ.prod ν) := ia
  have ib' : Integrable B (μ.prod ν) := ib.swap
  rw [← integral_add ia' ib']
  exact integral_mono (ih.norm.const_mul 2) iab bd

end Schur

section Euler

open Real

private def factor (a x : ℝ) := 1 + (x / a) ^ 2

private theorem factor_pos (a x : ℝ) : 0 < factor a x := by
  unfold factor
  positivity

private def sineProd (x : ℝ) (n : ℕ) :=
  ∏ j ∈ Finset.range n, factor ((j : ℝ) + 1) x

private theorem sineProd_pos (x : ℝ) (n : ℕ) : 0 < sineProd x n :=
  Finset.prod_pos fun _ _ => factor_pos _ _

private theorem sineProd_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (sineProd x) atTop (𝓝 (sinh (π * x) / (π * x))) := by
  have e := (Complex.continuous_im.tendsto _).comp
    (Complex.tendsto_euler_sin_prod ((x : ℂ) * Complex.I))
  have step (j : ℕ) : 1 - ((x : ℂ) * Complex.I)^2 / ((j:ℂ)+1)^2 =
      (factor ((j:ℝ)+1) x : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    unfold factor
    push_cast
    rw [div_pow]
    ring
  simp only [Function.comp_def, step, ← Complex.ofReal_prod,
    ← mul_assoc (π:ℂ) (x:ℂ) Complex.I, ← Complex.ofReal_mul,
    Complex.sin_mul_I, ← Complex.ofReal_sinh, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, add_zero, zero_add, sub_zero] at e
  unfold sineProd
  simpa only [mul_div_cancel_left₀ _ (mul_pos pi_pos hx).ne'] using
    (e.div_const (π*x))

private def shifted (d x : ℝ) (n : ℕ) :=
  (1 + x^2) * ∏ j ∈ Finset.range n,
    (factor ((j:ℝ)+1-d) (d*x) * factor ((j:ℝ)+1+d) (d*x))

private theorem shifted_pos (d x : ℝ) (n : ℕ) : 0 < shifted d x n :=
  mul_pos (by positivity) (Finset.prod_pos fun _ _ => mul_pos (factor_pos _ _) (factor_pos _ _))

private theorem normSq_sine (a b : ℝ) :
    Complex.normSq (Complex.sin ((a:ℂ) + (b:ℂ) * Complex.I)) =
      sin a ^ 2 + sinh b ^ 2 := by
  rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination sin a ^ 2 * (cosh_sq_sub_sinh_sq b) +
    sinh b ^ 2 * (sin_sq_add_cos_sq a)

private theorem normSq_factor {k d : ℝ} (x : ℝ) (hd : 0 < d) (hk : d < k) :
    Complex.normSq (1 - ((d:ℂ) + (↑(d*x):ℂ) * Complex.I) ^ 2 / (k:ℂ)^2) =
      (1 - d^2 / k^2)^2 * (factor (k-d) (d*x) * factor (k+d) (d*x)) := by
  have hp : 0 < k := lt_trans hd hk
  rw [← div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp.ne')), ← sub_div,
    Complex.normSq_div]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  unfold factor
  have hkd := sub_pos.mpr hk
  field_simp
  ring

private theorem shifted_tendsto {d : ℝ} (x : ℝ) (hd : 0 < d) (hd' : d < 1) :
    Tendsto (shifted d x) atTop
      (𝓝 ((sin (π*d)^2 + sinh (π*(d*x))^2) / sin (π*d)^2)) := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hd)
    (by simpa using mul_lt_mul_of_pos_left hd' pi_pos)
  have c := (Complex.continuous_normSq.tendsto _).comp
    (Complex.tendsto_euler_sin_prod ((d:ℂ) + (↑(d*x):ℂ) * Complex.I))
  have r := (Real.tendsto_euler_sin_prod d).pow 2
  have eqc : (π:ℂ) * ((d:ℂ) + (↑(d*x):ℂ) * Complex.I) =
      (↑(π*d):ℂ) + (↑(π*(d*x)):ℂ) * Complex.I := by push_cast; ring
  have init : Complex.normSq (↑(π*d) + (↑(π*(d*x)):ℂ) * Complex.I) =
      (π*d)^2 * (1+x^2) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp only [Function.comp_def, eqc, normSq_sine, Complex.normSq_mul, init,
    map_prod] at c
  apply (c.div r (pow_ne_zero 2 hs.ne')).congr'
  refine Filter.Eventually.of_forall fun n => ?_
  have hlt (j : ℕ) : d < (j:ℝ)+1 := by
    have : 0 ≤ (j:ℝ) := by positivity
    linarith
  have step (j : ℕ) :
      Complex.normSq (1 - ((d:ℂ) + (↑(d*x):ℂ) * Complex.I)^2 / ((j:ℂ)+1)^2) =
        (1 - d^2 / ((j:ℝ)+1)^2)^2 *
        (factor ((j:ℝ)+1-d) (d*x) * factor ((j:ℝ)+1+d) (d*x)) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
      normSq_factor x hd (hlt j)
  have nn : 0 < ∏ j ∈ Finset.range n, (1 - d^2 / ((j:ℝ)+1)^2) := by
    refine Finset.prod_pos fun j _ => sub_pos.mpr ?_
    exact (div_lt_one (by positivity : 0 < ((j:ℝ)+1)^2)).mpr
      (pow_lt_pow_left₀ (hlt j) hd.le (by norm_num))
  simp only [Pi.div_apply, step, Finset.prod_mul_distrib, Finset.prod_pow, shifted]
  rw [div_eq_iff (pow_ne_zero 2 (mul_pos (mul_pos pi_pos hd) nn).ne')]
  ring

private def ratio (d x : ℝ) (n : ℕ) :=
  sineProd x (2*n+1) * sineProd (2*(d*x)) (2*n) /
    (sineProd (d*x) n ^ 2 * shifted d x n)

private theorem ratio_pos (d x : ℝ) (n : ℕ) : 0 < ratio d x n :=
  div_pos (mul_pos (sineProd_pos _ _) (sineProd_pos _ _))
    (mul_pos (pow_pos (sineProd_pos _ _) _) (shifted_pos _ _ _))

private theorem step_prod (x : ℝ) (n : ℕ) :
    sineProd x (n+1) = sineProd x n * factor ((n:ℝ)+1) x :=
  Finset.prod_range_succ _ _

private theorem ratio_succ (d x : ℝ) (n : ℕ) :
    ratio d x (n+1) = ratio d x n *
      (factor (2*((n:ℝ)+1)-1) (2*(d*x)) / factor ((n:ℝ)+1-d) (d*x)) *
      (factor (2*((n:ℝ)+1)) x / factor ((n:ℝ)+1) (d*x)) *
      (factor (2*((n:ℝ)+1)+1) x / factor ((n:ℝ)+1+d) (d*x)) := by
  have h1 : sineProd x (2*(n+1)+1) =
      sineProd x (2*n+1) * factor (2*((n:ℝ)+1)) x * factor (2*((n:ℝ)+1)+1) x := by
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega, step_prod x (2*n+1+1), step_prod x (2*n+1)]
    push_cast
    ring_nf
  have h2 : sineProd (2*(d*x)) (2*(n+1)) =
      sineProd (2*(d*x)) (2*n) * factor (2*((n:ℝ)+1)-1) (2*(d*x)) *
        factor ((n:ℝ)+1) (d*x) := by
    rw [show 2*(n+1)=2*n+1+1 by omega, step_prod _ (2*n+1), step_prod _ (2*n)]
    push_cast
    rw [show 2*(n:ℝ)+1=2*((n:ℝ)+1)-1 by ring, show 2*((n:ℝ)+1)-1+1=2*((n:ℝ)+1) by ring]
    unfold factor
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  have h3 : shifted d x (n+1) = shifted d x n *
      (factor ((n:ℝ)+1-d) (d*x) * factor ((n:ℝ)+1+d) (d*x)) := by
    unfold shifted
    rw [Finset.prod_range_succ, mul_assoc]
  unfold ratio
  rw [h1, h2, h3, step_prod _ n]
  have h0 := factor_pos ((n:ℝ)+1) (d*x)
  have h4 := factor_pos ((n:ℝ)+1-d) (d*x)
  have h5 := factor_pos ((n:ℝ)+1+d) (d*x)
  have h6 := sineProd_pos (d*x) n
  have h7 := shifted_pos d x n
  field_simp

private theorem factor_ratio {a b c e x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (_hc : 0 ≤ c) (he : 0 ≤ e) (hle : e * a ≤ c * b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    factor a (c*x) / factor b (e*x) ≤ factor a (c*y) / factor b (e*y) := by
  rw [div_le_div_iff₀ (factor_pos _ _) (factor_pos _ _)]
  have hp := pow_le_pow_left₀ (mul_nonneg he ha.le) hle 2
  have hp' := pow_le_pow_left₀ hx hxy 2
  unfold factor
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp')]

private theorem ratio_mono {x y d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) : ratio d x n ≤ ratio d y n := by
  induction n with
  | zero =>
    simp [ratio, sineProd, shifted, factor]
    rw [div_self (by positivity : 1 + x ^ 2 ≠ 0), div_self (by positivity : 1 + y ^ 2 ≠ 0)]
  | succ n ih =>
    have hn : (1:ℝ) ≤ (n:ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have h := mul_le_mul_of_nonneg_right hd' (show 0 ≤ (n:ℝ)+1 by positivity)
    have h1 := factor_ratio (a:=2*((n:ℝ)+1)-1) (b:=(n:ℝ)+1-d) (c:=2*d) (e:=d)
      (by linarith) (by linarith) (by positivity) hd.le
      (by nlinarith [mul_le_mul_of_nonneg_left hd' hd.le]) hx hxy
    have h2 := factor_ratio (a:=2*((n:ℝ)+1)) (b:=(n:ℝ)+1) (c:=1) (e:=d)
      (by positivity) (by positivity) zero_le_one hd.le (by linarith) hx hxy
    have h3 := factor_ratio (a:=2*((n:ℝ)+1)+1) (b:=(n:ℝ)+1+d) (c:=1) (e:=d)
      (by positivity) (by positivity) zero_le_one hd.le (by linarith) hx hxy
    simp only [mul_assoc] at h1
    simp only [one_mul] at h2 h3
    rw [ratio_succ, ratio_succ d y]
    have aux (A B X Y : ℝ) : 0 ≤ factor A X / factor B Y :=
      (div_pos (factor_pos _ _) (factor_pos _ _)).le
    exact mul_le_mul (mul_le_mul (mul_le_mul ih h1 (aux _ _ _ _) (ratio_pos _ _ _).le)
      h2 (aux _ _ _ _) (mul_nonneg (ratio_pos _ _ _).le (aux _ _ _ _)))
      h3 (aux _ _ _ _) (mul_nonneg (mul_nonneg (ratio_pos _ _ _).le (aux _ _ _ _))
        (aux _ _ _ _))

/-- The even function in the logarithmic change of variables, including its value at zero. -/
def profile (d x : ℝ) : ℝ :=
  if x = 0 then 1 / (d * sin (π*d)^2) else
    sinh x / (sinh (d*x) * (sinh (d*x)^2 + sin (π*d)^2))

private theorem sine_pos {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) : 0 < sin (π*d) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hd)
    (by simpa using mul_lt_mul_of_pos_left (show d < 1 by linarith) pi_pos)

private theorem ratio_tendsto {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (hd' : d ≤ 1/2) :
    Tendsto (ratio d x) atTop
      (𝓝 ((d * sin (π*d)^2) * (profile d (π*x) * cosh (d * (π*x))))) := by
  have hs := sine_pos hd hd'
  rcases eq_or_lt_of_le hx with rfl | hx
  · have hz : ratio d 0 = fun _ => 1 := by
      funext n
      simp [ratio, sineProd, factor, shifted]
    rw [hz, mul_zero, mul_zero, cosh_zero, mul_one]
    have hz' : profile d 0 = 1 / (d * sin (π*d)^2) := by simp [profile]
    rw [hz', mul_div_cancel₀ _ (mul_pos hd (pow_pos hs 2)).ne']
    exact tendsto_const_nhds
  have md : 0 < d*x := mul_pos hd hx
  have h1 : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have h3 := (sineProd_tendsto hx).comp h1
  have h4 := (sineProd_tendsto (show 0 < 2*(d*x) by positivity)).comp h2
  have h5 := ((sineProd_tendsto md).pow 2).mul (shifted_tendsto x hd (by linarith))
  have hsp := sinh_pos_iff.mpr (mul_pos pi_pos md)
  have denom : (sinh (π*(d*x)) / (π*(d*x)))^2 *
      ((sin (π*d)^2 + sinh (π*(d*x))^2) / sin (π*d)^2) ≠ 0 := by positivity
  have ht := (h3.mul h4).div h5 denom
  have ident : sinh (π*x) / (π*x) * (sinh (π*(2*(d*x))) / (π*(2*(d*x)))) /
      ((sinh (π*(d*x)) / (π*(d*x)))^2 *
        ((sin (π*d)^2 + sinh (π*(d*x))^2) / sin (π*d)^2)) =
      d * sin (π*d)^2 * (profile d (π*x) * cosh (d * (π*x))) := by
    unfold profile
    split
    · exact False.elim ((mul_pos pi_pos hx).ne' ‹π * x = 0›)
    rw [show d*(π*x)=π*(d*x) by ring,
      show π*(2*(d*x))=2*(π*(d*x)) by ring, sinh_two_mul, add_comm (sin (π*d)^2)]
    field_simp
  rw [← ident]
  exact ht

/-- Euler's sine product, grouped into three factors per index, proves the
monotonicity needed to handle the signed kernel. -/
theorem profile_cosh_mono {d x y : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    profile d x * cosh (d*x) ≤ profile d y * cosh (d*y) := by
  have h1 := div_nonneg hx pi_pos.le
  have h2 := div_le_div_of_nonneg_right hxy pi_pos.le
  have h := le_of_tendsto_of_tendsto' (ratio_tendsto h1 hd hd')
    (ratio_tendsto (h1.trans h2) hd hd') (ratio_mono hd hd' h1 h2)
  rw [mul_div_cancel₀ _ pi_pos.ne', mul_div_cancel₀ _ pi_pos.ne'] at h
  exact (mul_le_mul_iff_right₀ (mul_pos hd (pow_pos (sine_pos hd hd') 2))).mp h

private theorem profile_abs (d x : ℝ) : profile d |x| = profile d x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp [profile, sinh_neg]

private theorem profile_nonneg {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ profile d x := by
  rw [← profile_abs]
  unfold profile
  split
  · positivity
  · exact div_nonneg (sinh_nonneg_iff.mpr (abs_nonneg _))
      (mul_nonneg (sinh_nonneg_iff.mpr (mul_nonneg hd.le (abs_nonneg _)))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private theorem cosh_sign {d l m W C : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (hl : |m| ≤ l) (hw : |C| ≤ W) :
    let X := cosh (d*l)
    let Y := cosh (d*m)
    let A := profile d l * (W*X-C*Y)
    let B := profile d m * (W*Y-C*X)
    |B| * Y ≤ A * X ∧ 0 ≤ A := by
  intro X Y A B
  have hml : |d*m| ≤ d*l := by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hl hd.le
  have hxy : Y ≤ X := cosh_le_cosh.mpr (hml.trans (le_abs_self _))
  have hx : 0 < X := cosh_pos _
  have hy : 0 < Y := cosh_pos _
  have wc := abs_le.mp hw
  have hg : |W*Y-C*X| ≤ W*X-C*Y := by
    rw [abs_le]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr wc.2) (add_pos hx hy).le]
    · nlinarith only [mul_nonneg (show 0 ≤ W+C by linarith [wc.1]) (sub_nonneg.mpr hxy)]
  have p := profile_cosh_mono hd hd' (abs_nonneg _) hl
  rw [profile_abs, ← abs_of_pos hd, ← abs_mul, Real.cosh_abs, abs_of_pos hd] at p
  have hf := profile_nonneg hd m
  have hg' := (abs_nonneg _).trans hg
  refine ⟨?_, mul_nonneg (profile_nonneg hd l) hg'⟩
  dsimp only [B, A]
  rw [abs_mul, abs_of_nonneg hf, mul_right_comm _ |W*Y-C*X|, mul_right_comm _ (W*X-C*Y)]
  exact mul_le_mul p hg (abs_nonneg _) (mul_nonneg (profile_nonneg hd _) hx.le)

private theorem sinh_sign {L M A B : ℝ} (hm : |M| ≤ L)
    (hc : |B| * cosh M ≤ A * cosh L) (ha : 0 ≤ A) :
    |B * sinh M| ≤ A * sinh L := by
  rw [abs_mul, abs_sinh]
  apply (mul_le_mul_iff_left₀ (cosh_pos M)).mp
  have hh := sinh_nonneg_iff.mpr (sub_nonneg.mpr hm)
  rw [sinh_sub, cosh_abs] at hh
  calc
    _ = |B| * cosh M * sinh |M| := by ring
    _ ≤ A * cosh L * sinh |M| :=
      mul_le_mul_of_nonneg_right hc (sinh_nonneg_iff.mpr (abs_nonneg _))
    _ ≤ A * sinh L * cosh M := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) ha

/-- Unnormalized real Hadamard matrix. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]

/-- The two rows and columns for opposite logarithmic coordinates. -/
def reflectedPair (L M A B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A*exp L, B*exp M; B*exp (-M), A*exp (-L)]

theorem hadamard_identity (L M A B : ℝ) :
    (1/2 : ℝ) • (hadamard * reflectedPair L M A B * hadamard) =
      !![A*cosh L + B*cosh M, A*sinh L - B*sinh M;
         A*sinh L + B*sinh M, A*cosh L - B*cosh M] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, reflectedPair, cosh_eq, sinh_eq] <;>
    ring

/-- Entrywise nonnegativity of the rotated kernel in the signed regime.
The positive normalization depending on x and y does not change these signs. -/
theorem rotated_nonneg {d x y : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (lam : ℝ) :
    let l := (x+y)/2
    let m := (x-y)/2
    let W := cosh (d*lam)
    let C := cos (π*d)
    let A := profile d l * (W*cosh (d*l) - C*cosh (d*m))
    let B := profile d m * (W*cosh (d*m) - C*cosh (d*l))
    ∀ i j, 0 ≤ ((1/2:ℝ) • (hadamard * reflectedPair (d*l) (d*m) A B * hadamard)) i j := by
  intro l m W C A B i j
  rw [hadamard_identity]
  have hm : |m| ≤ l := by dsimp only [m, l]; rw [abs_le]; constructor <;> linarith
  have hW : |C| ≤ W := (abs_cos_le_one _).trans (one_le_cosh _)
  have hdx : |d*m| ≤ d*l := by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hm hd.le
  obtain ⟨hc, ha⟩ := cosh_sign hd hd' hm hW
  have hs := sinh_sign hdx hc ha
  have HC : |B*cosh (d*m)| ≤ A*cosh (d*l) := by
    rw [abs_mul, abs_of_pos (cosh_pos _)]
    exact hc
  have HS : |B*sinh (d*m)| ≤ A*sinh (d*l) := hs
  obtain ⟨h1, h2⟩ := abs_le.mp HC
  obtain ⟨h3, h4⟩ := abs_le.mp HS
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Positivity of both components of the transformed weight. -/
theorem weight_pos {d x : ℝ} (hd : d < 1) (hx : 0 < x) (lam : ℝ) :
    0 < √2 / √(cosh x + cosh lam) * cosh ((1-d)/2*x) ∧
    0 < √2 / √(cosh x + cosh lam) * sinh ((1-d)/2*x) := by
  have h : 0 < (1-d)/2*x := by have := sub_pos.mpr hd; positivity
  exact ⟨mul_pos (by positivity) (cosh_pos _), mul_pos (by positivity) (sinh_pos_iff.mpr h)⟩

/-- A positive logarithmic coordinate together with its even or odd component. -/
abbrev RotPoint := Set.Ioi (0 : ℝ) × Fin 2

/-- The logarithmic kernel after reflection and Hadamard conjugation. -/
def rotKernel (d lam : ℝ) (p q : RotPoint) : ℝ :=
  let x := (p.1 : ℝ)
  let y := (q.1 : ℝ)
  let l := (x+y)/2
  let m := (x-y)/2
  let W := cosh (d*lam)
  let C := cos (π*d)
  let A := profile d l * (W*cosh (d*l) - C*cosh (d*m))
  let B := profile d m * (W*cosh (d*m) - C*cosh (d*l))
  (sin (π*d)/π) / (2*√((cosh x + cosh lam)*(cosh y + cosh lam))) *
    ((1/2:ℝ) • (hadamard * reflectedPair (d*l) (d*m) A B * hadamard)) p.2 q.2

/-- The rotated eigenfunction, positive on both components. -/
def rotWeight (d lam : ℝ) (p : RotPoint) : ℝ :=
  let x := (p.1 : ℝ)
  √2 / √(cosh x + cosh lam) *
    (if p.2 = 0 then cosh ((1-d)/2*x) else sinh ((1-d)/2*x))

theorem rotKernel_nonneg {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (lam : ℝ)
    (p q : RotPoint) : 0 ≤ rotKernel d lam p q := by
  have h := rotated_nonneg (x := p.1) (y := q.1) hd hd'
    (le_of_lt p.1.property) (le_of_lt q.1.property) lam p.2 q.2
  exact mul_nonneg (div_nonneg (div_nonneg (sine_pos hd hd').le pi_pos.le) (by positivity)) h

theorem rotWeight_pos {d : ℝ} (hd : d < 1) (lam : ℝ) (p : RotPoint) :
    0 < rotWeight d lam p := by
  have h := weight_pos (x := p.1) hd p.1.property lam
  unfold rotWeight
  dsimp only
  split
  · exact h.1
  · exact h.2

/-- The analytic data needed in rotated coordinates. There is no norm
or positivity assumption on the kernel. -/
structure RotatedData (ν : Measure RotPoint) (d lam : ℝ) : Prop where
  kernel_measurable : Measurable (fun p : RotPoint × RotPoint => rotKernel d lam p.1 p.2)
  weight_measurable : Measurable (rotWeight d lam)
  row : ∀ p, (∫ q, rotKernel d lam p q * rotWeight d lam q ∂ν) = rotWeight d lam p
  col : ∀ q, (∫ p, rotKernel d lam p q * rotWeight d lam p ∂ν) = rotWeight d lam q

/-- Schur contraction for the rotated kernel, conditional only on analytic
identities in these coordinates. -/
theorem schur_rotated {ν : Measure RotPoint} [SFinite ν] {d lam : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1/2) (data : RotatedData ν d lam) (u v : RotPoint → ℂ)
    (hu : Measurable u) (hv : Measurable v)
    (iu : Integrable (fun x => ‖u x‖ ^ 2) ν)
    (iv : Integrable (fun y => ‖v y‖ ^ 2) ν) :
    2 * ‖∫ p, (rotKernel d lam p.1 p.2 : ℂ) * star (u p.1) * v p.2 ∂ν.prod ν‖ ≤
      (∫ x, ‖u x‖ ^ 2 ∂ν) + (∫ y, ‖v y‖ ^ 2 ∂ν) := by
  have pos := rotWeight_pos (d:=d) (by linarith) lam
  exact schur_pairing _ _ _ u v data.kernel_measurable data.weight_measurable
    data.weight_measurable hu hv (rotKernel_nonneg hd hd' lam) pos pos data.row data.col iu iv

theorem rotKernel_symmetric (d lam : ℝ) (p q : RotPoint) :
    rotKernel d lam p q = rotKernel d lam q p := by
  have neg (x : ℝ) : profile d (-x) = profile d x := by simp [profile, sinh_neg]
  rcases p with ⟨x,i⟩
  rcases q with ⟨y,j⟩
  unfold rotKernel
  dsimp only
  rw [add_comm (y:ℝ) (x:ℝ), show ((y:ℝ)-x)/2 = -(((x:ℝ)-y)/2) by ring,
      mul_comm (cosh (y:ℝ) + cosh lam) (cosh (x:ℝ) + cosh lam),
      neg, mul_neg, cosh_neg, hadamard_identity, hadamard_identity]
  fin_cases i <;> fin_cases j <;> simp [sinh_neg,sub_eq_add_neg]

theorem rotWeight_measurable (d lam : ℝ) : Measurable (rotWeight d lam) := by
  unfold rotWeight
  dsimp only
  refine Measurable.mul ?_ (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) ?_ ?_)
  all_goals fun_prop

private theorem profile_measurable (d : ℝ) : Measurable (profile d) := by
  unfold profile
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (by fun_prop)

private theorem select_pair {α : Type*} [MeasurableSpace α] {g : α → Fin 2}
    {f : α → Fin 2 → ℝ} (hg : Measurable g) (hf : ∀ i, Measurable (fun p => f p i)) :
    Measurable (fun p => f p (g p)) := by
  have heq : (fun p => f p (g p)) = fun p => if g p = 0 then f p 0 else f p 1 := by
    funext p
    generalize g p = i
    fin_cases i <;> simp
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun hg measurable_const) (hf 0) (hf 1)

theorem rotKernel_measurable (d lam : ℝ) :
    Measurable (fun p : RotPoint × RotPoint => rotKernel d lam p.1 p.2) := by
  refine select_pair (g := fun p : RotPoint × RotPoint => p.1.2)
    (f := fun p i => rotKernel d lam (p.1.1, i) p.2)
    (measurable_snd.comp measurable_fst) (fun i => ?_)
  refine select_pair (g := fun p : RotPoint × RotPoint => p.2.2)
    (f := fun p j => rotKernel d lam (p.1.1, i) (p.2.1,j))
    (measurable_snd.comp measurable_snd) (fun j => ?_)
  unfold rotKernel
  dsimp only
  simp_rw [hadamard_identity]
  have hp := profile_measurable d
  fin_cases i <;> fin_cases j <;> simp
  all_goals fun_prop

/-- Symmetry and measurability leave just the positive eigenfunction equation. -/
theorem RotatedData.of_row {ν : Measure RotPoint} {d lam : ℝ}
    (hrow : ∀ p, (∫ q, rotKernel d lam p q * rotWeight d lam q ∂ν) = rotWeight d lam p) :
    RotatedData ν d lam := by
  refine ⟨rotKernel_measurable d lam, rotWeight_measurable d lam, hrow, ?_⟩
  intro q
  simp_rw [rotKernel_symmetric d lam _ q]
  exact hrow q

end Euler
end Renyi.KernelContraction
