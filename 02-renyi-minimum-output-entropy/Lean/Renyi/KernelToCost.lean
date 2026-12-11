import Renyi.StieltjesKernel
import Renyi.KernelContraction
import Renyi.TwoCompressions

/-!
# From the analytic identities to two-compression kernel positivity

The remaining premises are collected in `Hypotheses`. In the nonnegative
density range, the two marginals yield the operator bound by Schur's test.
For the signed density range we use its exponential change of variables
and the Schur estimate on the rotated pair.
-/

open MeasureTheory
open Renyi.StieltjesKernel

namespace Renyi.KernelToCost

variable {μ : Measure HalfLine} {d z : ℝ}

/-- The two marginals of the unnormalized density. -/
structure Marginals (μ : Measure HalfLine) (d z : ℝ) : Prop where
  row : ∀ t : HalfLine,
    (∫ v : HalfLine, density d z t v / (v : ℝ) ∂μ) =
      weight d z (1-d) t / z ^ ((1-d)/2)
  col : ∀ v : HalfLine,
    (∫ t : HalfLine, density d z t v ∂μ) =
      z ^ ((1-d)/2) * weight d z (1+d) v / (v : ℝ)


/-- Exponential map into the positive half-line. -/
noncomputable def point (r : ℝ) : HalfLine :=
  ⟨Real.exp r, Real.exp_pos _⟩

/-- Multiplication by the square root of the logarithmic substitution Jacobian. -/
noncomputable def logValue (u : HalfLine → ℂ) (r : ℝ) :=
  (√(Real.exp r) : ℂ) * u (point r)

/-- Pair opposite coordinates, then take their normalized sum and difference.
The signs +1 and -1 correspond to the output and input changes of variable. -/
noncomputable def rotate (lam sign : ℝ) (u : HalfLine → ℂ)
    (p : KernelContraction.RotPoint) : ℂ :=
  let a := logValue u (lam + sign * (p.1 : ℝ))
  let b := logValue u (lam - sign * (p.1 : ℝ))
  (if p.2 = 0 then a + b else a - b) / ((√2 : ℝ) : ℂ)

private theorem pair_energy (a b : ℂ) :
    ‖(a+b) / ((√2 : ℝ) : ℂ)‖ ^ 2 + ‖(a-b) / ((√2 : ℝ) : ℂ)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_sub]
  ring

theorem rotate_energy (lam sign : ℝ) (u : HalfLine → ℂ) (t : HalfLine) :
    ‖rotate lam sign u (t, 0)‖ ^ 2 + ‖rotate lam sign u (t, 1)‖ ^ 2 =
      Real.exp (lam + sign * (t : ℝ)) * ‖u (point (lam + sign * (t : ℝ)))‖ ^ 2 +
      Real.exp (lam - sign * (t : ℝ)) * ‖u (point (lam - sign * (t : ℝ)))‖ ^ 2 := by
  simp only [rotate, ↓reduceIte, one_ne_zero]
  rw [pair_energy]
  simp only [logValue, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Real.exp_pos _).le]

/-- Change-of-variables identities for explicit exponential maps and the
two-coordinate Hadamard transform. The pairing is an equality of integrals. -/
structure RotationData (μ : Measure HalfLine) (ν : Measure KernelContraction.RotPoint)
    (d z : ℝ) : Prop where
  schur : KernelContraction.RotatedData ν d (Real.log z / 2)
  transport : ∀ a ∈ ({1, -1} : Set ℝ), ∀ u : HalfLine → ℂ, Measurable u →
    Integrable (fun x => ‖u x‖ ^ 2) μ →
    Measurable (rotate (Real.log z / 2) a u) ∧
    Integrable (fun x => ‖rotate (Real.log z / 2) a u x‖ ^ 2) ν ∧
    (∫ x, ‖rotate (Real.log z / 2) a u x‖ ^ 2 ∂ν) = (∫ t, ‖u t‖ ^ 2 ∂μ)
  pairing : ∀ u v : HalfLine → ℂ, Measurable u → Measurable v →
    Integrable (fun x => ‖u x‖ ^ 2) μ → Integrable (fun y => ‖v y‖ ^ 2) μ →
    (∫ p, (normalized d z p.1 p.2 : ℂ) * star (u p.1) * v p.2 ∂μ.prod μ) =
    ∫ p, (KernelContraction.rotKernel d (Real.log z / 2) p.1 p.2 : ℂ) *
      star (rotate (Real.log z / 2) 1 u p.1) *
      rotate (Real.log z / 2) (-1) v p.2 ∂ν.prod ν

/-- For the signed density the transported norm estimate follows from the
positive two-component kernel estimate. -/
theorem contraction_of_rotation {ν : Measure KernelContraction.RotPoint} [SFinite ν]
    (hd : 0 < d) (hd' : d ≤ 1/2) (R : RotationData μ ν d z) :
    PairingContraction μ μ (normalized d z) := by
  intro u v hu hv iu iv
  obtain ⟨mu, lu, eu⟩ := R.transport 1 (by simp) u hu iu
  obtain ⟨mv, lv, ev⟩ := R.transport (-1) (by simp) v hv iv
  have h := KernelContraction.schur_rotated hd hd' R.schur _ _ mu mv lu lv
  rw [eu, ev] at h
  rw [R.pairing u v hu hv iu iv]
  exact h

/-- Scalar analytic inputs to the matrix inequality. -/
structure Hypotheses (μ : Measure HalfLine) (d : ℝ) (A B K : ℝ → ℝ → ℝ → ℝ) : Prop where
  pos : 0 < d
  lt_one : d < 1
  repr : ∀ z : ℝ, 0 < z → StieltjesData μ d z A B K
  marg : 1/2 ≤ d → ∀ z : ℝ, 0 < z → Marginals μ d z
  signed : d < 1/2 → ∀ z : ℝ, 0 < z →
    ∃ ν : Measure KernelContraction.RotPoint, SFinite ν ∧ RotationData μ ν d z

theorem normalized_measurable (d z : ℝ) :
    Measurable (fun p : HalfLine × HalfLine => normalized d z p.1 p.2) := by
  have ht : Measurable (fun p : HalfLine × HalfLine => (p.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hv : Measurable (fun p : HalfLine × HalfLine => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have ht' := ht.pow_const d
  have hv' := hv.pow_const d
  have hratio : Measurable (fun p : HalfLine × HalfLine =>
      if (p.1 : ℝ) = (p.2 : ℝ) then (p.1 : ℝ) ^ (1-d) / d
      else ((p.1 : ℝ) - p.2) / ((p.1 : ℝ)^d - (p.2 : ℝ)^d)) := by
    apply Measurable.ite
    · exact measurableSet_eq_fun ht hv
    · exact (ht.pow_const _).div measurable_const
    · exact (ht.sub hv).div (ht'.sub hv')
  unfold normalized
  refine Measurable.div ?_ (((measurable_weight d z (1-d)).sqrt.comp measurable_fst).mul
    ((measurable_weight d z (1+d)).sqrt.comp measurable_snd))
  unfold density
  dsimp only
  refine Measurable.mul (Measurable.mul ?_ hratio) ?_
  · exact (((measurable_const.mul ht').mul hv').div
      (((measurable_const.add ht).mul (measurable_const.add ht)).mul
        ((measurable_const.add hv).mul (measurable_const.add hv))))
  · exact ((measurable_const.mul (ht'.add hv')).sub
      (measurable_const.mul ((ht'.mul hv').add measurable_const))).div
      (((ht'.sub hv').pow_const (2 : ℕ)).add
        (((measurable_const.mul ht').mul hv').mul measurable_const))

/-- Schur's test with the square-root weights of the two Gram representations. -/
theorem contraction_of_marginals [SFinite μ] (hd : 1/2 ≤ d) (hd' : d < 1)
    (hz : 0 < z) (M : Marginals μ d z) : PairingContraction μ μ (normalized d z) := by
  have hp : 0 < d := by linarith
  have hf (t : HalfLine) := Real.sqrt_pos_of_pos (weight_pos hp hd' hz t.property (1-d))
  have hg (v : HalfLine) := Real.sqrt_pos_of_pos (weight_pos hp hd' hz v.property (1+d))
  let b := (1-d)/2
  have hb := Real.rpow_pos_of_pos hz b
  let f := fun t : HalfLine => √(weight d z (1-d) t)
  let g := fun v : HalfLine => z ^ b * √(weight d z (1+d) v) / (v : ℝ)
  intro u v hu hv iu iv
  refine KernelContraction.schur_pairing (normalized d z) f g u v (normalized_measurable d z)
    (measurable_weight d z (1-d)).sqrt
    ((measurable_const.mul (measurable_weight d z (1+d)).sqrt).div measurable_subtype_coe)
    hu hv (normalized_nonneg hd hd' hz) hf
    (fun y => div_pos (mul_pos hb (hg y)) y.property) ?_ ?_ iu iv
  · intro t
    have eq (y : HalfLine) : normalized d z t y * g y =
        (z ^ b / f t) * (density d z t y / (y : ℝ)) := by
      unfold normalized g f
      have ht := hf t
      have hy := hg y
      have hy' : 0 < (y : ℝ) := y.property
      field_simp
    simp_rw [eq]
    rw [integral_const_mul, M.row]
    have ht := hf t
    have hs := Real.sq_sqrt (weight_pos hp hd' hz t.property (1-d)).le
    unfold f
    change z ^ b / _ * (_ / z ^ b) = _
    field_simp
    exact hs.symm
  · intro y
    have eq (t : HalfLine) : normalized d z t y * f t =
        density d z t y / √(weight d z (1+d) y) := by
      unfold normalized f
      have ht := hf t
      have hy := hg y
      field_simp
    simp_rw [eq]
    rw [integral_div, M.col]
    have hy := hg y
    have hy' : 0 < (y : ℝ) := y.property
    have hs := Real.sq_sqrt (weight_pos hp hd' hz y.property (1+d)).le
    unfold g
    change z ^ b * _ / _ / _ = _
    field_simp
    exact hs.symm

/-- The exact kernel premise of the two-compression estimate at all spectral ratios. -/
theorem all_kernelPSD (I J : Type*) [Fintype I] [Fintype J]
    [SFinite μ] {A B K : ℝ → ℝ → ℝ → ℝ} (H : Hypotheses μ d A B K)
    (s : I → ℝ) (u : J → ℝ) (hs : ∀ i, 0 < s i) (hu : ∀ j, 0 < u j)
    (z : ℝ) (hz : 0 < z) : TwoCompressions.KernelPSD s u A B K z := by
  have hc : PairingContraction μ μ (normalized d z) := by
    rcases lt_or_ge d (1/2) with h | h
    · obtain ⟨ν, hν, R⟩ := H.signed h z hz
      exact contraction_of_rotation H.pos h.le R
    · exact contraction_of_marginals h H.lt_one hz (H.marg h z hz)
  exact kernel_of_stieltjes H.pos H.lt_one hz s u hs hu (H.repr z hz) hc

end Renyi.KernelToCost

