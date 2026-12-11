import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Stieltjes representation and scalar kernel of triangular compression

The scalar kernel argument uses two families of real Cauchy kernels, complex
coefficients, and a possibly signed real kernel. The main implication below
has explicit integral representation and contraction hypotheses.

The boundary calculations check the algebra at the two stages of Stieltjes
inversion. They do not invoke a complex contour deformation.
-/
open MeasureTheory
open scoped ComplexConjugate

namespace Renyi.StieltjesKernel

variable {I J X Y : Type*} [Fintype I] [Fintype J]

/-- Complex linear combinations of real functions. -/
noncomputable def synth (f : I → X → ℝ) (α : I → ℂ) (x : X) : ℂ :=
  ∑ i, (f i x : ℂ) * α i

private lemma synth_pair (f : I → X → ℝ) (g : J → Y → ℝ)
    (α : I → ℂ) (β : J → ℂ) (x : X) (y : Y) :
    conj (synth f α x) * synth g β y =
      ∑ i, ∑ j, ((f i x * g j y : ℝ) : ℂ) * (conj (α i) * β j) := by
  simp only [synth, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum,
    Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma synth_sq (f : I → X → ℝ) (α : I → ℂ) (x : X) :
    ‖synth f α x‖ ^ 2 =
      ∑ i, ∑ j, (conj (α i) * α j).re * (f i x * f j x) := by
  have h := congrArg Complex.re (synth_pair f f α α x x)
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
  rw [h, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.re_ofReal_mul, mul_comm]

variable [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

private lemma gram_integrable {f : I → X → ℝ}
    (hf : ∀ i k, Integrable (fun x => f i x * f k x) μ) (α : I → ℂ) :
    Integrable (fun x => ‖synth f α x‖ ^ 2) μ := by
  simp_rw [synth_sq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (hf i k).const_mul _

/-- The diagonal parts of the scalar kernel are Gram forms. -/
theorem gram_integral {f : I → X → ℝ}
    (hf : ∀ i k, Integrable (fun x => f i x * f k x) μ) (α : I → ℂ) :
    (∫ x, ‖synth f α x‖ ^ 2 ∂μ) =
      ∑ i, ∑ k, (∫ x, f i x * f k x ∂μ) * (conj (α i) * α k).re := by
  simp_rw [synth_sq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (hf i k).const_mul _]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun k _ => (hf i k).const_mul _]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, mul_comm]

omit [MeasurableSpace X] [MeasurableSpace Y] in
private lemma synth_cross (f : I → X → ℝ) (g : J → Y → ℝ)
    (α : I → ℂ) (β : J → ℂ) (K : X → Y → ℝ) (x : X) (y : Y) :
    (K x y : ℂ) * star (synth f α x) * synth g β y =
      ∑ i, ∑ j, (conj (α i) * β j) * ((K x y * f i x * g j y : ℝ) : ℂ) := by
  rw [mul_assoc, Complex.star_def, synth_pair]
  simp only [Finset.mul_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The mixed form of a signed kernel on a product measure. -/
theorem mixed_integral {f : I → X → ℝ} {g : J → Y → ℝ} {K : X → Y → ℝ}
    (hf : ∀ i j, Integrable (fun p : X × Y => K p.1 p.2 * f i p.1 * g j p.2) (μ.prod ν))
    (α : I → ℂ) (β : J → ℂ) :
    (∫ p : X × Y, (K p.1 p.2 : ℂ) * star (synth f α p.1) *
      synth g β p.2 ∂μ.prod ν).re =
      ∑ i, ∑ j, (∫ p : X × Y, K p.1 p.2 * f i p.1 * g j p.2 ∂μ.prod ν) *
        (conj (α i) * β j).re := by
  simp_rw [synth_cross]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hf i j).ofReal.const_mul _]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => (hf i j).ofReal.const_mul _, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_complex_ofReal, Complex.mul_re]
  simp [mul_comm]

/-- Pointwise formulation of the norm bound, for real kernels that need not
be positive. The left input and right input may have complex coefficients. -/
def PairingContraction (μ : Measure X) (ν : Measure Y) (K : X → Y → ℝ) : Prop :=
  ∀ (f : X → ℂ) (g : Y → ℂ), Measurable f → Measurable g →
    Integrable (fun x => ‖f x‖ ^ 2) μ → Integrable (fun y => ‖g y‖ ^ 2) ν →
    2 * ‖∫ p : X × Y, (K p.1 p.2 : ℂ) * star (f p.1) * g p.2 ∂μ.prod ν‖ ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) + (∫ y, ‖g y‖ ^ 2 ∂ν)

private lemma synth_measurable {f : I → X → ℝ} (hf : ∀ i, Measurable (f i)) (α : I → ℂ) :
    Measurable (synth f α) := by
  unfold synth
  exact Finset.measurable_fun_sum _ fun i _ =>
    (Complex.measurable_ofReal.comp (hf i)).mul measurable_const

/-- From two Gram representations, one mixed representation and a
contractive pairing to positivity of every finite scalar block kernel. -/
theorem blockKernel_nonneg (s : I → ℝ) (u : J → ℝ)
    (A B K : ℝ → ℝ → ℝ → ℝ) (z : ℝ)
    {f : I → X → ℝ} {g : J → Y → ℝ} {k : X → Y → ℝ}
    (fm : ∀ i, Measurable (f i)) (gm : ∀ j, Measurable (g j))
    (fi : ∀ i l, Integrable (fun x => f i x * f l x) μ)
    (gi : ∀ j l, Integrable (fun y => g j y * g l y) ν)
    (ki : ∀ i j, Integrable (fun p : X × Y => k p.1 p.2 * f i p.1 * g j p.2) (μ.prod ν))
    (hA : ∀ i l, A z (s i) (s l) = ∫ x, f i x * f l x ∂μ)
    (hB : ∀ j l, B z (u j) (u l) = ∫ y, g j y * g l y ∂ν)
    (hK : ∀ i j, K z (s i) (u j) =
      ∫ p : X × Y, k p.1 p.2 * f i p.1 * g j p.2 ∂μ.prod ν)
    (hc : PairingContraction μ ν k) (α : I → ℂ) (β : J → ℂ) :
    0 ≤ (∑ i, ∑ l, A z (s i) (s l) * (conj (α i) * α l).re) +
        (∑ j, ∑ l, B z (u j) (u l) * (conj (β j) * β l).re) +
        2 * (∑ i, ∑ j, K z (s i) (u j) * (conj (α i) * β j).re) := by
  simp_rw [hA, hB, hK]
  rw [← gram_integral fi α, ← gram_integral gi β, ← mixed_integral ki α β]
  have h := hc _ _ (synth_measurable fm α) (synth_measurable gm β)
    (gram_integrable fi α) (gram_integrable gi β)
  have he := (abs_le.mp (Complex.abs_re_le_norm (∫ p : X × Y,
    (k p.1 p.2 : ℂ) * star (synth f α p.1) * synth g β p.2 ∂μ.prod ν))).1
  linarith only [h, he]

/-! ## Algebra at the upper bank of the negative axis -/

/-- The second jump after substituting `η = cos θ + i sin θ`.
Both complex products have been divided by the common unit phase. -/
theorem second_jump (θ τ ν ζ : ℝ) :
    let η : ℂ := ⟨Real.cos θ, Real.sin θ⟩;
    -(((η * ν - 1) * (η * ν - ζ)) /
        ((η * ν - η * τ) * (η * ν - conj η * τ))).im =
    ν * Real.sin θ * ((1 + ζ) * (τ + ν) - 2 * Real.cos θ * (τ * ν + ζ)) /
      ((τ - ν) * ((τ - ν)^2 + 4 * τ * ν * Real.sin θ ^ 2)) := by
  intro η
  have hη : η * conj η = 1 := by
    rw [Complex.mul_conj]
    have hn : Complex.normSq η = 1 := by
      rw [Complex.normSq_apply]
      change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = _
      simpa only [pow_two] using Real.cos_sq_add_sin_sq θ
    rw [hn, Complex.ofReal_one]
  have hη0 : η ≠ 0 := left_ne_zero_of_mul_eq_one hη
  let P := η * (ν : ℂ)^2 - (1 + (ζ : ℂ)) * ν + conj η * ζ
  let Q := ((ν : ℂ) - τ) * (η * ν - conj η * τ)
  have hn : (η * ν - 1) * (η * ν - ζ) = η * P := by
    unfold P
    calc
      _ = η * (η * (ν : ℂ)^2 - (1 + (ζ : ℂ)) * ν) + ζ := by ring
      _ = _ := by rw [mul_add, ← mul_assoc η (conj η), hη, one_mul]
  have hd : (η * ν - η * τ) * (η * ν - conj η * τ) = η * Q := by unfold Q; ring
  rw [hn, hd, mul_div_mul_left _ _ hη0, Complex.div_im, ← sub_div, neg_div', neg_sub]
  have hNorm : Complex.normSq Q = (τ - ν)^2 * ((τ - ν)^2 + 4 * τ * ν * Real.sin θ ^ 2) := by
    unfold Q
    rw [Complex.normSq_mul, ← Complex.ofReal_sub, Complex.normSq_ofReal]
    have hs : Complex.normSq (η * ν - conj η * τ) = (τ-ν)^2 + 4*τ*ν*Real.sin θ ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, zero_add]
      change (Real.cos θ * ν - Real.cos θ * τ) * (Real.cos θ * ν - Real.cos θ * τ) +
        (Real.sin θ * ν - -Real.sin θ * τ) * (Real.sin θ * ν - -Real.sin θ * τ) = _
      calc
        _ = (τ - ν)^2*(Real.cos θ ^ 2 + Real.sin θ ^ 2) + 4*τ*ν*Real.sin θ ^ 2 := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring
    rw [hs]; ring
  have hNum : P.re * Q.im - P.im * Q.re = (τ - ν) *
      (ν * Real.sin θ * ((1 + ζ) * (τ + ν) - 2 * Real.cos θ * (τ * ν + ζ))) := by
    simp only [P, Q, η, pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  rw [hNorm, hNum, pow_two, mul_assoc (τ - ν) (τ - ν)]
  by_cases h : τ - ν = 0
  · simp [h]
  · rw [mul_div_mul_left _ _ h]

/-- Stieltjes weight, with exponent `1 - d` or `1 + d`. -/
noncomputable def weight (d z e t : ℝ) :=
  (Real.sin (Real.pi * d) / Real.pi) * t ^ e / ((1 + t) * (z + t))

/-- Real double density away from the diagonal, with the continuous value
of the divided power ratio at `t = v`. -/
noncomputable def density (d z t v : ℝ) : ℝ :=
  let θ := Real.pi * d
  let τ := t ^ d
  let ν := v ^ d
  let ζ := z ^ d
  let D := fun x => (1 + x) * (z + x)
  z ^ ((1 - d) / 2) * (Real.sin θ / Real.pi)^2 * τ * ν / (D t * D v) *
    (if t = v then t ^ (1 - d) / d else (t - v) / (τ - ν)) *
    (((1 + ζ) * (τ + ν) - 2 * Real.cos θ * (τ * ν + ζ)) /
      ((τ - ν)^2 + 4 * τ * ν * Real.sin θ ^ 2))

theorem weight_pos {d z t : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hz : 0 < z) (ht : 0 < t) (e : ℝ) : 0 < weight d z e t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd)
    (by simpa using mul_lt_mul_of_pos_left hd' Real.pi_pos)
  unfold weight
  positivity

/-- The density is nonnegative in the range 1 < q ≤ 4/3. -/
theorem density_nonneg {d z t v : ℝ} (hd : 1/2 ≤ d) (hd' : d < 1)
    (hz : 0 < z) (ht : 0 < t) (hv : 0 < v) : 0 ≤ density d z t v := by
  have hp := Real.pi_pos
  have hpd : 0 < d := by linarith
  have hcos : Real.cos (Real.pi * d) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le
      (by nlinarith) (by nlinarith)
  have hsign : 0 ≤ (if t = v then t ^ (1 - d) / d else (t - v) / (t ^ d - v ^ d)) := by
    rcases lt_trichotomy t v with h|h|h
    · simp only [h.ne, ↓reduceIte]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr h.le)
        (sub_nonpos.mpr (Real.rpow_lt_rpow ht.le h hpd).le)
    · simp only [h, ↓reduceIte]; positivity
    · simp only [Ne.symm h.ne, ↓reduceIte]
      exact div_nonneg (sub_nonneg.mpr h.le)
        (sub_nonneg.mpr (Real.rpow_lt_rpow hv.le h hpd).le)
  have hg : 0 ≤ (1 + z ^ d) * (t ^ d + v ^ d) -
      2 * Real.cos (Real.pi * d) * (t ^ d * v ^ d + z ^ d) := by
    exact sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hcos)
        (by positivity)) (by positivity))
  unfold density
  dsimp only
  exact mul_nonneg (mul_nonneg (by positivity) hsign) (div_nonneg hg (by positivity))

/-! ## Direct specialization to Cauchy denominators on the positive half-line -/

/-- The positive half-line as the integration space. -/
abbrev HalfLine := Set.Ioi (0 : ℝ)

noncomputable def cauchy (d z e s : ℝ) (t : HalfLine) : ℝ :=
  Real.sqrt (weight d z e t) / (s + t)

noncomputable def normalized (d z : ℝ) (t v : HalfLine) : ℝ :=
  density d z t v / (Real.sqrt (weight d z (1 - d) t) *
    Real.sqrt (weight d z (1 + d) v))

theorem normalized_nonneg {d z : ℝ} (hd : 1/2 ≤ d) (hd' : d < 1)
    (hz : 0 < z) (t v : HalfLine) : 0 ≤ normalized d z t v :=
  div_nonneg (density_nonneg hd hd' hz t.property v.property) (by positivity)

theorem measurable_weight (d z e : ℝ) :
    Measurable (fun t : HalfLine => weight d z e t) :=
  (measurable_const.mul (measurable_subtype_coe.pow_const _)).div
    ((measurable_const.add measurable_subtype_coe).mul (measurable_const.add measurable_subtype_coe))

theorem measurable_cauchy (d z e s : ℝ) : Measurable (cauchy d z e s) :=
  (measurable_weight d z e).sqrt.div (measurable_const.add measurable_subtype_coe)

theorem cauchy_mul {d z : ℝ} (hd : 0 < d) (hd' : d < 1) (hz : 0 < z)
    (e s u : ℝ) (t : HalfLine) :
    cauchy d z e s t * cauchy d z e u t =
      weight d z e t / ((s + (t : ℝ)) * (u + (t : ℝ))) := by
  unfold cauchy
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (weight_pos hd hd' hz t.property e).le]

theorem normalized_cauchy {d z : ℝ} (hd : 0 < d) (hd' : d < 1) (hz : 0 < z)
    (s u : ℝ) (t v : HalfLine) :
    normalized d z t v * cauchy d z (1-d) s t * cauchy d z (1+d) u v =
      density d z t v / ((s + (t : ℝ)) * (u + (v : ℝ))) := by
  have hf := Real.sqrt_pos_of_pos (weight_pos hd hd' hz t.property (1-d))
  have hg := Real.sqrt_pos_of_pos (weight_pos hd hd' hz v.property (1+d))
  unfold normalized cauchy
  rw [mul_assoc, div_mul_div_comm, div_mul_div_comm, mul_comm (_ * _) (_ * _)]
  exact mul_div_mul_right _ _ (mul_pos hf hg).ne'

/-- The integral identities are explicit inputs. These carry no
positivity conclusion and apply at coincident as well as distinct nodes. -/
structure StieltjesData (μ : Measure HalfLine) (d z : ℝ)
    (A B K : ℝ → ℝ → ℝ → ℝ) : Prop where
  squareInt : ∀ e ∈ ({1 - d, 1 + d} : Set ℝ), ∀ s u : ℝ, 0 < s → 0 < u →
    Integrable (fun t : HalfLine => weight d z e t /
      ((s + (t : ℝ)) * (u + (t : ℝ)))) μ
  crossInt : ∀ s u : ℝ, 0 < s → 0 < u →
    Integrable (fun p : HalfLine × HalfLine => density d z p.1 p.2 /
      ((s + (p.1 : ℝ)) * (u + (p.2 : ℝ)))) (μ.prod μ)
  first : ∀ s u : ℝ, 0 < s → 0 < u → A z s u =
    ∫ t : HalfLine, weight d z (1-d) t / ((s + (t : ℝ)) * (u + (t : ℝ))) ∂μ
  second : ∀ s u : ℝ, 0 < s → 0 < u → B z s u =
    ∫ t : HalfLine, weight d z (1+d) t / ((s + (t : ℝ)) * (u + (t : ℝ))) ∂μ
  mixed : ∀ s u : ℝ, 0 < s → 0 < u → K z s u =
    ∫ t : HalfLine, ∫ v : HalfLine, density d z t v /
      ((s + (t : ℝ)) * (u + (v : ℝ))) ∂μ ∂μ

/-- The scalar kernel inequality for arbitrary finite lists from the
Stieltjes identities and the signed operator bound. -/
theorem kernel_of_stieltjes {μ : Measure HalfLine} [SFinite μ]
    {d z : ℝ} (hd : 0 < d) (hd' : d < 1) (hz : 0 < z)
    (s : I → ℝ) (u : J → ℝ) (hs : ∀ i, 0 < s i) (hu : ∀ j, 0 < u j)
    {A B K : ℝ → ℝ → ℝ → ℝ} (rep : StieltjesData μ d z A B K)
    (hc : PairingContraction μ μ (normalized d z)) (α : I → ℂ) (β : J → ℂ) :
    0 ≤ (∑ i, ∑ l, A z (s i) (s l) * (conj (α i) * α l).re) +
        (∑ j, ∑ l, B z (u j) (u l) * (conj (β j) * β l).re) +
        2 * (∑ i, ∑ j, K z (s i) (u j) * (conj (α i) * β j).re) := by
  refine blockKernel_nonneg s u A B K z
    (fun i => measurable_cauchy d z (1-d) (s i))
    (fun j => measurable_cauchy d z (1+d) (u j)) ?_ ?_ ?_ ?_ ?_ ?_ hc α β
  · intro i l
    simp_rw [cauchy_mul hd hd' hz]
    exact rep.squareInt _ (by simp) _ _ (hs i) (hs l)
  · intro j l
    simp_rw [cauchy_mul hd hd' hz]
    exact rep.squareInt _ (by simp) _ _ (hu j) (hu l)
  · intro i j
    simp_rw [normalized_cauchy hd hd' hz]
    exact rep.crossInt _ _ (hs i) (hu j)
  · intro i l
    simp_rw [cauchy_mul hd hd' hz]
    exact rep.first _ _ (hs i) (hs l)
  · intro j l
    simp_rw [cauchy_mul hd hd' hz]
    exact rep.second _ _ (hu j) (hu l)
  · intro i j
    simp_rw [normalized_cauchy hd hd' hz]
    rw [integral_prod _ (rep.crossInt _ _ (hs i) (hu j))]
    exact rep.mixed _ _ (hs i) (hu j)

/-- First jump, written with real parameters for the upper boundary
`η τ` and `U = u^d`. The relation `(u - 1) g = U - 1` also covers `u = 1`. -/
theorem first_jump (θ τ U u t g : ℝ) (ht : 0 < t) (hg : (u - 1) * g = U - 1) :
    let η : ℂ := ⟨Real.cos θ, Real.sin θ⟩;
    (((1 - η * τ) / ((1 + t : ℝ) : ℂ) - g) / (η * τ - U)).im =
      Real.sin θ * τ * ((u + t) * g) /
        ((1 + t) * Complex.normSq (η * τ - U)) := by
  intro η
  let R := (1 - η * τ) / ((1 + t : ℝ) : ℂ) - g
  let D := η * τ - U
  have hn : R.im * D.re - R.re * D.im =
      Real.sin θ * τ * ((u + t) * g) / (1 + t) := by
    simp only [R, D, η, Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_zero, sub_zero,
      zero_add]
    have hu : U = (u - 1) * g + 1 := by linarith
    rw [hu]
    have ht' : 0 < 1 + t := by linarith
    field_simp
    ring
  change (R / D).im = _
  rw [Complex.div_im, ← sub_div, hn, div_div]

end Renyi.StieltjesKernel

