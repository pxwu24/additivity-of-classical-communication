import Renyi.KernelToCost
import Renyi.TwoCompressions
import Renyi.TriangularHessian

/-!
# From the paired compression estimate to the sign of the Hessian

In spectral coordinates the test vector is explicit.  Its pairing with the
gradient follows from the two compressed Gram matrices and the zero corner.
The only positivity assumption for the joint cost is then the scalar kernel.
-/

open Finset
open scoped ComplexConjugate

namespace Renyi.TwoCompressions

noncomputable section

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

/-- Multiplication by the compressed eigenvalue on the row index. -/
def scaledLeft (l : I → ℝ) (C : I × I → ℂ) (i : I × I) : ℂ := (l i.1 : ℂ) * C i

/-- Multiplication by the compressed eigenvalue on the column index. -/
def scaledRight (l : I → ℝ) (C : I × I → ℂ) (i : I × I) : ℂ := (l i.2 : ℂ) * C i

def lifted (E : T → I → ℂ) (C : I × I → ℂ) (t : T × T) : ℂ :=
  ∑ i, entry E C t i

private theorem pairing_expand (w : T × T → ℝ)
    (E : T → I → ℂ) (F : T → J → ℂ) (C : I × I → ℂ) (D : J × J → ℂ) :
    (∑ t, w t * pair (lifted E C t) (lifted F D t)) =
      ∑ i, ∑ j, ∑ t, w t * pair (entry E C t i) (entry F D t j) := by
  have h (t : T × T) :
      pair (lifted E C t) (lifted F D t) =
      ∑ i, ∑ j, pair (entry E C t i) (entry F D t j) := by
    simp only [pair, lifted, map_sum, sum_mul, mul_sum, Complex.re_sum]
    exact sum_comm
  simp only [h, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem pairing_left [DecidableEq I] (x : T → ℝ) (l : I → ℝ) (E : T → I → ℂ)
    (hE : SpectralIsometry E x l) (C A : I × I → ℂ) :
    (∑ t : T × T, x t.1 * pair (lifted E C t) (lifted E A t)) =
    TriangularHessian.pair C (scaledLeft l A) := by
  rw [pairing_expand]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [entry_factor E E C A (fun t => x t.1) x (fun _ => 1) (by intro t; simp),
      hE.comp, hE.iso]
    simp only [ite_true]
    unfold scaledLeft
    congr 1
    ring
  · intro j _ hn
    rw [entry_factor E E C A (fun t => x t.1) x (fun _ => 1) (by intro t; simp),
      hE.comp, hE.iso]
    by_cases h : i.1 = j.1
    · have h' : j.2 ≠ i.2 := fun e => hn (Prod.ext h.symm e)
      simp [h']
    · simp [h]
  · simp

private theorem pairing_right [DecidableEq J] (x : T → ℝ) (m : J → ℝ) (F : T → J → ℂ)
    (hF : SpectralIsometry F x m) (D B : J × J → ℂ) :
    (∑ t : T × T, x t.2 * pair (lifted F D t) (lifted F B t)) =
    TriangularHessian.pair D (scaledRight m B) := by
  rw [pairing_expand]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [entry_factor F F D B (fun t => x t.2) (fun _ => 1) x (by intro t; simp),
      hF.iso, hF.comp]
    simp only [ite_true]
    unfold scaledRight
    congr 1
    ring
  · intro j _ hn
    rw [entry_factor F F D B (fun t => x t.2) (fun _ => 1) x (by intro t; simp),
      hF.iso, hF.comp]
    by_cases h : i.1 = j.1
    · have h' : j.2 ≠ i.2 := fun e => hn (Prod.ext h.symm e)
      simp [h']
    · simp [h]
  · simp

private theorem pairing_cross (x : T → ℝ) (a b : ℝ)
    (E : T → I → ℂ) (F : T → J → ℂ)
    (zero : ∀ i j, gram E F (fun t => x t ^ a) i j = 0)
    (C : I × I → ℂ) (D : J × J → ℂ) :
    (∑ t : T × T, x t.1 ^ b * x t.2 ^ a * pair (lifted E C t) (lifted F D t)) = 0 := by
  rw [pairing_expand]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have hzero : gram F E (fun t => x t ^ a) j.2 i.2 = 0 := by
    have h := congrArg (starRingEnd ℂ) (zero i.2 j.2)
    rw [map_zero] at h
    rw [← h]
    simp only [gram, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    refine sum_congr rfl fun t _ => ?_
    ring
  rw [entry_factor E F C D (fun t => x t.1 ^ b * x t.2 ^ a) (fun t => x t ^ b)
      (fun t => x t ^ a) (by intro t; rfl), hzero]
  simp

private theorem pair_split {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {a b : ℝ} (hab : a + b = 1) (c k v w : ℂ) :
    pair (((x ^ b : ℝ) : ℂ) * c + ((y ^ b : ℝ) : ℂ) * k)
      (((x ^ a : ℝ) : ℂ) * v + ((y ^ a : ℝ) : ℂ) * w) =
      x * pair c v + y * pair k w +
      x ^ b * y ^ a * pair c w + x ^ a * y ^ b * pair v k := by
  have he {t : ℝ} (ht : 0 < t) : t ^ b * t ^ a = t := by
    rw [mul_comm, ← Real.rpow_add ht, hab, Real.rpow_one]
  have hs (q r u v : ℝ) (c k s t : ℂ) :
      pair ((q : ℂ) * c + (r : ℂ) * k) ((u : ℂ) * s + (v : ℂ) * t) =
      q * u * pair c s + r * v * pair k t + q * v * pair c t + u * r * pair s k := by
    simp [pair, Complex.mul_re, Complex.mul_im]
    ring
  rw [hs, he hx, he hy]

/-- The pairing for the two test matrices follows entirely from the Gram relations. -/
theorem test_pairing [DecidableEq I] [DecidableEq J]
    (x : T → ℝ) (hx : ∀ t, 0 < x t) (l : I → ℝ) (m : J → ℝ)
    {a b : ℝ} (hab : a + b = 1) (E : T → I → ℂ) (F : T → J → ℂ)
    (hE : SpectralIsometry E x l) (hF : SpectralIsometry F x m)
    (zero : ∀ i j, gram E F (fun t => x t ^ a) i j = 0)
    (P C : I × I → ℂ) (Q D : J × J → ℂ) :
    TriangularHessian.pair (testVector x b E F C D) (testVector x a E F P Q) =
    TriangularHessian.pair C (scaledLeft l P) + TriangularHessian.pair D (scaledRight m Q) := by
  change (∑ t, pair (testVector x b E F C D t) (testVector x a E F P Q t)) = _
  have step (t : T × T) := pair_split (hx t.1) (hx t.2) hab
    (lifted E C t) (lifted F D t) (lifted E P t) (lifted F Q t)
  have H (t : T × T) :
      pair (testVector x b E F C D t) (testVector x a E F P Q t) =
      x t.1 * pair (lifted E C t) (lifted E P t) +
      x t.2 * pair (lifted F D t) (lifted F Q t) +
      x t.1 ^ b * x t.2 ^ a * pair (lifted E C t) (lifted F Q t) +
      x t.1 ^ a * x t.2 ^ b * pair (lifted E P t) (lifted F D t) := step t
  have cross₂ : (∑ t : T × T, x t.1 ^ a * x t.2 ^ b *
      pair (lifted E P t) (lifted F D t)) = 0 := by
    rw [pairing_expand]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rw [entry_factor E F P D (fun t => x t.1 ^ a * x t.2 ^ b) (fun t => x t ^ a)
      (fun t => x t ^ b) (by intro t; rfl), zero]
    simp
  simp only [H, sum_add_distrib, pairing_left x l E hE C P, pairing_right x m F hF D Q,
    pairing_cross x a b E F zero C Q, cross₂, add_zero]

open TriangularHessian

/-- The normalized scalar slope at the second node 1. -/
def profile (r z : ℝ) : ℝ := powerSlope r z 1

theorem profile_normalize (r : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kernelD (profile r) (r/2) (1-r/2) x y = powerSlope r x y := by
  unfold kernelD profile
  rw [show r/2 - (1-r/2) = r-1 by ring]
  by_cases h : x = y
  · subst x
    simp only [div_self hy.ne', powerSlope, ite_true, Real.one_rpow]
    ring
  have h' : x/y ≠ 1 := fun he => h ((div_eq_one_iff_eq hy.ne').mp he)
  simp only [powerSlope, h', h, ite_false]
  rw [Real.div_rpow hx.le hy.le, Real.one_rpow, Real.rpow_sub hy, Real.rpow_one]
  rw [div_sub_one hy.ne']
  have hy' := (Real.rpow_pos_of_pos hy r).ne'
  have hxy := sub_ne_zero.mpr h
  field_simp

/-- Data at one point of a matrix segment in simultaneous input and
output eigenbases.  The two single-compression tangent comparisons are
represented by their variational lines, including their derivatives. -/
structure CompressionPoint (r : ℝ) (I J T : Type*) [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq J] where
  x : T → ℝ
  l : I → ℝ
  m : J → ℝ
  hx : ∀ t, 0 < x t
  hl : ∀ i, 0 < l i
  hm : ∀ j, 0 < m j
  E : T → I → ℂ
  F : T → J → ℂ
  hE : SpectralIsometry E x l
  hF : SpectralIsometry F x m
  zero : ∀ i j, gram E F (fun t => x t ^ (r/2)) i j = 0
  P : I × I → ℂ
  Q : J × J → ℂ
  left : TangentLine (I × I)
  right : TangentLine (J × J)
  jL : ℝ
  jR : ℝ
  trL : left.tr 1 = TriangularHessian.pair P (scaledLeft l P)
  trR : right.tr 1 = TriangularHessian.pair Q (scaledRight m Q)
  wL : left.weights 1 = leftCost (profile r) (r/2) (1-r/2) l
  wR : right.weights 1 = rightCost (profile r) (r/2) (1-r/2) m
  vL : left.input 1 = scaledLeft l P
  vR : right.input 1 = scaledRight m Q
  concaveLeft : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) (left.trial c)
  concaveRight : ∀ c, ConcaveOn ℝ (Set.Icc 0 1) (right.trial c)
  derivativeLeft : HasDerivAt left.value (jL - left.value 0) 0
  derivativeRight : HasDerivAt right.value (jR - right.value 0) 0

variable [DecidableEq I] [DecidableEq J] {r : ℝ}

/-- The second derivative divided by p, in the original divided-difference
form before completing squares or cancelling the cross terms. -/
def CompressionPoint.raw (d : CompressionPoint r I J T) : ℝ :=
  d.jL + d.jR + ∑ t : T × T, gramTerm r (d.x t.1) (d.x t.2)
    (lifted d.E d.P t) (lifted d.F d.Q t)

private theorem pair_diag (a : ℂ) : pair a a = Complex.normSq a := by
  rw [pair, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- The zero corner cancels both unwanted mixed contributions in the
Hessian, independently of the kernel inequality. -/
theorem CompressionPoint.raw_identity (d : CompressionPoint r I J T) (hr : 0 < r) :
    d.raw = (d.jL - d.left.tr 1) + (d.jR - d.right.tr 1) +
      dualEnergy (fun t : T × T => powerSlope r (d.x t.1) (d.x t.2))
        (testVector d.x (r/2) d.E d.F d.P d.Q) := by
  have cross₂ : (∑ t : T × T, d.x t.1 ^ (r/2) * d.x t.2 ^ (1-r/2) *
      pair (lifted d.E d.P t) (lifted d.F d.Q t)) = 0 := by
    rw [pairing_expand]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rw [entry_factor d.E d.F d.P d.Q (fun t => d.x t.1 ^ (r/2) * d.x t.2 ^ (1-r/2))
      (fun t => d.x t ^ (r/2)) (fun t => d.x t ^ (1-r/2)) (by intro t; rfl), d.zero]
    simp
  have h := gram_sum hr (fun t : T × T => d.x t.1) (fun t => d.x t.2)
    (fun t => d.hx t.1) (fun t => d.hx t.2)
    (lifted d.E d.P) (lifted d.F d.Q)
    (pairing_cross d.x (r/2) (1-r/2) d.E d.F d.zero d.P d.Q) cross₂
  have hL := pairing_left d.x d.l d.E d.hE d.P d.P
  have hR := pairing_right d.x d.m d.F d.hF d.Q d.Q
  simp only [pair_diag] at hL hR
  rw [raw, h, d.trL, d.trR, ← hL, ← hR]
  unfold energy testVector lifted
  ring

/-- Build the spectral Hessian estimate from the scalar kernel,
without assuming any matrix cost or pairing inequality. -/
theorem CompressionPoint.raw_nonneg (d : CompressionPoint r I J T) (hr : 0 < r)
    {A B K : ℝ → ℝ → ℝ → ℝ}
    (Df : DiagonalData (outerPower (profile r) (1-r/2)) A)
    (Dh : DiagonalData (profile r) B) (Dk : MixedData (r/2) (1-r/2) (profile r) K)
    (psd : ∀ t, KernelPSD (ratio d.l) (ratio d.m) A B K (ratio d.x t)) :
    0 ≤ d.raw := by
  let D : SpectralData (I × I) (J × J) (T × T) := {
    left := d.left
    right := d.right
    jL := d.jL
    jR := d.jR
    h := testVector d.x (r/2) d.E d.F d.P d.Q
    w := fun t => powerSlope r (d.x t.1) (d.x t.2)
    test := testVector d.x (1-r/2) d.E d.F
    positive := fun t => powerSlope_pos hr (d.hx t.1) (d.hx t.2)
    cost := by
      intro C D₀
      rw [d.wL, d.wR]
      have h := two_compressions (by ring : r/2 + (1-r/2) = 1) Df Dh Dk
        d.x d.l d.m d.hx d.hl d.hm d.E d.F d.hE d.hF d.zero psd C D₀
      simp only [profile_normalize r (d.hx _) (d.hx _)] at h
      exact h
    pairing := by
      intro C D₀
      rw [d.vL, d.vR]
      exact test_pairing d.x d.hx d.l d.m (by ring : r/2 + (1-r/2) = 1)
        d.E d.F d.hE d.hF d.zero d.P C d.Q D₀
    concaveLeft := d.concaveLeft
    concaveRight := d.concaveRight
    derivativeLeft := d.derivativeLeft
    derivativeRight := d.derivativeRight }
  rw [d.raw_identity hr]
  exact D.hessian_nonneg

/-- Spectral second-derivative criterion. The analytic inputs are the
existence of the variational tangent data along the chord, the raw
spectral derivative formula, and a scalar interpolation kernel. -/
theorem convexOn_of_kernel
    {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V} (hS : Convex ℝ S)
    (Φ : V → ℝ) (hr : 0 < r)
    {A B K : ℝ → ℝ → ℝ → ℝ}
    (Df : DiagonalData (outerPower (profile r) (1-r/2)) A)
    (Dh : DiagonalData (profile r) B) (Dk : MixedData (r/2) (1-r/2) (profile r) K)
    (psd : ∀ (s : I × I → ℝ) (u : J × J → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < u j) →
      ∀ z : ℝ, 0 < z → KernelPSD s u A B K z)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ContinuousOn (chord Φ x y) (Set.Icc 0 1))
    (hd : ∀ x ∈ S, ∀ y ∈ S, DifferentiableOn ℝ (chord Φ x y) (Set.Ioo 0 1))
    (hdd : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ d : CompressionPoint r I J T, HasDerivAt (deriv (chord Φ x y)) (r⁻¹ * d.raw) t) :
    ConvexOn ℝ S Φ := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (chord Φ x y) := by
    refine convexOn_of_deriv2_nonneg (convex_Icc _ _) (hc x hx y hy) ?_ ?_ ?_
    · rw [interior_Icc]
      exact hd x hx y hy
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, h⟩ := hdd x hx y hy t ht
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, h⟩ := hdd x hx y hy t ht
      change 0 ≤ deriv (deriv (chord Φ x y)) t
      rw [h.deriv]
      refine mul_nonneg (inv_nonneg.mpr hr.le) (d.raw_nonneg hr Df Dh Dk ?_)
      intro j
      exact psd (ratio d.l) (ratio d.m)
        (fun i => div_pos (d.hl i.1) (d.hl i.2)) (fun i => div_pos (d.hm i.1) (d.hm i.2))
        _ (div_pos (d.hx j.1) (d.hx j.2))
  have h := hconv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have hsub : 1 - b = a := by linarith
  simpa only [chord, smul_zero, smul_eq_mul, mul_zero, mul_one, zero_add, hsub, sub_zero,
    one_smul, zero_smul, add_zero, sub_self] using h

open MeasureTheory

/-- From Stieltjes representations and the remaining analytic inputs to
joint convexity. The ambient, first, and second spectra are finite lists.
The differential hypothesis supplies the actual second derivative in the
uncompleted form; the conclusion does not assume its sign. -/
theorem convexOn_of_stieltjes (I J T : Type*) [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq J] {r : ℝ}
    {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V} (hS : Convex ℝ S)
    (Φ : V → ℝ) {μ : Measure StieltjesKernel.HalfLine} [SFinite μ]
    {A B K : ℝ → ℝ → ℝ → ℝ} (H : KernelToCost.Hypotheses μ (r-1) A B K)
    (Df : DiagonalData (outerPower (profile r) (1-r/2)) A)
    (Dh : DiagonalData (profile r) B) (Dk : MixedData (r/2) (1-r/2) (profile r) K)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ContinuousOn (chord Φ x y) (Set.Icc 0 1))
    (hd : ∀ x ∈ S, ∀ y ∈ S, DifferentiableOn ℝ (chord Φ x y) (Set.Ioo 0 1))
    (hdd : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ d : CompressionPoint r I J T, HasDerivAt (deriv (chord Φ x y)) (r⁻¹ * d.raw) t) :
    ConvexOn ℝ S Φ := by
  have hr : 0 < r := by linarith only [H.pos]
  exact convexOn_of_kernel hS Φ hr Df Dh Dk
    (KernelToCost.all_kernelPSD (I × I) (J × J) H) hc hd hdd

end

end Renyi.TwoCompressions

