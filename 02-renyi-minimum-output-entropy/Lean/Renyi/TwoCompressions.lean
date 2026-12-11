import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Joint quadratic estimate for two compressions

This is the finite-dimensional interpolation argument for triangular compression.
All input and output spaces may be different finite types.  The diagonalization
of the three positive matrices is encoded by their positive eigenvalues and
the entries of the two isometries in those eigenbases.  The scalar kernel
inequality is a separate hypothesis, stated on arbitrary complex coefficients.
-/

open scoped ComplexConjugate
open Finset

namespace Renyi.TwoCompressions

noncomputable section

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

/-- Real part of the complex inner product in one coordinate. -/
def pair (x y : ℂ) : ℝ := (conj x * y).re

private theorem pair_scale (a b : ℝ) (x y : ℂ) :
    pair ((a : ℂ) * x) ((b : ℂ) * y) = (a * b) * pair x y := by
  simp [pair, Complex.mul_re, Complex.mul_im]
  ring

/-- A block kernel written as a real quadratic form on complex test vectors.
The first two kernels are the negatives of the second divided differences. -/
def KernelPSD (s : I → ℝ) (u : J → ℝ) (A B K : ℝ → ℝ → ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ (α : I → ℂ) (β : J → ℂ),
    0 ≤ (∑ i, ∑ j, A z (s i) (s j) * pair (α i) (α j)) +
        (∑ i, ∑ j, B z (u i) (u j) * pair (β i) (β j)) +
        2 * (∑ i, ∑ j, K z (s i) (u j) * pair (α i) (β j))

/-- The identity for an affine interpolant, including repeated nodes. -/
structure DiagonalData (f : ℝ → ℝ) (A : ℝ → ℝ → ℝ → ℝ) where
  slope : ℝ → ℝ → ℝ
  residual : ∀ s t z : ℝ, 0 < s → 0 < t → 0 < z →
    (f s + slope s t * (z - s)) - f z = (s - z) * (t - z) * A z s t

/-- The mixed interpolant is in the span of the two powers that vanish after summation. -/
structure MixedData (a b : ℝ) (h : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) where
  hi : ℝ → ℝ → ℝ
  lo : ℝ → ℝ → ℝ
  residual : ∀ s u z : ℝ, 0 < s → 0 < u → 0 < z →
    z ^ b * h z - (hi s u * z ^ a + lo s u * z ^ b) = (s - z) * (u - z) * K z s u

private theorem sum_pair (c : I → ℂ) (k : J → ℂ) :
    (∑ i, ∑ j, pair (c i) (k j)) = pair (∑ i, c i) (∑ j, k j) := by
  simp only [pair, map_sum, sum_mul, mul_sum, Complex.re_sum]
  exact sum_comm

private theorem diagonal_expansion (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (z : ℝ) (hz : 0 < z) {f : ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ}
    (D : DiagonalData f A) (c : I → ℂ) :
    (∑ i, ∑ j, A z (s i) (s j) *
      pair (((s i - z : ℝ) : ℂ) * c i) (((s j - z : ℝ) : ℂ) * c j)) =
    (∑ i, ∑ j, (f (s i) + D.slope (s i) (s j) * (z - s i)) * pair (c i) (c j)) -
      f z * pair (∑ i, c i) (∑ i, c i) := by
  rw [← sum_pair, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pair_scale, ← sub_mul, D.residual _ _ _ (hs i) (hs j) hz]
  ring

private theorem mixed_expansion (s : I → ℝ) (u : J → ℝ)
    (hs : ∀ i, 0 < s i) (hu : ∀ j, 0 < u j)
    (z : ℝ) (hz : 0 < z) {a b : ℝ} {h : ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (D : MixedData a b h K) (c : I → ℂ) (k : J → ℂ) :
    (∑ i, ∑ j, K z (s i) (u j) *
      pair (((s i - z : ℝ) : ℂ) * c i) (((u j - z : ℝ) : ℂ) * k j)) =
    z ^ b * h z * pair (∑ i, c i) (∑ j, k j) -
      (∑ i, ∑ j, (D.hi (s i) (u j) * z ^ a + D.lo (s i) (u j) * z ^ b) * pair (c i) (k j)) := by
  rw [← sum_pair, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pair_scale, ← sub_mul, D.residual _ _ _ (hs i) (hu j) hz]
  ring

/-- A single spectral coordinate.  Negating the second vector gives
the correct sign for the mixed cost. -/
theorem pointwise_cost
    (s : I → ℝ) (u : J → ℝ) (hs : ∀ i, 0 < s i) (hu : ∀ j, 0 < u j)
    {a b : ℝ} {f h : ℝ → ℝ} {A B K : ℝ → ℝ → ℝ → ℝ}
    (Df : DiagonalData f A) (Dh : DiagonalData h B) (Dk : MixedData a b h K)
    (z : ℝ) (hz : 0 < z) (psd : KernelPSD s u A B K z) (c : I → ℂ) (k : J → ℂ) :
    f z * pair (∑ i, c i) (∑ i, c i) + h z * pair (∑ j, k j) (∑ j, k j) +
        2 * (z ^ b * h z * pair (∑ i, c i) (∑ j, k j)) ≤
    (∑ i, ∑ j, (f (s i) + Df.slope (s i) (s j) * (z - s i)) * pair (c i) (c j)) +
    (∑ i, ∑ j, (h (u i) + Dh.slope (u i) (u j) * (z - u i)) * pair (k i) (k j)) +
    2 * (∑ i, ∑ j, (Dk.hi (s i) (u j) * z ^ a + Dk.lo (s i) (u j) * z ^ b) *
        pair (c i) (k j)) := by
  have hn (v w : ℂ) : pair (-v) (-w) = pair v w := by simp [pair]
  have hm (v w : ℂ) : pair v (-w) = -pair v w := by simp [pair]
  have e := psd (fun i => ((s i - z : ℝ) : ℂ) * c i) (fun j => -(((u j - z : ℝ) : ℂ) * k j))
  simp only [hn, hm, mul_neg, sum_neg_distrib] at e
  rw [diagonal_expansion s hs z hz Df c, diagonal_expansion u hu z hz Dh k,
    mixed_expansion s u hs hu z hz Dk c k] at e
  linarith only [e]

/-- Orthogonality in the ordinary and weighted Hilbert--Schmidt inner products. -/
structure Moments [DecidableEq I] (w z : T → ℝ) (s m : I → ℝ) (c : T → I → ℂ) : Prop where
  zero : ∀ i j, ∑ t, w t * pair (c t i) (c t j) = if i = j then m i else 0
  one : ∀ i j, ∑ t, w t * z t * pair (c t i) (c t j) = if i = j then s i * m i else 0

/-- The orthogonality used to cancel one of the two powers in the cross term. -/
def MixedMoment (w z : T → ℝ) (c : T → I → ℂ) (k : T → J → ℂ) (a : ℝ) : Prop :=
  ∀ i j, ∑ t, w t * z t ^ a * pair (c t i) (k t j) = 0

private theorem swap_three (w : T → ℝ) (x : T → I → J → ℝ) :
    (∑ t, w t * (∑ i, ∑ j, x t i j)) = ∑ i, ∑ j, ∑ t, w t * x t i j := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

private theorem sum_diagonal [DecidableEq I] (w z : T → ℝ)
    (s m : I → ℝ) (c : T → I → ℂ) (hm : Moments w z s m c)
    (f : ℝ → ℝ) (slope : ℝ → ℝ → ℝ) :
    (∑ t, w t * (∑ i, ∑ j, (f (s i) + slope (s i) (s j) * (z t - s i)) *
      pair (c t i) (c t j))) = ∑ i, f (s i) * m i := by
  rw [swap_three]
  refine sum_congr rfl fun i _ => ?_
  have step (j : I) : (∑ t, w t * ((f (s i) + slope (s i) (s j) * (z t - s i)) *
      pair (c t i) (c t j))) = if i = j then f (s i) * m i else 0 := by
    calc
      _ = f (s i) * (∑ t, w t * pair (c t i) (c t j)) +
          slope (s i) (s j) * ((∑ t, w t * z t * pair (c t i) (c t j)) -
           s i * (∑ t, w t * pair (c t i) (c t j))) := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        ring
      _ = _ := by rw [hm.zero, hm.one]; split <;> ring
  simp_rw [step]
  simp

private theorem sum_mixed (w z : T → ℝ) (s : I → ℝ) (u : J → ℝ)
    (c : T → I → ℂ) (k : T → J → ℂ) (a b : ℝ)
    (ha : MixedMoment w z c k a) (hb : MixedMoment w z c k b)
    (hi lo : ℝ → ℝ → ℝ) :
    (∑ t, w t * (∑ i, ∑ j, (hi (s i) (u j) * z t ^ a + lo (s i) (u j) * z t ^ b) *
      pair (c t i) (k t j))) = 0 := by
  rw [swap_three]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  calc
    _ = hi (s i) (u j) * (∑ t, w t * z t ^ a * pair (c t i) (k t j)) +
        lo (s i) (u j) * (∑ t, w t * z t ^ b * pair (c t i) (k t j)) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      ring
    _ = 0 := by rw [ha i j, hb i j]; ring

/-- Interpolation bound in spectral coordinates for any finite set of ratios. -/
theorem spectral_cost [DecidableEq I] [DecidableEq J]
    {a b : ℝ} {f h : ℝ → ℝ} {A B K : ℝ → ℝ → ℝ → ℝ}
    (Df : DiagonalData f A) (Dh : DiagonalData h B) (Dk : MixedData a b h K)
    (w z : T → ℝ) (s m : I → ℝ) (u n : J → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hz : ∀ t, 0 < z t) (hs : ∀ i, 0 < s i) (hu : ∀ j, 0 < u j)
    (c : T → I → ℂ) (k : T → J → ℂ)
    (hc : Moments w z s m c) (hk : Moments w z u n k)
    (ha : MixedMoment w z c k a) (hb : MixedMoment w z c k b)
    (psd : ∀ t, KernelPSD s u A B K (z t)) :
    (∑ t, w t * (f (z t) * pair (∑ i, c t i) (∑ i, c t i) +
      h (z t) * pair (∑ j, k t j) (∑ j, k t j) +
      2 * (z t ^ b * h (z t) * pair (∑ i, c t i) (∑ j, k t j)))) ≤
     (∑ i, f (s i) * m i) + (∑ j, h (u j) * n j) := by
  refine le_trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (pointwise_cost s u hs hu Df Dh Dk (z t) (hz t) (psd t) (c t) (k t)) (hw t)) ?_
  simp only [mul_add, sum_add_distrib, mul_left_comm (w _) 2, ← mul_sum]
  rw [sum_diagonal w z s m c hc, sum_diagonal w z u n k hk,
    sum_mixed w z s u c k a b ha hb]
  simp

/-- Eigenvalues of the left/right multiplication ratio. -/
def ratio (x : T → ℝ) (t : T × T) : ℝ := x t.1 / x t.2

/-- The weight from the right multiplication in the Hilbert--Schmidt product. -/
def weight (x : T → ℝ) (t : T × T) : ℝ := x t.2

/-- A matrix coefficient after the ambient change of basis. -/
def entry (E : T → I → ℂ) (C : I × I → ℂ) (t : T × T) (i : I × I) : ℂ :=
  C i * E t.1 i.1 * conj (E t.2 i.2)

/-- Weighted Gram matrix between two sets of columns. -/
def gram (E : T → I → ℂ) (F : T → J → ℂ) (x : T → ℝ) (i : I) (j : J) : ℂ :=
  ∑ t, (x t : ℂ) * conj (E t i) * F t j

omit [Fintype I] [Fintype J] in
/-- Separating the two spectral indices factors the moment into a product of Gram entries. -/
theorem entry_factor (E : T → I → ℂ) (F : T → J → ℂ) (C : I × I → ℂ) (D : J × J → ℂ)
    (w : T × T → ℝ) (p q : T → ℝ) (hw : ∀ t, w t = p t.1 * q t.2) (i : I × I) (j : J × J) :
    (∑ t, w t * pair (entry E C t i) (entry F D t j)) =
      (conj (C i) * D j * (gram E F p i.1 j.1 * gram F E q j.2 i.2)).re := by
  rw [Fintype.sum_prod_type]
  unfold gram
  rw [sum_mul_sum, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [hw]
  simp only [pair, entry, map_mul, starRingEnd_self_apply]
  have re (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by simp [Complex.mul_re]
  rw [re]
  congr 1
  rw [Complex.ofReal_mul]
  ring

/-- Columns of an isometry diagonalizing its weighted Gram matrix. -/
structure SpectralIsometry [DecidableEq I] (E : T → I → ℂ) (x : T → ℝ) (l : I → ℝ) : Prop where
  iso : ∀ i j, gram E E (fun _ => 1) i j = if i = j then 1 else 0
  comp : ∀ i j, gram E E x i j = if i = j then (l i : ℂ) else 0

def mass (l : I → ℝ) (C : I × I → ℂ) (i : I × I) : ℝ := l i.2 * Complex.normSq (C i)

omit [Fintype I] in
theorem entry_moments [DecidableEq I] (x : T → ℝ) (hx : ∀ t, 0 < x t)
    (l : I → ℝ) (hl : ∀ i, 0 < l i) (E : T → I → ℂ) (hE : SpectralIsometry E x l)
    (C : I × I → ℂ) :
    Moments (weight x) (ratio x) (ratio l) (mass l C) (entry E C) := by
  constructor
  · rintro ⟨i,j⟩ ⟨k,l'⟩
    rw [entry_factor E E C C (weight x) (fun _ => 1) x (by intro t; simp [weight]),
      hE.iso, hE.comp]
    by_cases hi : i = k <;> by_cases hj : j = l'
    · subst k l'
      simp [mass, Complex.normSq_apply, mul_comm]
    · simp [hi, hj, Ne.symm hj]
    · simp [hi]
    · simp [hi]
  · rintro ⟨i,j⟩ ⟨k,l'⟩
    have hw (t : T × T) : weight x t * ratio x t = x t.1 * 1 := by
      unfold weight ratio
      field_simp [(hx t.2).ne']
    rw [entry_factor E E C C (fun t => weight x t * ratio x t) x (fun _ => 1) hw,
      hE.comp, hE.iso]
    by_cases hi : i = k <;> by_cases hj : j = l'
    · subst k l'
      simp [mass, ratio, ← Complex.normSq_eq_conj_mul_self]
      field_simp [(hl j).ne']
    · simp [hi, hj, Ne.symm hj]
    · simp [hi]
    · simp [hi]

omit [Fintype T] in
private theorem weight_factor (x : T → ℝ) (hx : ∀ t, 0 < x t)
    (a b : ℝ) (hab : a + b = 1) (t : T × T) :
    weight x t * ratio x t ^ a = x t.1 ^ a * x t.2 ^ b := by
  unfold weight ratio
  rw [Real.div_rpow (hx _).le (hx _).le]
  have hs : x t.2 ^ a * x t.2 ^ b = x t.2 := by rw [← Real.rpow_add (hx _), hab, Real.rpow_one]
  have hne := (Real.rpow_pos_of_pos (hx t.2) a).ne'
  field_simp
  rw [mul_assoc, hs, mul_comm]

omit [Fintype I] [Fintype J] in
theorem entry_mixed (x : T → ℝ) (hx : ∀ t, 0 < x t)
    (a b : ℝ) (hab : a + b = 1) (E : T → I → ℂ) (F : T → J → ℂ)
    (zero : ∀ i j, gram E F (fun t => x t ^ a) i j = 0)
    (C : I × I → ℂ) (D : J × J → ℂ) :
    MixedMoment (weight x) (ratio x) (entry E C) (entry F D) a ∧
    MixedMoment (weight x) (ratio x) (entry E C) (entry F D) b := by
  constructor
  · intro i j
    rw [entry_factor E F C D (fun t => weight x t * ratio x t ^ a)
      (fun t => x t ^ a) (fun t => x t ^ b) (weight_factor x hx a b hab), zero]
    simp
  · intro i j
    have hzero : gram F E (fun t => x t ^ a) j.2 i.2 = 0 := by
      have h := congrArg (starRingEnd ℂ) (zero i.2 j.2)
      rw [map_zero] at h
      rw [← h]
      simp only [gram, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      refine sum_congr rfl fun t _ => ?_
      ring
    rw [entry_factor E F C D (fun t => weight x t * ratio x t ^ b)
      (fun t => x t ^ b) (fun t => x t ^ a) (weight_factor x hx b a (by rw [add_comm]; exact hab)), hzero]
    simp

/-- The homogeneous divided-difference multiplier.  With
`h r = (r ^ (1+d) - 1) / (r-1)` and `h 1 = 1+d`, this is the divided
difference of the power `1+d`. -/
def kernelD (h : ℝ → ℝ) (a b x y : ℝ) : ℝ := y ^ (a - b) * h (x / y)

def leftCost (h : ℝ → ℝ) (a b : ℝ) (x : T → ℝ) (t : T × T) : ℝ :=
  x t.1 ^ (2 * b) * kernelD h a b (x t.1) (x t.2)

def rightCost (h : ℝ → ℝ) (a b : ℝ) (x : T → ℝ) (t : T × T) : ℝ :=
  x t.2 ^ (2 * b) * kernelD h a b (x t.1) (x t.2)

def outerPower (h : ℝ → ℝ) (b : ℝ) (z : ℝ) : ℝ := z ^ (2 * b) * h z

omit [Fintype T] in
theorem right_normalize (x : T → ℝ) (hx : ∀ t, 0 < x t) (a b : ℝ) (hab : a+b = 1)
    (h : ℝ → ℝ) (t : T × T) :
    rightCost h a b x t = weight x t * h (ratio x t) := by
  unfold rightCost kernelD weight ratio
  rw [← mul_assoc, ← Real.rpow_add (hx _), show 2*b + (a-b) = 1 by linarith, Real.rpow_one]

omit [Fintype T] in
theorem left_normalize (x : T → ℝ) (hx : ∀ t, 0 < x t) (a b : ℝ) (hab : a+b = 1)
    (h : ℝ → ℝ) (t : T × T) :
    leftCost h a b x t = weight x t * outerPower h b (ratio x t) := by
  have he : x t.1 ^ (2*b) = ratio x t ^ (2*b) * x t.2 ^ (2*b) := by
    rw [ratio, Real.div_rpow (hx _).le (hx _).le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hx _) _).ne']
  unfold leftCost
  rw [he, mul_assoc, ← rightCost, right_normalize x hx a b hab]
  unfold outerPower
  ring

omit [Fintype T] in
theorem mixed_normalize (x : T → ℝ) (hx : ∀ t, 0 < x t) (a b : ℝ) (hab : a+b = 1)
    (h : ℝ → ℝ) (t : T × T) :
    x t.1 ^ b * x t.2 ^ b * kernelD h a b (x t.1) (x t.2) =
    weight x t * (ratio x t ^ b * h (ratio x t)) := by
  rw [← mul_assoc (weight x t), weight_factor x hx b a (by linarith)]
  unfold kernelD ratio
  rw [← mul_assoc, mul_assoc (x t.1 ^ b), ← Real.rpow_add (hx _),
    show b + (a-b) = a by ring]

private theorem square_expansion (x y : ℝ) (c k : ℂ) :
    Complex.normSq ((x : ℂ) * c + (y : ℂ) * k) =
    x * x * pair c c + y * y * pair k k + 2 * (x * y * pair c k) := by
  simp [pair, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

omit [Fintype T] in
private theorem weighted_square (x : T → ℝ) (hx : ∀ t, 0 < x t)
    (a b : ℝ) (hab : a+b = 1) (h : ℝ → ℝ) (t : T × T) (c k : ℂ) :
    kernelD h a b (x t.1) (x t.2) *
        Complex.normSq (((x t.1 ^ b : ℝ) : ℂ) * c + ((x t.2 ^ b : ℝ) : ℂ) * k) =
    weight x t * (outerPower h b (ratio x t) * pair c c + h (ratio x t) * pair k k +
        2 * (ratio x t ^ b * h (ratio x t) * pair c k)) := by
  rw [square_expansion, ← Real.rpow_add (hx _), ← Real.rpow_add (hx _), ← two_mul]
  have l := left_normalize x hx a b hab h t
  have r := right_normalize x hx a b hab h t
  have m := mixed_normalize x hx a b hab h t
  unfold leftCost at l
  unfold rightCost at r
  linear_combination pair c c * l + pair k k * r + 2 * pair c k * m

/-- Coordinates of `S^b E C E* + F D₀ F* S^b`. -/
def testVector (x : T → ℝ) (b : ℝ) (E : T → I → ℂ) (F : T → J → ℂ)
    (C : I × I → ℂ) (D₀ : J × J → ℂ) (t : T × T) : ℂ :=
  ((x t.1 ^ b : ℝ) : ℂ) * (∑ i, entry E C t i) +
  ((x t.2 ^ b : ℝ) : ℂ) * (∑ j, entry F D₀ t j)

/-- Two-compression inequality in eigenbases.  The only kernel positivity
assumed is the scalar divided-difference comparison at the relevant nodes.
The isometry, compressed spectra, and zero corner are explicit matrix equations. -/
theorem two_compressions [DecidableEq I] [DecidableEq J]
    {a b : ℝ} (hab : a + b = 1) {h : ℝ → ℝ} {A B K : ℝ → ℝ → ℝ → ℝ}
    (Df : DiagonalData (outerPower h b) A) (Dh : DiagonalData h B) (Dk : MixedData a b h K)
    (x : T → ℝ) (l : I → ℝ) (m : J → ℝ)
    (hx : ∀ t, 0 < x t) (hl : ∀ i, 0 < l i) (hm : ∀ j, 0 < m j)
    (E : T → I → ℂ) (F : T → J → ℂ)
    (hE : SpectralIsometry E x l) (hF : SpectralIsometry F x m)
    (zero : ∀ i j, gram E F (fun t => x t ^ a) i j = 0)
    (psd : ∀ t, KernelPSD (ratio l) (ratio m) A B K (ratio x t))
    (C : I × I → ℂ) (D₀ : J × J → ℂ) :
    (∑ t : T × T, kernelD h a b (x t.1) (x t.2) *
        Complex.normSq (testVector x b E F C D₀ t)) ≤
    (∑ i, leftCost h a b l i * Complex.normSq (C i)) +
    (∑ j, rightCost h a b m j * Complex.normSq (D₀ j)) := by
  have hmix := entry_mixed x hx a b hab E F zero C D₀
  have bound := spectral_cost Df Dh Dk (weight x) (ratio x) (ratio l) (mass l C)
    (ratio m) (mass m D₀) (fun t => (hx t.2).le)
    (fun t => div_pos (hx t.1) (hx t.2)) (fun i => div_pos (hl i.1) (hl i.2))
    (fun j => div_pos (hm j.1) (hm j.2)) (entry E C) (entry F D₀)
    (entry_moments x hx l hl E hE C) (entry_moments x hx m hm F hF D₀) hmix.1 hmix.2 psd
  simp only [testVector, weighted_square x hx a b hab h]
  refine le_trans bound (le_of_eq ?_)
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [left_normalize l hl a b hab, mass, weight]
    ring
  · refine sum_congr rfl fun j _ => ?_
    rw [right_normalize m hm a b hab, mass, weight]
    ring

end

end Renyi.TwoCompressions

