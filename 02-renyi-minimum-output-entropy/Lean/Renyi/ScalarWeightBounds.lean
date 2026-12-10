import Renyi.ScalarWeights
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Exterior weights for the scalar triangle

For strictly positive block masses and (0<p<1), both exterior derivative
coefficients lie strictly between zero and one. The strict upper bound follows
from scalar concavity on the interval between the two Gram eigenvalues. -/

noncomputable section
namespace Renyi.ScalarWeightBounds
open Renyi.ScalarWeights

private theorem strict_chord {p H L t : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hL : 0 ≤ L) (hlt : L < t) (hth : t < H) :
    slope p H L*t + intercept p H L < t^p := by
  let a := (H-t)/(H-L)
  let b := (t-L)/(H-L)
  have hD : 0 < H-L := sub_pos.mpr (hlt.trans hth)
  have ha : 0 < a := div_pos (sub_pos.mpr hth) hD
  have hb : 0 < b := div_pos (sub_pos.mpr hlt) hD
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have ht : a*L+b*H=t := by dsimp [a,b]; field_simp; ring
  have hc := (Real.strictConcaveOn_rpow hp hp').2 (show L ∈ Set.Ici 0 from hL)
    (show H ∈ Set.Ici 0 from hL.trans (hlt.trans hth).le) (hlt.trans hth).ne ha hb hab
  change a*L^p + b*H^p < (a*L+b*H)^p at hc
  rw [ht] at hc
  convert! hc using 1
  dsimp [a,b,ScalarWeights.slope,intercept]
  field_simp
  ring

private theorem exterior_locations {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    let t := A+B+C
    let d := A*C
    0 ≤ low t d ∧ low t d < A ∧ A < high t d ∧ low t d < C ∧ C < high t d := by
  let t := A+B+C
  let d := A*C
  let G := Real.sqrt (t^2-4*d)
  have ht : 0 < t := by dsimp [t]; positivity
  have hd : 0 < d := mul_pos hA hC
  have hdisc : 0 < t^2-4*d := by
    dsimp [t,d]
    nlinarith only [sq_nonneg (A-C), mul_pos hA hB, mul_pos hB hC, sq_nonneg B]
  have hs : G^2=t^2-4*d := Real.sq_sqrt hdisc.le
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have inside {X : ℝ} (hX : (t-2*X)^2 < G^2) : low t d < X ∧ X < high t d := by
    have hh : |t-2*X| < G := by simpa only [abs_of_nonneg hG] using sq_lt_sq.mp hX
    obtain ⟨hl, hr⟩ := abs_lt.mp hh
    change (t-G)/2 < X ∧ X < (t+G)/2
    constructor <;> linarith
  have ha := inside (X := A) (by rw [hs]; dsimp [t,d]; nlinarith only [mul_pos hA hB])
  have hc := inside (X := C) (by rw [hs]; dsimp [t,d]; nlinarith only [mul_pos hB hC])
  exact ⟨by change 0 ≤ (t-G)/2; nlinarith, ha.1, ha.2, hc⟩

/-- Exterior coefficient of the derivative with respect to the positive
mass `m`, with `k₁` and `k₀` the slope and intercept of the eigenvalue chord. -/
def exterior (p k₁ k₀ m : ℝ) := k₁*m^(1/p-1) + k₀/m

private theorem exterior_lt_one {p H L m : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hm : 0 < m) (hL : 0 ≤ L) (hl : L < m^(1/p)) (hr : m^(1/p) < H) :
    exterior p (slope p H L) (intercept p H L) m < 1 := by
  have h := strict_chord hp hp' hL hl hr
  rw [← Real.rpow_mul hm.le, one_div_mul_cancel hp.ne', Real.rpow_one] at h
  rw [exterior, Real.rpow_sub_one hm.ne', ← mul_div_assoc, ← add_div]
  exact (div_lt_one hm).mpr h

/-- Both exterior coefficients of `ScalarWeights.mass_gradient` are strictly
between zero and one whenever all three masses are positive. -/
theorem exterior_weights_mem_Ioo {p x y z : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let u := exterior p (slopeAt p x y z) (interceptAt p x y z) x
    let w := exterior p (slopeAt p x y z) (interceptAt p x y z) z
    u ∈ Set.Ioo 0 1 ∧ w ∈ Set.Ioo 0 1 := by
  obtain ⟨hL,hax,hbx,haz,hbz⟩ := exterior_locations
    (Real.rpow_pos_of_pos hx (1/p)) (Real.rpow_pos_of_pos hy (1/p))
    (Real.rpow_pos_of_pos hz (1/p))
  obtain ⟨hk₁,hk₀⟩ := weights_pos hp hp' hx hy hz
  have pos {m : ℝ} (hm : 0 < m) :
      0 < exterior p (slopeAt p x y z) (interceptAt p x y z) m :=
    add_pos (mul_pos hk₁ (Real.rpow_pos_of_pos hm _)) (div_pos hk₀ hm)
  exact ⟨⟨pos hx, exterior_lt_one hp hp' hx hL hax hbx⟩,
    ⟨pos hz, exterior_lt_one hp hp' hz hL haz hbz⟩⟩

/-- Positivity of both coefficients multiplying the exterior Gram powers in
the kernel lemma, for any violating ratio `δ < 1`. -/
theorem kernel_coefficients_pos {p x y z δ : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hδ : δ < 1) :
    let u := exterior p (slopeAt p x y z) (interceptAt p x y z) x
    let w := exterior p (slopeAt p x y z) (interceptAt p x y z) z
    0 < 1-δ*u ∧ 0 < 1-δ*w := by
  obtain ⟨hu,hw⟩ := exterior_weights_mem_Ioo hp hp' hx hy hz
  have aux {c : ℝ} (hc : c ∈ Set.Ioo 0 1) : 0 < 1-δ*c :=
    sub_pos.mpr ((mul_lt_mul_of_pos_right hδ hc.1).trans (by simpa using hc.2))
  exact ⟨aux hu,aux hw⟩

end Renyi.ScalarWeightBounds
