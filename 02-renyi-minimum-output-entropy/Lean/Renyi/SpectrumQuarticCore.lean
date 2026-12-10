import Renyi.SubunitIntegral

/-! The shifted characteristic products of two equal-trace four-entry
spectra differ by a quadratic. If their purities and determinants have
opposite order, this quadratic either crosses once upwards or stays nonpositive. -/
noncomputable section
namespace Renyi.SpectrumQuartic
open scoped BigOperators

def pairs (x : Fin 4 → ℝ) : ℝ :=
  x 0*x 1 + x 0*x 2 + x 0*x 3 + x 1*x 2 + x 1*x 3 + x 2*x 3

def triples (x : Fin 4 → ℝ) : ℝ :=
  x 0*x 1*x 2 + x 0*x 1*x 3 + x 0*x 2*x 3 + x 1*x 2*x 3

def shifted (x : Fin 4 → ℝ) (t : ℝ) : ℝ := ∏ i, (t+x i)

theorem shifted_expand (x : Fin 4 → ℝ) (t : ℝ) :
    shifted x t = t^4 + (∑ i, x i)*t^3 + pairs x*t^2 + triples x*t + ∏ i, x i := by
  simp [shifted,pairs,triples,Fin.prod_univ_succ,Fin.sum_univ_succ]
  ring

theorem pairs_trace (x : Fin 4 → ℝ) :
    2*pairs x = (∑ i,x i)^2 - ∑ i,(x i)^2 := by
  simp [pairs,Fin.sum_univ_succ]
  ring

theorem quadratic_cases (a b c : ℝ) (ha : 0 ≤ a) (hc : c ≤ 0) :
    (∃ s : ℝ, 0 ≤ s ∧ ∀ t : ℝ, 0 < t →
       (t ≤ s → a*t^2+b*t+c ≤ 0) ∧ (s ≤ t → 0 ≤ a*t^2+b*t+c)) ∨
    (∀ t : ℝ, 0 < t → a*t^2+b*t+c ≤ 0) := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    by_cases hb : 0 < b
    · left
      refine ⟨-c/b,div_nonneg (neg_nonneg.mpr hc) hb.le,?_⟩
      intro t ht
      constructor
      · intro h
        have hb' := (le_div_iff₀ hb).mp h
        linarith
      · intro h
        have hb' := (div_le_iff₀ hb).mp h
        linarith
    · right
      intro t ht
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hb) ht.le]
  · left
    let z := Real.sqrt (b^2-4*a*c)
    have hdisc : 0 ≤ b^2-4*a*c := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hc,sq_nonneg b]
    have hz : z^2 = b^2-4*a*c := Real.sq_sqrt hdisc
    have hz0 : 0 ≤ z := Real.sqrt_nonneg _
    have hbz : b ≤ z := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hc,sq_nonneg (z+b)]
    have hzb : -b ≤ z := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hc,sq_nonneg (z-b)]
    let s := (z-b)/(2*a)
    let u := (z+b)/(2*a)
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hbz) (by positivity)
    have hu : 0 ≤ u := div_nonneg (by linarith) (by positivity)
    refine ⟨s,hs,?_⟩
    intro t ht
    have he : a*t^2+b*t+c = (t-s)*(t+u)*a := by
      dsimp [s,u]
      field_simp
      nlinarith [hz]
    rw [he]
    constructor
    · intro hts
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hts) (by linarith)) ha.le
    · intro hst
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) (by linarith)) ha.le

theorem sum_log_eq (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0<t) :
    (∑ i, Real.log (1+x i/t)) = Real.log (shifted x t) - ∑ _i : Fin 4, Real.log t := by
  have he (i : Fin 4) : Real.log (1+x i/t) = Real.log (t+x i)-Real.log t := by
    rw [show 1+x i/t=(t+x i)/t by field_simp, Real.log_div (add_pos_of_pos_of_nonneg ht (hx i)).ne' ht.ne']
  simp only [he, Finset.sum_sub_distrib]
  rw [shifted, Real.log_prod (fun i _ => ne_of_gt (add_pos_of_pos_of_nonneg ht (hx i)))]

theorem sum_log_le {x y : Fin 4 → ℝ} (hx : ∀ i, 0≤x i) (hy : ∀ i,0≤y i)
    {t : ℝ} (ht : 0<t) (h : shifted x t ≤ shifted y t) :
    (∑ i,Real.log (1+x i/t)) ≤ ∑ i,Real.log (1+y i/t) := by
  rw [sum_log_eq x hx ht,sum_log_eq y hy ht]
  exact sub_le_sub_right (Real.log_le_log (Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg ht (hx i)) h) _

end Renyi.SpectrumQuartic
