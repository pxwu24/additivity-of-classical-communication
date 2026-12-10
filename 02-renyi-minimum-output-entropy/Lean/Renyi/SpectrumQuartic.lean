import Renyi.SpectrumQuarticCore
import Renyi.SpectrumCrossing

/-! A four-eigenvalue criterion for comparing intermediate Rényi orders.
The equal trace and ordered purities and determinants control the number
and orientation of logarithmic crossings, including singular spectra. -/
noncomputable section
namespace Renyi.SpectrumQuartic
open scoped BigOperators

private theorem pairs_order (x y : Fin 4 → ℝ) (htrace : (∑ i, x i) = ∑ i,y i)
    (hpurity : (∑ i,(x i)^2) ≤ ∑ i,(y i)^2) : 0 ≤ pairs x - pairs y := by
  have h := pairs_trace x
  rw [htrace] at h
  linarith [pairs_trace y]

private theorem shifted_sub (x y : Fin 4 → ℝ) (htrace : (∑ i, x i) = ∑ i,y i) (t : ℝ) :
    shifted x t - shifted y t = (pairs x - pairs y)*t^2 + (triples x-triples y)*t + ((∏ i,x i)-(∏ i,y i)) := by
  simp only [shifted_expand,htrace]
  ring

/-- If the first spectrum has lower purity and lower determinant, a comparison
at one subunit order propagates to every higher subunit order. -/
theorem compare {r p : ℝ} (hr : 0<r) (hrp : r<p) (hp : p<1)
    (x y : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (htrace : (∑ i, x i) = ∑ i,y i) (hpurity : (∑ i,(x i)^2) ≤ ∑ i,(y i)^2)
    (hdet : (∏ i,x i) ≤ ∏ i,y i) (hbase : (∑ i,(y i)^r) ≤ ∑ i,(x i)^r) :
    (∑ i,(y i)^p) ≤ ∑ i,(x i)^p := by
  let a := pairs x-pairs y
  let b := triples x-triples y
  let c := (∏ i,x i)-(∏ i,y i)
  have ha : 0 ≤ a := pairs_order x y htrace hpurity
  have hc : c ≤ 0 := sub_nonpos.mpr hdet
  have he := shifted_sub x y htrace
  rcases quadratic_cases a b c ha hc with ⟨s,hs,hsign⟩|hneg
  · apply SpectrumCrossing.compare hr hrp hp x y hx hy hbase
    refine ⟨s,hs,?_⟩
    intro t ht
    rcases le_total t s with hts|hst
    · have ho := (hsign t ht).1 hts
      have hd : shifted x t ≤ shifted y t := by linarith [he t]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hts) (sub_nonpos.mpr (sum_log_le hx hy ht hd))
    · have ho := (hsign t ht).2 hst
      have hd : shifted y t ≤ shifted x t := by linarith [he t]
      exact mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr (sum_log_le hy hx ht hd))
  · apply SpectrumCrossing.compare_of_nonpos hr hrp hp x y hx hy hbase
    intro t ht
    have hd : shifted x t ≤ shifted y t := by linarith [he t,hneg t ht]
    exact sub_nonpos.mpr (sum_log_le hx hy ht hd)

/-- The half-order comparison supplies every order strictly between one half and one. -/
theorem from_half {p : ℝ} (hp : 1/2<p) (hp' : p<1) (x y : Fin 4 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (htrace : (∑ i, x i) = ∑ i,y i)
    (hpurity : (∑ i,(x i)^2) ≤ ∑ i,(y i)^2) (hdet : (∏ i,x i) ≤ ∏ i,y i)
    (hhalf : (∑ i,(y i)^((1:ℝ)/2)) ≤ ∑ i,(x i)^((1:ℝ)/2)) :
    (∑ i,(y i)^p) ≤ ∑ i,(x i)^p :=
  compare (by norm_num) hp hp' x y hx hy htrace hpurity hdet hhalf

/-- The determinant comparison can fail when the linear coefficient or the
quadratic discriminant still certifies a nonnegative shifted difference. -/
theorem from_half_of_coefficients {p : ℝ} (hp : 1/2<p) (hp' : p<1) (x y : Fin 4 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (htrace : (∑ i, x i) = ∑ i,y i)
    (hpurity : (∑ i,(x i)^2) ≤ ∑ i,(y i)^2)
    (hhalf : (∑ i,(y i)^((1:ℝ)/2)) ≤ ∑ i,(x i)^((1:ℝ)/2))
    (hcases : (∏ i,x i) ≤ ∏ i,y i ∨ triples y ≤ triples x ∨
      (triples x-triples y)^2 ≤ 4*(pairs x-pairs y)*((∏ i,x i)-(∏ i,y i))) :
    (∑ i,(y i)^p) ≤ ∑ i,(x i)^p := by
  by_cases hdet : (∏ i,x i) ≤ ∏ i,y i
  · exact from_half hp hp' x y hx hy htrace hpurity hdet hhalf
  let a := pairs x-pairs y
  let b := triples x-triples y
  let c := (∏ i,x i)-(∏ i,y i)
  have ha : 0 ≤ a := pairs_order x y htrace hpurity
  have hc : 0 ≤ c := sub_nonneg.mpr (le_of_not_ge hdet)
  apply SpectrumCrossing.compare (by norm_num) hp hp' x y hx hy hhalf
  refine ⟨0,le_rfl,?_⟩
  intro t ht
  have hn : 0 ≤ a*t^2+b*t+c := by
    rcases hcases.resolve_left hdet with hb | hd
    · exact add_nonneg (add_nonneg (mul_nonneg ha (sq_nonneg t)) (mul_nonneg (sub_nonneg.mpr hb) ht.le)) hc
    · change b^2 ≤ 4*a*c at hd
      rcases ha.eq_or_lt with hz|hpos
      · rw [← hz, mul_zero, zero_mul] at hd
        have hb : b=0 := by nlinarith [sq_nonneg b]
        simpa only [← hz,hb,zero_mul,zero_add] using hc
      · have hmul : 0 ≤ (4*a)*(a*t^2+b*t+c) := by nlinarith only [sq_nonneg (2*a*t+b),hd]
        exact nonneg_of_mul_nonneg_right hmul (by positivity : 0 < 4*a)
  have he : shifted x t-shifted y t = a*t^2+b*t+c := shifted_sub x y htrace t
  exact mul_nonneg (by linarith) (sub_nonneg.mpr (sum_log_le hy hx ht (by linarith)))

/-- The same criterion on the natural product index of a two-qubit output. -/
theorem two_qubit {p : ℝ} (hp : 1/2<p) (hp' : p<1) (x y : Fin 2 × Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (htx : (∑ i, x i) = 1) (hty : (∑ i, y i) = 1)
    (hpurity : (∑ i,(x i)^2) ≤ ∑ i,(y i)^2) (hdet : (∏ i,x i) ≤ ∏ i,y i)
    (hhalf : (∑ i,Real.sqrt (y i)) ≤ ∑ i,Real.sqrt (x i)) :
    (∑ i,(y i)^p) ≤ ∑ i,(x i)^p := by
  let e : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin (2*2)).symm
  have shift (f : Fin 2 × Fin 2 → ℝ) : (∑ i, f (e i)) = ∑ i, f i := e.sum_comp f
  have mult (f : Fin 2 × Fin 2 → ℝ) : (∏ i, f (e i)) = ∏ i,f i := e.prod_comp f
  have h := from_half hp hp' (fun i => x (e i)) (fun i => y (e i))
    (fun i => hx _) (fun i => hy _) ((shift x).trans (htx.trans (hty.symm.trans (shift y).symm)))
    (by simpa only [shift (fun i => (x i)^2),shift (fun i => (y i)^2)] using hpurity)
    (by simpa only [mult x,mult y] using hdet)
    (by simpa only [← Real.sqrt_eq_rpow,shift (fun i => Real.sqrt (x i)),shift (fun i => Real.sqrt (y i))] using hhalf)
  simpa only [shift (fun i => (x i)^p),shift (fun i => (y i)^p)] using h

end Renyi.SpectrumQuartic
