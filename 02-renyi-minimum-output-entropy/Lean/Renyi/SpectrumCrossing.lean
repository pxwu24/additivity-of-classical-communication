import Renyi.SubunitIntegral

/-! A single crossing of shifted logarithmic determinants propagates a
comparison at one fractional moment to larger moments below one. -/
noncomputable section
namespace Renyi.SpectrumCrossing
open Set MeasureTheory Renyi.SubunitIntegral
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def logTrace (x : ι → ℝ) (t : ℝ) := ∑ i, Real.log (1+x i/t)

private theorem int_one {p : ℝ} (hp : 0<p) (hp' : p<1) (x : ι → ℝ) (hx : ∀ i, 0≤x i) :
    IntegrableOn (fun t => t^(p-1)*logTrace x t) (Ioi 0) ∧
    (∫ t in Ioi 0, t^(p-1)*logTrace x t) = (∑ i,(x i)^p)*normalization p := by
  have he (t : ℝ) : t^(p-1)*logTrace x t = ∑ i,kernel p (x i) t := by
    simp [logTrace,kernel,Finset.mul_sum]
  simp_rw [he]
  exact ⟨integrable_finsetSum _ fun i _ => integrable_kernel hp hp' (hx i),by
    rw [integral_finsetSum _ fun i _ => integrable_kernel hp hp' (hx i)]
    simp only [integral_kernel hp (hx _),Finset.sum_mul]⟩

private def weighted (p : ℝ) (x : ι → ℝ) (y : κ → ℝ) (t : ℝ) : ℝ :=
  t^(p-1)*(logTrace x t-logTrace y t)

private theorem int_diff {p : ℝ} (hp : 0<p) (hp' : p<1) (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i) :
    IntegrableOn (weighted p x y) (Ioi 0) ∧
    (∫ t in Ioi 0, weighted p x y t) = ((∑ i,(x i)^p)-(∑ j,(y j)^p))*normalization p := by
  obtain ⟨ix,ex⟩ := int_one hp hp' x hx
  obtain ⟨iy,ey⟩ := int_one hp hp' y hy
  have he : weighted p x y = (fun t : ℝ => t^(p-1)*logTrace x t) - (fun t : ℝ => t^(p-1)*logTrace y t) := by
    funext t
    simp [weighted,mul_sub]
  rw [he]
  exact ⟨ix.sub iy, by simp only [Pi.sub_apply,sub_mul]; rw [integral_sub ix iy,ex,ey]⟩

private theorem weighted_factor {r p t : ℝ} (ht : 0<t) (x : ι→ℝ) (y : κ→ℝ) :
    weighted p x y t = t^(p-r)*weighted r x y t := by
  rw [weighted,weighted,show p-1=(p-r)+(r-1) by ring,Real.rpow_add ht,mul_assoc]

/-- A nonpositive-to-nonnegative crossing of the log-determinant difference
transfers a lower power-sum bound at r to every p between r and one. -/
theorem compare {r p : ℝ} (hr : 0<r) (hrp : r<p) (hp : p<1)
    (x : ι→ℝ) (y : κ→ℝ) (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i)
    (hbase : (∑ j,(y j)^r) ≤ ∑ i,(x i)^r)
    (hsign : ∃ s : ℝ, 0≤s ∧ ∀ t : ℝ, 0<t →
      (t-s)*((∑ i,Real.log (1+x i/t))-(∑ j,Real.log (1+y j/t))) ≥ 0) :
    (∑ j,(y j)^p) ≤ ∑ i,(x i)^p := by
  obtain ⟨s,hs,h⟩ := hsign
  obtain ⟨ir,er⟩ := int_diff hr (hrp.trans hp) x y hx hy
  obtain ⟨ip,ep⟩ := int_diff (hr.trans hrp) hp x y hx hy
  have ex : 0 ≤ ∫ t in Ioi 0, weighted r x y t := by
    rw [er]
    exact mul_nonneg (sub_nonneg.mpr hbase) (normalization_pos hr (hrp.trans hp)).le
  have comp : ∫ t in Ioi 0, s^(p-r)*weighted r x y t ≤ ∫ t in Ioi 0, weighted p x y t := by
    apply setIntegral_mono_on (ir.const_mul _) ip measurableSet_Ioi
    intro t ht
    rw [weighted_factor (r := r) (p := p) ht]
    rcases lt_trichotomy t s with lt|eq|gt
    · apply mul_le_mul_of_nonpos_right (Real.rpow_le_rpow ht.le lt.le (sub_nonneg.mpr hrp.le))
      apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.le _)
      exact nonpos_of_mul_nonneg_right (h t ht) (sub_neg.mpr lt)
    · rw [eq]
    · apply mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs gt.le (sub_nonneg.mpr hrp.le))
      apply mul_nonneg (Real.rpow_nonneg ht.le _)
      exact nonneg_of_mul_nonneg_right (h t ht) (sub_pos.mpr gt)
  rw [integral_const_mul,ep] at comp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((mul_nonneg (Real.rpow_nonneg hs _) ex).trans comp) (normalization_pos (hr.trans hrp) hp))

/-- If all shifted log determinants are bounded above and a lower moment
has the opposite ordering, the weighted difference vanishes almost everywhere. -/
theorem compare_of_nonpos {r p : ℝ} (hr : 0<r) (hrp : r<p) (hp : p<1)
    (x : ι→ℝ) (y : κ→ℝ) (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i)
    (hbase : (∑ j,(y j)^r) ≤ ∑ i,(x i)^r)
    (hn : ∀ t : ℝ, 0<t → ((∑ i,Real.log (1+x i/t))-(∑ j,Real.log (1+y j/t))) ≤ 0) :
    (∑ j,(y j)^p) ≤ ∑ i,(x i)^p := by
  obtain ⟨ir,er⟩ := int_diff hr (hrp.trans hp) x y hx hy
  obtain ⟨_,ep⟩ := int_diff (hr.trans hrp) hp x y hx hy
  have hn' : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t : ℝ => -weighted r x y t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.le _) (hn t ht))
  have hz : (∫ t in Ioi 0, -weighted r x y t) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn')
    rw [integral_neg,er]
    exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hbase) (normalization_pos hr (hrp.trans hp)).le)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn' ir.neg).mp hz
  have hep : (weighted p x y) =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht hs
    have ht' : weighted r x y t = 0 := neg_eq_zero.mp ht
    change weighted p x y t = 0
    rw [weighted_factor (r := r) (p := p) hs,ht',mul_zero]
  have hev : (∫ t in Ioi 0, weighted p x y t) = 0 := (integral_congr_ae hep).trans (by simp)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (ep.symm.trans hev).ge (normalization_pos (hr.trans hrp) hp))
end Renyi.SpectrumCrossing
