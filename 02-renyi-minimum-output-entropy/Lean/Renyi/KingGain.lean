import Renyi.KingRoots
import Renyi.KingScalar

/-! Transfer of the scalar logarithmic comparison to the fractional matrix
moment in King's two-by-two inequality. -/
noncomputable section
namespace Renyi.KingGain
open Matrix Renyi.FangIntegral
open scoped BigOperators

theorem weighted_gain {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1<p) (hp' : p<2)
    (c m y z : ι → ℝ) (hy : ∀ i, 0≤y i) (hz : ∀ i, 0≤z i) (hps : ∀ i, m i^2 ≤ y i*z i)
    (hk : ∀ t : ℝ, 0<t → 0 ≤ ∑ i, c i * KingScalar.kernel t (m i) (y i) (z i)) :
    0 ≤ ∑ i, c i * gain p (m i) (y i) (z i) := by
  have h := moment_nonneg_of_log_nonpos hp hp'
    (fun i : ι × Fin 4 => c i.1 * signs i.2)
    (fun i => values (m i.1) (y i.1) (z i.1) i.2)
    (fun i => values_nonneg (hy _) (hz _) (hps _) _) ?_ ?_
  · simpa only [Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,values_power] using h
  · simp only [Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,
      values_trace (hy _) (hz _) (hps _),mul_zero,Finset.sum_const_zero]
  · intro t ht
    have h := hk t ht
    simp only [KingScalar.kernel,mul_neg,Finset.sum_neg_distrib,Left.nonneg_neg_iff] at h
    simpa only [Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,values_log (hy _) (hz _) (hps _) ht] using h

theorem gain_antitone {p m y z Y Z : ℝ} (hp : 1<p) (hp' : p<2)
    (hy : 0≤y) (hz : 0≤z) (hps : m^2≤y*z) (hY : y≤Y) (hZ : z≤Z) :
    gain p m Y Z ≤ gain p m y z := by
  have h := weighted_gain hp hp' ![1,-1] (fun _ : Fin 2 => m) ![y,Y] ![z,Z]
    (by intro i; fin_cases i <;> simp; exact hy; exact hy.trans hY)
    (by intro i; fin_cases i <;> simp; exact hz; exact hz.trans hZ)
    (by intro i; fin_cases i <;> simp; exact hps; exact hps.trans (mul_le_mul hY hZ hz (hy.trans hY)))
    (by
      intro t ht
      have h := KingScalar.kernel_antitone ht hy hz hps hY hZ
      simpa [Fin.sum_univ_succ] using sub_nonneg.mpr h)
  simpa [Fin.sum_univ_succ,sub_nonneg] using h

theorem gain_convex {p : ℝ} (hp : 1<p) (hp' : p<2) :
    ConvexOn ℝ KingScalar.domain (fun v => gain p 1 v.1 v.2) := by
  refine ⟨KingScalar.convex_domain,?_⟩
  intro v hv w hw a b ha hb hab
  let mix := a • v + b • w
  have hmix : mix ∈ KingScalar.domain := KingScalar.convex_domain hv hw ha hb hab
  let Y : Fin 3 → ℝ := ![v.1,w.1,mix.1]
  let Z : Fin 3 → ℝ := ![v.2,w.2,mix.2]
  have hy (i : Fin 3) : 0 ≤ Y i := by
    fin_cases i <;> simp [Y]; exact hv.1; exact hw.1; exact hmix.1
  have hz (i : Fin 3) : 0 ≤ Z i := by
    fin_cases i <;> simp [Z]; exact hv.2.1; exact hw.2.1; exact hmix.2.1
  have hps (i : Fin 3) : (1 : ℝ)^2 ≤ Y i * Z i := by
    fin_cases i <;> simp [Y,Z]; exact hv.2.2; exact hw.2.2; exact hmix.2.2
  have hh := weighted_gain hp hp' ![a,b,-1] (fun _ : Fin 3 => 1) Y Z hy hz hps
    (by
      intro t ht
      have h := (KingScalar.kernel_convex ht).2 hv hw ha hb hab
      change KingScalar.kernel t 1 mix.1 mix.2 ≤ a * _ + b * _ at h
      simp [Y,Z,Fin.sum_univ_succ]
      linarith)
  change gain p 1 mix.1 mix.2 ≤ a * _ + b * _
  simp [Y,Z,Fin.sum_univ_succ] at hh
  linarith

end Renyi.KingGain
