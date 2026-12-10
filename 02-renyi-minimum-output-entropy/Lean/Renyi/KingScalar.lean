import Renyi.FangAggregation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Scalar logarithmic kernel in King's positive two-by-two compression theorem

The arguments m, y, z are respectively the off-diagonal entry and the
two diagonal entries. Positive semidefiniteness is y,z ≥ 0 and m² ≤ yz. -/
noncomputable section
namespace Renyi.KingScalar

open scoped BigOperators
open Set

/-- Exterior coordinates for a positive two-by-two matrix with off-diagonal entry one. -/
def domain : Set (ℝ × ℝ) := {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ 1 ≤ v.1 * v.2}

def kernel (t m y z : ℝ) : ℝ := -Real.log (1 - m^2 / ((t+y)*(t+z)))

/-- Joint convexity of (x,z) ↦ 1/(xz) on the strictly positive orthant,
by concavity of log and convexity of exp. -/
private theorem inv_prod_mix {x z X Z a b : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hX : 0 < X) (hZ : 0 < Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    1 / ((a*x+b*X)*(a*z+b*Z)) ≤ a*(1/(x*z)) + b*(1/(X*Z)) := by
  have positive {u v : ℝ} (hu : 0<u) (hv : 0<v) : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with h | h
    · have hb1 : b=1 := by linarith
      simp [←h,hb1,hv]
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
  have L := strictConcaveOn_log_Ioi.concaveOn.2 (show x ∈ Set.Ioi 0 from hx) hX ha hb hab
  have R := strictConcaveOn_log_Ioi.concaveOn.2 (show z ∈ Set.Ioi 0 from hz) hZ ha hb hab
  simp only [smul_eq_mul] at L R
  have ex (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      Real.exp (-(Real.log u + Real.log v)) = 1/(u*v) := by
    rw [Real.exp_neg,Real.exp_add,Real.exp_log hu,Real.exp_log hv,one_div]
  have e := convexOn_exp.2 (Set.mem_univ (-(Real.log x + Real.log z)))
    (Set.mem_univ (-(Real.log X + Real.log Z))) ha hb hab
  simp only [smul_eq_mul] at e
  rw [← ex _ _ (positive hx hX) (positive hz hZ), ← ex _ _ hx hz, ← ex _ _ hX hZ]
  exact (Real.exp_le_exp.mpr (by linarith)).trans e

private theorem components_pos {v : ℝ × ℝ} (hv : v ∈ domain) : 0 < v.1 ∧ 0 < v.2 := by
  obtain ⟨h1,h2,h3⟩ := hv
  exact ⟨lt_of_le_of_ne h1 (by intro e; rw [←e,zero_mul] at h3; norm_num at h3),
    lt_of_le_of_ne h2 (by intro e; rw [←e,mul_zero] at h3; norm_num at h3)⟩

theorem convex_domain : Convex ℝ domain := by
  intro v hv w hw a b ha hb hab
  obtain ⟨h1,h2⟩ := components_pos hv
  obtain ⟨h3,h4⟩ := components_pos hw
  have positive {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with h | h
    · have hb1 : b=1 := by linarith
      simp [←h,hb1,hv]
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
  have h5 := positive h1 h3
  have h6 := positive h2 h4
  refine ⟨h5.le,h6.le,(div_le_one (mul_pos h5 h6)).mp ?_⟩
  refine (inv_prod_mix h1 h2 h3 h4 ha hb hab).trans ?_
  have A := mul_le_mul_of_nonneg_left ((div_le_one (mul_pos h1 h2)).mpr hv.2.2) ha
  have B := mul_le_mul_of_nonneg_left ((div_le_one (mul_pos h3 h4)).mpr hw.2.2) hb
  linarith

private theorem shifted {t m y z : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : m^2 ≤ y*z) : m^2 < (t+y)*(t+z) := by
  nlinarith [mul_nonneg ht.le hy, mul_nonneg ht.le hz, sq_pos_of_pos ht]

/-- Increasing the two diagonal entries decreases the scalar kernel. -/
theorem kernel_antitone {t m y z y' z' : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hps : m^2 ≤ y*z) (hy' : y ≤ y') (hz' : z ≤ z') :
    kernel t m y' z' ≤ kernel t m y z := by
  have hden : 0 < (t+y)*(t+z) := mul_pos (by linarith) (by linarith)
  have hcmp : (t+y)*(t+z) ≤ (t+y')*(t+z') :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hd := div_le_div_of_nonneg_left (sq_nonneg m) hden hcmp
  have hp : 0 < 1-m^2/((t+y)*(t+z)) := sub_pos.mpr ((div_lt_one hden).mpr (shifted ht hy hz hps))
  exact neg_le_neg (Real.log_le_log hp (by linarith))

/-- For a fixed shift, the kernel at unit off-diagonal entry is jointly
convex on its positive-semidefinite domain. -/
theorem kernel_convex {t : ℝ} (ht : 0 < t) :
    ConvexOn ℝ domain (fun v => kernel t 1 v.1 v.2) := by
  refine ⟨convex_domain,?_⟩
  intro v hv w hw a b ha hb hab
  let A := 1/((t+v.1)*(t+v.2))
  let B := 1/((t+w.1)*(t+w.2))
  have pos {v : ℝ×ℝ} (h : v ∈ domain) : 0 < 1-1/((t+v.1)*(t+v.2)) := by
    have k := shifted (m:=1) ht h.1 h.2.1 (by simpa using h.2.2)
    apply sub_pos.mpr ((div_lt_one (mul_pos (by linarith [h.1]) (by linarith [h.2.1]))).mpr ?_)
    simpa only [one_pow] using k
  have hA : 0 < 1-A := pos hv
  have hB : 0 < 1-B := pos hw
  have L := strictConcaveOn_log_Ioi.concaveOn.2 (show 1-A ∈ Set.Ioi 0 from hA) hB ha hb hab
  simp only [smul_eq_mul] at L
  have hm := inv_prod_mix (show 0 < t+v.1 by linarith [hv.1]) (show 0 < t+v.2 by linarith [hv.2.1])
    (show 0 < t+w.1 by linarith [hw.1]) (show 0 < t+w.2 by linarith [hw.2.1]) ha hb hab
  have shift (u v : ℝ) : a*(t+u)+b*(t+v) = t+(a*u+b*v) := by nlinarith [congrArg (fun k : ℝ => k*t) hab]
  rw [shift,shift] at hm
  change _ ≤ a*A+b*B at hm
  have hmix : 0 < a*(1-A)+b*(1-B) := by
    rcases ha.eq_or_lt with h | h
    · have hb1 : b=1 := by linarith
      simp [←h,hb1,hB]
    · exact add_pos_of_pos_of_nonneg (mul_pos h hA) (mul_nonneg hb hB.le)
  have hlog := Real.log_le_log hmix
    (show a*(1-A)+b*(1-B) ≤ 1-1/((t+(a*v.1+b*w.1))*(t+(a*v.2+b*w.2))) by linarith)
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,kernel,one_pow]
  change _ ≤ a * -Real.log (1-A) + b * -Real.log (1-B)
  linarith

end Renyi.KingScalar
