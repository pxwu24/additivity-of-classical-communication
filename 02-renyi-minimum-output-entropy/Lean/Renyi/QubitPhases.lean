import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! Simultaneous removal of two off-diagonal phases by diagonal unitaries. -/
noncomputable section
namespace Renyi.QubitPhases

private def cis (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

private theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem star_cis (x : ℝ) : star (cis x) = cis (-x) := by
  simp [cis,← Complex.exp_conj]

private theorem cancel (w : ℂ) (x y : ℝ) (h : x+y+w.arg=0) :
    cis x * cis y * w = ‖w‖ := by
  have hw : (‖w‖:ℂ)*cis w.arg = w := Complex.norm_mul_exp_arg_mul_I w
  calc
    _ = cis x * cis y * ((‖w‖:ℂ)*cis w.arg) := by rw [hw]
    _ = (‖w‖:ℂ)*cis (x+y+w.arg) := by rw [cis_add,cis_add]; ring
    _ = _ := by simp [h,cis]

/-- The phase choice works even if either prescribed entry vanishes. -/
theorem normalize (c d : ℂ) : ∃ η ζ : ℂ, ‖η‖=1 ∧ ‖ζ‖=1 ∧
    star η*ζ*c=(‖c‖:ℂ) ∧ star η*star ζ*d=(‖d‖:ℂ) := by
  refine ⟨cis ((c.arg+d.arg)/2),cis ((d.arg-c.arg)/2),
    Complex.norm_exp_ofReal_mul_I _,Complex.norm_exp_ofReal_mul_I _,?_,?_⟩
  · rw [star_cis]
    exact cancel c _ _ (by ring)
  · rw [star_cis,star_cis]
    exact cancel d _ _ (by ring)

end Renyi.QubitPhases
