import Renyi.UnitalGeometryCore

/-! Pauli-coordinate sign changes and interpolation of the equatorial coordinates. -/
noncomputable section
namespace Renyi.UnitalGeometry
open Matrix Renyi.UnitalForm
open scoped Matrix

private def S : U2 := ⟨!![1,0;0,Complex.I],by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]⟩
private def Z : U2 := ⟨!![1,0;0,-1],by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]⟩

theorem negative {l u v : ℝ} {r : QMat} (h : Balanced l r (normal l u v)) :
    Balanced l r (normal l (-u) (-v)) := by
  have hh := twist (U:=1) (V:=Z) (by simpa using h : Balanced l (conj 1 r) (normal l u v))
  convert hh using 1
  funext A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conj,Z,normal,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] <;> ring

def AllBalanced (l : ℝ) (F : QMat→QMat) := ∀ (r:QMat), r.IsHermitian → r.trace=1 → Balanced l r F

theorem negate_u {l u v : ℝ} (h : AllBalanced l (normal l u v)) :
    AllBalanced l (normal l (-u) v) := by
  intro r hr ht
  have hh := twist S S (h _ (conj_herm S hr) ((conj_trace S _).trans ht))
  convert hh using 1
  funext A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conj,S,normal,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] <;> ring_nf <;> simp <;> ring

theorem negate_v {l u v : ℝ} (h : AllBalanced l (normal l u v)) :
    AllBalanced l (normal l u (-v)) := by
  intro r hr ht
  simpa using negative ((negate_u h) r hr ht)

/-- Interpolation along a closed real interval, including coincident endpoints. -/
theorem fraction {x a : ℝ} (hx : 0≤x) (hxa : x≤a) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ x=t*a := by
  rcases (hx.trans hxa).eq_or_lt with ha|ha
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  · refine ⟨x/a,div_nonneg hx ha.le,(div_le_one ha).mpr hxa,?_⟩
    rw [div_mul_cancel₀ _ ha.ne']

end Renyi.UnitalGeometry
