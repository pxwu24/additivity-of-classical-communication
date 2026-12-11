import Renyi.GeneralInput
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Two rotations that successively remove the off-diagonal Bloch coordinates. -/
noncomputable section
namespace Renyi.QubitRotations
open Matrix
open scoped Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev U₂ := Matrix.unitaryGroup (Fin 2) ℂ

def X : M := !![0,1;1,0]
def Y : M := !![0,-Complex.I;Complex.I,0]
def coordinate (A r : M) : ℝ := (A*r).trace.re
def act (u r : M) : M := u*r*uᴴ

private def rotX (t : ℝ) : M :=
  !![(Real.cos t:ℂ), Complex.I*(Real.sin t:ℂ); Complex.I*(Real.sin t:ℂ), (Real.cos t:ℂ)]
private def rotY (t : ℝ) : M :=
  !![(Real.cos t:ℂ), (Real.sin t:ℂ); -(Real.sin t:ℂ), (Real.cos t:ℂ)]

private theorem unitX (t : ℝ) : rotX t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rotX,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
      -Complex.ofReal_cos,-Complex.ofReal_sin] <;> nlinarith [Real.sin_sq_add_cos_sq t]

private theorem unitY (t : ℝ) : rotY t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rotY,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
      -Complex.ofReal_cos,-Complex.ofReal_sin] <;> nlinarith [Real.sin_sq_add_cos_sq t]

private theorem commX (t : ℝ) : Commute (rotX t) X := by
  show _ * _ = _ * _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX,X,Matrix.mul_apply,Fin.sum_univ_two]

private theorem commY (t : ℝ) : Commute (rotY t) Y := by
  show _ * _ = _ * _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotY,Y,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem invariant (u : U₂) {A : M} (h : Commute (u : M) A) (r : M) :
    coordinate A (act (u : M) r) = coordinate A r := by
  have he : A*act (u:M) r = (u:M)*(A*r)*(u:M)ᴴ := by
    rw [act,← Matrix.mul_assoc,← Matrix.mul_assoc,← h.eq,Matrix.mul_assoc (u:M) A r]
  rw [coordinate,he,Matrix.trace_mul_cycle,show (u:M)ᴴ*(u:M)=1 from Unitary.coe_star_mul_self u,Matrix.one_mul]
  rfl

private theorem changes_sign {f : ℝ → ℝ} (hf : Continuous f) (he : f (Real.pi/2) = -f 0) :
    ∃ t, f t = 0 := by
  by_cases h : 0 ≤ f 0
  · exact intermediate_value_univ (Real.pi/2) 0 hf (show 0 ∈ Set.Icc (f (Real.pi/2)) (f 0) by
      exact ⟨by rw [he]; linarith, h⟩)
  · exact intermediate_value_univ 0 (Real.pi/2) hf (show 0 ∈ Set.Icc (f 0) (f (Real.pi/2)) by
      exact ⟨le_of_not_ge h, by rw [he]; linarith⟩)

private theorem conjugate_hermitian (r u : M) (hr : r.IsHermitian) : (act u r).IsHermitian := by
  exact isHermitian_mul_mul_conjTranspose u hr

theorem coordinate_X {r : M} (hr : r.IsHermitian) : coordinate X r = 2*(r 0 1).re := by
  simp [coordinate,X,Matrix.trace,Matrix.vecMul,dotProduct,Fin.sum_univ_two,← hr.apply 1 0]
  ring

theorem coordinate_Y {r : M} (hr : r.IsHermitian) : coordinate Y r = -2*(r 0 1).im := by
  simp [coordinate,Y,Matrix.trace,Matrix.vecMul,dotProduct,Fin.sum_univ_two,← hr.apply 1 0,Complex.mul_re]
  ring

/-- Rotate about X so that the Y coordinate vanishes and the X coordinate is preserved. -/
theorem balanceX (r : M) (hr : r.IsHermitian) :
    ∃ u : U₂, Commute (u:M) X ∧ ((act (u:M) r) 0 1).im = 0 ∧
      ((act (u:M) r) 0 1).re = (r 0 1).re := by
  let f := fun t => ((act (rotX t) r) 0 1).im
  have hf : Continuous f := by
    simp only [f,act,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,rotX]
    fun_prop
  have he : f (Real.pi/2) = -f 0 := by
    simp [f,act,rotX,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two, ← hr.apply 1 0,
      Complex.mul_im,Complex.mul_re]
  obtain ⟨t,ht⟩ := changes_sign hf he
  let u : U₂ := ⟨rotX t,unitX t⟩
  have hrot := invariant u (commX t) r
  rw [coordinate_X (conjugate_hermitian r _ hr),coordinate_X hr] at hrot
  exact ⟨u,commX t,ht,by linarith⟩

/-- Once the Y coordinate vanishes, a rotation about Y diagonalizes the state. -/
theorem diagonalizeY (r : M) (hr : r.IsHermitian) (hy : (r 0 1).im=0) :
    ∃ u : U₂, Commute (u:M) Y ∧
      act (u:M) r = Matrix.diagonal (fun i => act (u:M) r i i) := by
  let f := fun t => ((act (rotY t) r) 0 1).re
  have hf : Continuous f := by
    simp only [f,act,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,rotY]
    fun_prop
  have he : f (Real.pi/2) = -f 0 := by
    simp [f,act,rotY,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two, ← hr.apply 1 0]
  obtain ⟨t,ht⟩ := changes_sign hf he
  let u : U₂ := ⟨rotY t,unitY t⟩
  have hrot := invariant u (commY t) r
  have hs := conjugate_hermitian r (u:M) hr
  rw [coordinate_Y hs,coordinate_Y hr,hy] at hrot
  have h01 : act (u:M) r 0 1 = 0 := Complex.ext ht (by simpa using (show (act (u:M) r 0 1).im=0 by linarith))
  have h10 : act (u:M) r 1 0 = 0 := by rw [← hs.apply 1 0,h01,star_zero]
  refine ⟨u,commY t,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01,h10]

/-- Arbitrary Hermitian qubit matrices admit a diagonalizing unitary. -/
theorem diagonalize (r : M) (hr : r.IsHermitian) :
    ∃ u : U₂, act (u:M) r = Matrix.diagonal (fun i => (hr.eigenvalues i : ℂ)) := by
  refine ⟨star hr.eigenvectorUnitary,?_⟩
  exact hr.conjStarAlgAut_star_eigenvectorUnitary

end Renyi.QubitRotations
