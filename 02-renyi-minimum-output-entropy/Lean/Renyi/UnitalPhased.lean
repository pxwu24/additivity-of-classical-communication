import Renyi.UnitalCanonCore
import Renyi.QubitPhases

/-! Diagonal phases make the two off-diagonal qubit coefficients real and
nonnegative without changing the maximizing input and measurement ray. -/
noncomputable section
namespace Renyi.UnitalForm
open Matrix RenyiChannels Renyi.HalfOrder
open scoped Matrix ComplexOrder MatrixOrder

def ray : QMat := Matrix.single 0 0 1

theorem score_eq (C : Channel Qubit Qubit) (R S : QUnit) :
    score C R.val S.val = ((S.valᴴ * C.apply (R.val*ray*R.valᴴ) * S.val) 0 0).re := by
  let D := rebase C R S
  have hm : score D 1 1 = (D.apply ray 0 0).re := by
    have hd : D.apply ray 0 0 = cf D 0 0 0 0 := by simp [cf_apply,ray,Fin.sum_univ_two,Matrix.single_apply]
    rw [hd,cf_diag,Complex.ofReal_re]
    simp only [score,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have hh := rebase_score C R S 1 1
  change score D 1 1 = _ at hh
  rw [hm] at hh
  simpa only [D,rebase_apply,mul_one] using hh.symm

def phase (η : ℂ) (h : ‖η‖=1) : QUnit := ⟨Matrix.diagonal ![1,η],by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
  have he : star η * η = 1 := by simpa only [←Complex.star_def,h,Complex.ofReal_one,one_pow] using Complex.conj_mul' η
  change Matrix.diagonal _=Matrix.diagonal _
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp at he ⊢; exact he⟩

private lemma phase_mul {η : ℂ} (h : ‖η‖=1) : star η * η=1 := by
  simpa only [←Complex.star_def,h,Complex.ofReal_one,one_pow] using Complex.conj_mul' η

theorem phased_coordinates (a : ℝ) (c d : ℂ) : ∃ R S : QUnit,
    (∀ X : QMat, S.valᴴ * complexNormal a c d (R.val * X * R.valᴴ) * S.val =
      normal (2*a-1) ‖c‖ ‖d‖ X) ∧ R.val * ray * R.valᴴ = ray ∧ S.val * ray * S.valᴴ = ray := by
  obtain ⟨η,ζ,hη,hζ,hc,hd⟩ := QubitPhases.normalize c d
  have hc' := congrArg star hc
  have hd' := congrArg star hd
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj] at hc' hd'
  have hη' : η * star η=1 := (mul_comm _ _).trans (phase_mul hη)
  have hζ' : ζ * star ζ=1 := (mul_comm _ _).trans (phase_mul hζ)
  refine ⟨phase η hη,phase ζ hζ,?_,?_,?_⟩
  · intro X
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [phase,diagonal_conjTranspose,complexNormal,normal,Matrix.diagonal_mul,Matrix.mul_diagonal]
    · simp only [Complex.star_def] at hη'
      linear_combination ((1-a:ℂ) * X 1 1) * hη'
    · rw [←hc,←hd']
      simp only [Complex.star_def]
      ring
    · rw [←hc',←hd]
      simp only [Complex.star_def]
      ring
    · calc _ = (1-a:ℂ)*X 0 0 + (a:ℂ)*X 1 1 := by
             trans (ζ*star ζ)*((1-a:ℂ)*X 0 0+(a:ℂ)*(η*star η)*X 1 1)
             · simp only [Complex.star_def]; ring
             · rw [hζ',hη']; ring
           _ = _ := by ring
  all_goals ext i j; fin_cases i <;> fin_cases j <;> simp [phase,ray]

end Renyi.UnitalForm
