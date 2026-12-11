import Renyi.UnitalCoefficients
import Renyi.UnitalExtremal

/-! Kraus coefficients in the bases of maximal transition probability. -/
noncomputable section
namespace Renyi.UnitalForm
open Matrix RenyiChannels Renyi.HalfOrder
open scoped Matrix ComplexOrder MatrixOrder

def axis (C : Channel Qubit Qubit) : ℝ := (cf C 0 0 0 0).re

def cross01 (C : Channel Qubit Qubit) := cf C 0 1 0 1
def cross10 (C : Channel Qubit Qubit) := cf C 1 0 0 1

def complexNormal (a : ℝ) (c d : ℂ) (X : QMat) : QMat :=
  !![(a:ℂ)*X 0 0 + (1-a:ℂ)*X 1 1, c*X 0 1 + star d*X 1 0;
     d*X 0 1 + star c*X 1 0, (1-a:ℂ)*X 0 0 + (a:ℂ)*X 1 1]

theorem cf00_axis (C : Channel Qubit Qubit) : cf C 0 0 0 0 = (axis C : ℂ) := by
  unfold axis
  rw [cf_diag,Complex.ofReal_re]

theorem diagonal_coefficients (C : Channel Qubit Qubit) (hC : C.apply 1=1) :
    cf C 1 1 0 0 = (1-axis C:ℂ) ∧ cf C 0 0 1 1 = (1-axis C:ℂ) ∧ cf C 1 1 1 1 = (axis C:ℂ) := by
  have h1 := cf_trace C 0 0
  have h2 := cf_unit C hC 0 0
  have h3 := cf_trace C 1 1
  simp only [cf00_axis,one_apply_eq] at h1 h2 h3
  exact ⟨by linear_combination h1,by linear_combination h2,by linear_combination h3-h2⟩

theorem axis_canonical (C : Channel Qubit Qubit) (hC : C.apply 1=1)
    (hm : ∀ R S : QUnit,score C R.val S.val ≤ score C 1 1) :
    ∀ X, C.apply X=complexNormal (axis C) (cross01 C) (cross10 C) X := by
  have m0 : score C 1 1 = (cf C 0 0 0 0).re := by
    rw [cf_diag,Complex.ofReal_re]
    simp only [score,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have h0 : cf C 1 0 0 0 = 0 := max_diagonal (outGram_psd C) (by
    intro W
    rw [← score_outGram]
    change score C 1 W.val ≤ (cf C 0 0 0 0).re
    rw [←m0]
    exact hm 1 W)
  have h1 : cf C 0 0 0 1 = 0 := max_diagonal (inGram_psd C) (by
    intro W
    rw [← score_inGram]
    change score C W.val 1 ≤ (cf C 0 0 0 0).re
    rw [←m0]
    exact hm W 1)
  have h0' : cf C 0 1 0 0 = 0 := by rw [← cf_star,h0,star_zero]
  have h1' : cf C 0 0 1 0 = 0 := by rw [← cf_star,h1,star_zero]
  have h2 : cf C 1 0 1 1 = 0 := by simpa [h0,one_apply] using cf_unit C hC 1 0
  have h2' : cf C 0 1 1 1 = 0 := by rw [← cf_star,h2,star_zero]
  have h3 : cf C 1 1 0 1 = 0 := by simpa [h1,one_apply] using cf_trace C 0 1
  have h3' : cf C 1 1 1 0 = 0 := by rw [← cf_star,h3,star_zero]
  obtain ⟨hd1,hd2,hd3⟩ := diagonal_coefficients C hC
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cf_apply,Fin.sum_univ_two,complexNormal,cross01,cross10,cf_star,cf00_axis,
      h0,h0',h1,h1',h2,h2',h3,h3',hd1,hd2,hd3] <;> ring

private theorem cf_bound (C : Channel Qubit Qubit) (a b i j : Fin 2) :
    2*‖cf C a b i j‖ ≤ (cf C a a i i).re + (cf C b b j j).re := by
  simp only [cf_diag,Complex.ofReal_re,← Finset.sum_add_distrib]
  calc 2*‖cf C a b i j‖ ≤ 2*∑ m, ‖C.K m a i * star (C.K m b j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
       _ = ∑ m, 2*(‖C.K m a i‖*‖C.K m b j‖) := by simp [Finset.mul_sum]
       _ ≤ _ := by
          apply Finset.sum_le_sum
          intro m _
          nlinarith [sq_nonneg (‖C.K m a i‖-‖C.K m b j‖)]

theorem cross_bounds (C : Channel Qubit Qubit) (hC : C.apply 1=1) :
    ‖cross01 C‖ ≤ axis C ∧ ‖cross10 C‖ ≤ 1-axis C := by
  obtain ⟨hd1,hd2,hd3⟩ := diagonal_coefficients C hC
  have ha := cf_bound C 0 1 0 1
  have hb := cf_bound C 1 0 0 1
  simp only [cf00_axis,hd1,hd2,hd3,Complex.sub_re,Complex.one_re,Complex.ofReal_re] at ha hb
  exact ⟨by dsimp [cross01]; linarith,by dsimp [cross10]; linarith⟩

end Renyi.UnitalForm
