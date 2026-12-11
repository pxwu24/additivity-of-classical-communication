import Renyi.UnitalMax

/-! Coordinate and trace identities for qubit Kraus operators. -/
noncomputable section
namespace Renyi.UnitalForm
open Matrix RenyiChannels Renyi.HalfOrder
open scoped Matrix ComplexOrder

def cf (C : Channel Qubit Qubit) (a b i j : Fin 2) : ℂ := ∑ m, C.K m a i * star (C.K m b j)

theorem cf_star (C : Channel Qubit Qubit) (a b i j : Fin 2) :
    star (cf C a b i j) = cf C b a j i := by simp [cf,mul_comm]

theorem cf_diag (C : Channel Qubit Qubit) (a i : Fin 2) :
    cf C a a i i = (∑ m, (‖C.K m a i‖ ^ 2 : ℝ) : ℝ) := by
  push_cast
  apply Finset.sum_congr rfl
  intro m _
  rw [show star (C.K m a i) = (starRingEnd ℂ) (C.K m a i) from rfl,Complex.mul_conj,← Complex.sq_norm]
  norm_cast

theorem cf_apply (C : Channel Qubit Qubit) (X : QMat) (a b : Fin 2) :
    C.apply X a b = ∑ i, ∑ j, X i j * cf C a b i j := by
  simp only [Channel.apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,cf,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [Fin.sum_univ_two,Finset.sum_add_distrib]
  ring_nf
  simp only [mul_comm,mul_assoc]

theorem cf_unit (C : Channel Qubit Qubit) (hC : C.apply 1=1) (a b : Fin 2) :
    cf C a b 0 0 + cf C a b 1 1 = (1:QMat) a b := by
  have hh := congrFun (congrFun hC a) b
  simpa [cf_apply,Fin.sum_univ_two] using hh

theorem cf_trace (C : Channel Qubit Qubit) (i j : Fin 2) :
    cf C 0 0 i j + cf C 1 1 i j = (1:QMat) j i := by
  have hh := congrFun (congrFun C.complete j) i
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    Finset.sum_add_distrib,cf,mul_comm] using hh

def outGram (C : Channel Qubit Qubit) : QMat := fun a b => cf C a b 0 0

def inGram (C : Channel Qubit Qubit) : QMat := fun i j => cf C 0 0 j i

private def firstColumn (C : Channel Qubit Qubit) : Matrix (Fin 2) C.env.ι ℂ := fun i m => C.K m i 0
private def firstRow (C : Channel Qubit Qubit) : Matrix C.env.ι (Fin 2) ℂ := fun m i => C.K m 0 i

theorem outGram_psd (C : Channel Qubit Qubit) : (outGram C).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (firstColumn C)

theorem inGram_psd (C : Channel Qubit Qubit) : (inGram C).PosSemidef := by
  convert Matrix.posSemidef_conjTranspose_mul_self (firstRow C) using 1
  ext i j
  simp [inGram,cf,firstRow,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]

theorem score_outGram (C : Channel Qubit Qubit) (W : QUnit) : score C 1 W.val = ((W.valᴴ*outGram C*W.val) 0 0).re := by
  rw [show outGram C = firstColumn C * (firstColumn C)ᴴ from rfl]
  have e : W.valᴴ*(firstColumn C*(firstColumn C)ᴴ)*W.val = (W.valᴴ*firstColumn C)*(W.valᴴ*firstColumn C)ᴴ := by simp [Matrix.mul_assoc]
  rw [e,score,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [firstColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem score_inGram (C : Channel Qubit Qubit) (W : QUnit) : score C W.val 1 = ((W.valᴴ*inGram C*W.val) 0 0).re := by
  have e : inGram C = (firstRow C)ᴴ*firstRow C := by
    ext i j
    simp [inGram,cf,firstRow,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]
  rw [e,show W.valᴴ*((firstRow C)ᴴ*firstRow C)*W.val=(firstRow C*W.val)ᴴ*(firstRow C*W.val) by simp [Matrix.mul_assoc],score,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [firstRow,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.sq_norm,Complex.normSq_apply]
  ring

end Renyi.UnitalForm
