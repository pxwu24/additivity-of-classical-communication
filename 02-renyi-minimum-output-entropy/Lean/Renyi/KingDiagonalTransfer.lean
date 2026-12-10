import Renyi.KingTransfer

/-! From the log-determinant comparison for a strictly positive block matrix
to the fractional moment inequality for a semidefinite matrix, including
singular cross blocks. The regularization here is the exact identity shift. -/
noncomputable section
namespace Renyi.KingTransfer
open Matrix RenyiAntinorm Renyi.AudenaertScalar OAI.GAD
open scoped ComplexOrder BigOperators Matrix MatrixOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev cross (b : d → ℝ) : Matrix d d ℂ := diagonal fun i => (b i : ℂ)

/-- The logarithmic statement needed only for positive definite inputs. -/
def DiagonalLogdet : Prop :=
  ∀ (A C : Matrix d d ℂ) (b : d → ℝ), A.PosDef → C.PosDef →
    (fromBlocks A (cross b) (cross b) C).PosDef →
    Real.log (fromBlocks A (cross b) (cross b) C).det.re - Real.log A.det.re - Real.log C.det.re ≤
      ∑ i, (Real.log ((A i i).re*(C i i).re-(b i)^2) - Real.log (A i i).re - Real.log (C i i).re)

private theorem ofReal_re_eq_nonneg (z : ℂ) (hz : 0 ≤ z) : (z.re : ℂ) = z :=
  Complex.ext rfl (Complex.nonneg_iff.mp hz).2

private theorem log_shift_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (h : A.PosSemidef) (r : ℝ) (hr : 0 ≤ r) :
    logDetShift r A = Real.log (1+r • A).det.re := by
  have hdet := ((PosDef.one.add_posSemidef (h.smul hr)).posSemidef).det_nonneg
  unfold logDetShift
  rw [← ofReal_re_eq_nonneg _ hdet,Complex.norm_of_nonneg (Complex.nonneg_iff.mp hdet).1]
  simp

omit [Fintype d] in
theorem paired_minor_psd (A C : Matrix d d ℂ) (b : d → ℝ) (hA : A.PosSemidef)
    (hC : C.PosSemidef) (h : (fromBlocks A (cross b) (cross b) C).PosSemidef) (i : d) :
    (symm (A i i).re (b i) (C i i).re).PosSemidef := by
  let f : Fin 2 → d ⊕ d := ![Sum.inl i,Sum.inr i]
  have he : symm (A i i).re (b i) (C i i).re = (fromBlocks A (cross b) (cross b) C).submatrix f f := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [Renyi.AudenaertScalar.symm,submatrix,f,cross,
      ofReal_re_eq_nonneg _ (hA.diag_nonneg (i := i)),ofReal_re_eq_nonneg _ (hC.diag_nonneg (i := i))]
  rw [he]
  exact h.submatrix f

theorem diagonal_lower {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (A C : Matrix d d ℂ) (b : d → ℝ) (hA : A.PosSemidef) (hC : C.PosSemidef)
    (h : (fromBlocks A (cross b) (cross b) C).PosSemidef)
    (hk : DiagonalLogdet (d := d)) :
    (∑ i, (trPower p (symm (A i i).re (b i) (C i i).re) - ((A i i).re)^p - ((C i i).re)^p)) ≤
      trPower p (fromBlocks A (cross b) (cross b) C) - trPower p A - trPower p C := by
  have hK := paired_minor_psd A C b hA hC h
  apply diagonal_power_gap_of_log_gap hp hp' A C _ _ b _ hA hC h hK
    (fun i => (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1)
    (fun i => (Complex.nonneg_iff.mp (hC.diag_nonneg (i := i))).1)
  · simp [trace,diag,Fintype.sum_sum_type]
  · intro r hr
    have hblock : fromBlocks (1+r • A) (cross (fun i => r*b i)) (cross (fun i => r*b i))
        (1+r • C) = 1+r • (fromBlocks A (cross b) (cross b) C) := by
      ext i j
      rcases i with i|i <;> rcases j with j|j <;>
        simp [cross,one_apply,diagonal_apply,apply_ite,Complex.real_smul] <;>
        split_ifs <;> simp_all
    have hv := hk (1+r • A) (1+r • C) (fun i => r*b i)
      (PosDef.one.add_posSemidef (hA.smul hr.le))
      (PosDef.one.add_posSemidef (hC.smul hr.le))
      (hblock ▸ PosDef.one.add_posSemidef (h.smul hr.le))
    rw [hblock] at hv
    rw [log_shift_eq h r hr.le,log_shift_eq hA r hr.le,log_shift_eq hC r hr.le]
    apply hv.trans
    apply Finset.sum_le_sum
    intro i _
    rw [log_shift_eq (hK i) r hr.le]
    simp [Matrix.det_fin_two,Renyi.AudenaertScalar.symm,Complex.real_smul,Complex.mul_re,pow_two]
end Renyi.KingTransfer
