import Renyi.KingHadamard
import Renyi.KingNormalization
import Renyi.KingLogarithms
import Renyi.KingRows

/-! Positive-block logarithmic pinching. Normalizing diagonal blocks to the
identity turns the Schur complement into I-UU*. Hadamard bounds its
determinant by its diagonal product. Each diagonal entry obeys a weighted
row Cauchy–Schwarz estimate because the original off-diagonal is diagonal. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace Renyi.KingPinching
open Matrix
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A pointwise shifted log-determinant comparison with independent scalar
positive blocks. A and C here already include the positive resolvent shift. -/
theorem diagonal_logdet_ratio_le {A C : Matrix d d ℂ} (hA : A.PosDef) (hC : C.PosDef)
    (b : d → ℝ) (hW : (fromBlocks A (diagonal (fun i => (b i : ℂ))) (diagonal (fun i => (b i : ℂ))) C).PosDef) :
    Real.log (fromBlocks A (diagonal (fun i => (b i : ℂ))) (diagonal (fun i => (b i : ℂ))) C).det.re -
      Real.log A.det.re - Real.log C.det.re ≤
    ∑ i, (Real.log ((A i i).re * (C i i).re - (b i)^2) - Real.log (A i i).re - Real.log (C i i).re) := by
  let P := (HermitianMat.sqrt (⟨A,hA.isHermitian⟩ : HermitianMat d ℂ)).mat
  let Q := (HermitianMat.sqrt (⟨C,hC.isHermitian⟩ : HermitianMat d ℂ)).mat
  let Y := diagonal (fun i => (b i : ℂ))
  let U := P⁻¹ * Y * Q⁻¹
  let F := (1 : Matrix d d ℂ)-U*Uᴴ
  let W := fromBlocks A Y Y C
  obtain ⟨hF,hdet⟩ := KingNormalization.whitened_schur hA hC b hW
  change F.PosDef at hF
  change W.det = A.det*C.det*F.det at hdet
  rw [KingLogarithms.log_ratio hA.det_pos hC.det_pos hF.det_pos hdet]
  refine (KingHadamard.logdet_le_sum hF).trans (Finset.sum_le_sum fun i _ => ?_)
  have hei : (F i i).re = 1-((U*Uᴴ) i i).re := by simp [F]
  apply KingLogarithms.log_diagonal_bound (Complex.pos_iff.mp (hF.diag_pos (i:=i))).1
    (Complex.pos_iff.mp (hA.diag_pos (i:=i))).1 (Complex.pos_iff.mp (hC.diag_pos (i:=i))).1 hei
  exact KingRows.inverse_sqrt_row_bound A C hA hC b i

end Renyi.KingPinching
