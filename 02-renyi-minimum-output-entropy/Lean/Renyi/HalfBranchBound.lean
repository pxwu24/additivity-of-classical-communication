import Renyi.HalfOrder
import Renyi.SchmidtInputs
import Renyi.SplitPlanes

/-! Quantitative estimate after simultaneous triangularization of the two
qubit coefficient matrices, allowing a zero Schmidt weight. -/
namespace Renyi.HalfBranchBound
open Matrix RenyiChannels Renyi.PureOutput Renyi.HalfOrder
open scoped Matrix ComplexOrder BigOperators

def combine {j : Type*} (Y : Matrix (Fin 2) j ℂ) (a b : ℂ) (k : j) : ℂ :=
  a * Y 0 k + b * Y 1 k

theorem coefficient_combine {J P : Basis} (D : Channel J P) (Y : Matrix (Fin 2) J.ι ℂ) (a b : ℂ) :
    coefficient D (combine Y a b) = a • coefficient D (Y 0) + b • coefficient D (Y 1) := by
  ext i e
  simp only [coefficient, mulVec, dotProduct, combine, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Orthogonal Schmidt rows remain orthogonal in the Kraus coefficient space;
this gives the exact sum of the two squared exterior amplitudes. -/
theorem coefficientSize_orthogonal_pair {J P : Basis} (D : Channel J P)
    (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ) (hY : Y * Yᴴ = diagonal (fun i => (w i : ℂ)))
    (a b : ℂ) :
    coefficientSize (coefficient D (combine Y a b)) ^ 2 = w 0 * ‖a‖^2 + w 1 * ‖b‖^2 := by
  have hex : (∑ k, combine Y a b k * star (combine Y a b k)) =
      (a * star a) * (Y * Yᴴ) 0 0 + (a * star b) * (Y * Yᴴ) 0 1 +
      (b * star a) * (Y * Yᴴ) 1 0 + (b * star b) * (Y * Yᴴ) 1 1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [combine, star_add, star_mul]
    ring
  have hn (X : Matrix P.ι D.env.ι ℂ) : 0 ≤ (X * Xᴴ).trace.re :=
    (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose X).trace_nonneg).1
  rw [coefficientSize, Real.sq_sqrt (hn _), SchmidtInputs.coefficient_cross_trace, hex, hY]
  simp [Complex.mul_conj', ← Complex.ofReal_pow, mul_comm]

private theorem triangular_mass (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T 0 1 = 0)
    (ht : (T*Tᴴ).trace = 1) : ‖T 0 0‖^2 + ‖T 1 0‖^2 + ‖T 1 1‖^2 = 1 := by
  have H := congrArg Complex.re ht
  simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    hT, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, add_assoc] using H

/-- Each of the three blocks is the indicated linear combination of the same
two partner coefficient matrices. The two exterior masses multiply to at
least the smaller of the two qubit determinant magnitudes. -/
theorem triangular_pair_bound {J P : Basis} (D : Channel J P)
    (T S : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ)
    (hY : Y*Yᴴ = diagonal (fun i => (w i : ℂ)))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hT : T 0 1 = 0) (hS : S 0 1 = 0)
    (ht : (T*Tᴴ).trace = 1) (hs : (S*Sᴴ).trace = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (dT : δ ≤ ‖T.det‖) (dS : δ ≤ ‖S.det‖) :
    minMoment (1/2) D * Real.sqrt (1+2*δ) ≤
      (coefficientTriangle D (combine Y (T 0 0) (S 0 0)) (combine Y (T 1 0) (S 1 0))
        (combine Y (T 1 1) (S 1 1))).traceNorm := by
  let u := combine Y (T 0 0) (S 0 0)
  let v := combine Y (T 1 0) (S 1 0)
  let z := combine Y (T 1 1) (S 1 1)
  let x := coefficientSize (coefficient D u)
  let y := coefficientSize (coefficient D v)
  let t := coefficientSize (coefficient D z)
  have hx : x^2 = _ := coefficientSize_orthogonal_pair D Y w hY (T 0 0) (S 0 0)
  have hy : y^2 = _ := coefficientSize_orthogonal_pair D Y w hY (T 1 0) (S 1 0)
  have hz : t^2 = _ := coefficientSize_orthogonal_pair D Y w hY (T 1 1) (S 1 1)
  have hw' : w 0 + w 1 = 1 := by simpa using hsum
  have h1 : x^2 + y^2 + t^2 = 1 := by
    rw [hx,hy,hz]
    calc
      _ = w 0 * (‖T 0 0‖^2+‖T 1 0‖^2+‖T 1 1‖^2) +
          w 1 * (‖S 0 0‖^2+‖S 1 0‖^2+‖S 1 1‖^2) := by ring
      _ = 1 := by rw [triangular_mass T hT ht, triangular_mass S hS hs, mul_one, mul_one, hw']
  have hdet := SplitPlanes.branch_determinant (w 0) (w 1) ‖T 0 0‖ ‖S 0 0‖ ‖T 1 1‖ ‖S 1 1‖ δ
    (hw 0) (hw 1) hw' hδ (by simpa [Matrix.det_fin_two, hT, norm_mul] using dT)
    (by simpa [Matrix.det_fin_two, hS, norm_mul] using dS)
  rw [← hx, ← hz, ← mul_pow] at hdet
  have hxt : 0 ≤ x*t := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hδ' := (sq_le_sq₀ hδ hxt).mp hdet
  apply le_trans _ (coefficient_triangle_lower D u v z)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (minMoment_ge_one (by norm_num) D))
  apply Real.sqrt_le_sqrt
  change 1+2*δ ≤ (x+t)^2+y^2
  nlinarith only [hδ',h1]

/-- The same bound with explicit rotated Kraus blocks, ready for the
product-to-sum reindexing of the rectangular Kronecker pencil. -/
theorem triangular_pair_blocks {J P : Basis} (D : Channel J P)
    (T S : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ)
    (hY : Y*Yᴴ = diagonal (fun i => (w i : ℂ)))
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hT : T 0 1 = 0) (hS : S 0 1 = 0)
    (ht : (T*Tᴴ).trace = 1) (hs : (S*Sᴴ).trace = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (dT : δ ≤ ‖T.det‖) (dS : δ ≤ ‖S.det‖) :
    let K := fun i j => (T i j) • coefficient D (Y 0) + (S i j) • coefficient D (Y 1)
    minMoment (1/2) D * Real.sqrt (1+2*δ) ≤ (fromBlocks (K 0 0) 0 (K 1 0) (K 1 1)).traceNorm := by
  simpa only [coefficientTriangle, coefficient_combine] using
    triangular_pair_bound D T S Y w hY hw hsum hT hS ht hs δ hδ dT dS

end Renyi.HalfBranchBound
