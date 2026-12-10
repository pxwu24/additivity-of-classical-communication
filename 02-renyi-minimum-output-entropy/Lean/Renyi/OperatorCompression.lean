import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Upper norm compression at the operator-norm endpoint of Lemma 3.3(a). -/
noncomputable section
namespace Renyi.OperatorCompression
set_option maxHeartbeats 750000
open Matrix
open scoped Matrix.Norms.L2Operator

private def hilb {i : Type*} [Fintype i] (x : i → ℂ) : EuclideanSpace ℂ i := WithLp.toLp 2 x

private lemma sum_norm {i j : Type*} [Fintype i] [Fintype j] (x : i → ℂ) (y : j → ℂ) :
    ‖hilb (Sum.elim x y)‖ ^ 2 = ‖hilb x‖ ^ 2 + ‖hilb y‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  rfl

private lemma pair_norm (x y : ℝ) : ‖hilb ![(x : ℂ),(y : ℂ)]‖ ^ 2 = x^2+y^2 := by
  simp [PiLp.norm_sq_eq_of_L2, hilb, Fin.sum_univ_two, Complex.norm_real, sq_abs]

private lemma row_bound {m i j : Type*} [Fintype m] [Fintype i] [Fintype j]
    [DecidableEq m] [DecidableEq i] [DecidableEq j]
    (E : Matrix m i ℂ) (F : Matrix m j ℂ) (v : i → ℂ) (w : j → ℂ) :
    ‖hilb (E *ᵥ v + F *ᵥ w)‖ ≤ ‖E‖ * ‖hilb v‖ + ‖F‖ * ‖hilb w‖ := by
  apply (norm_add_le (hilb (E *ᵥ v)) (hilb (F *ᵥ w))).trans
  exact add_le_add (E.l2_opNorm_mulVec (hilb v)) (F.l2_opNorm_mulVec (hilb w))

/-- For arbitrary compatible rectangular blocks, the Euclidean operator norm
of the block matrix is at most that of its scalar matrix of block norms. -/
theorem block_norm_le {i j k l : Type*} [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]
    (A : Matrix k i ℂ) (B : Matrix k j ℂ) (C : Matrix l i ℂ) (D : Matrix l j ℂ) :
    ‖Matrix.fromBlocks A B C D‖ ≤
      ‖(!![(‖A‖ : ℂ), (‖B‖ : ℂ); (‖C‖ : ℂ), (‖D‖ : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)‖ := by
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![(‖A‖ : ℂ), (‖B‖ : ℂ); (‖C‖ : ℂ), (‖D‖ : ℂ)]
  change ‖Matrix.fromBlocks A B C D‖ ≤ ‖T‖
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let v := x.ofLp ∘ Sum.inl
  let w := x.ofLp ∘ Sum.inr
  let a := ‖hilb v‖
  let b := ‖hilb w‖
  let z := hilb ![(a : ℂ),(b : ℂ)]
  have hz : ‖z‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖hilb ![(a : ℂ),(b : ℂ)]‖ ^ 2 = _
    rw [pair_norm]
    have hs : hilb (Sum.elim v w) = x := by ext (s | s) <;> rfl
    simpa only [hs] using (sum_norm v w).symm
  have hT : T *ᵥ z.ofLp = ![((‖A‖*a+‖B‖*b : ℝ) : ℂ),((‖C‖*a+‖D‖*b : ℝ) : ℂ)] := by
    ext t
    fin_cases t <;> simp [T,z,hilb,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  change ‖hilb ((Matrix.fromBlocks A B C D) *ᵥ x.ofLp)‖ ≤ _
  have hsmall : ‖hilb (T *ᵥ z.ofLp)‖ ≤ ‖T‖ * ‖z‖ := T.l2_opNorm_mulVec z
  rw [hz] at hsmall
  apply le_trans _ hsmall
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Matrix.fromBlocks_mulVec, sum_norm, hT, pair_norm]
  have h₁ := pow_le_pow_left₀ (norm_nonneg (hilb (A *ᵥ v + B *ᵥ w))) (row_bound A B v w) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg (hilb (C *ᵥ v + D *ᵥ w))) (row_bound C D v w) 2
  exact add_le_add h₁ h₂

end Renyi.OperatorCompression
