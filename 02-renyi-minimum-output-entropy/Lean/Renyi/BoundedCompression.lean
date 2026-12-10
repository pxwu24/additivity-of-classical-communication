import Renyi.GeneralCompression
import Renyi.RankReduction

/-! # Reduction of reverse compression to one square block size

The weighted Gram conditions are the analytic input from the variational
argument. Once they hold at some violating triple of a violating shape, a rank
bound on its middle block transfers the violation to square blocks of exactly
the specified size. -/

noncomputable section
namespace Renyi.BoundedCompression

open Matrix RenyiAntinorm Renyi.GeneralCompression Renyi.RankReduction
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator

/-- Reverse compression for triples of complex square matrices of size exactly d. -/
def SquareLower (p : ℝ) (d : ℕ) : Prop :=
  ∀ L M N : Matrix (Fin d) (Fin d) ℂ, LowerCompressionAt p L M N

private theorem norm_eq_right {r t : Type*} [Fintype r] [Fintype t] [DecidableEq r] [DecidableEq t]
    {p : ℝ} (hp : p ≠ 0) (B : Matrix r t ℂ) :
    gramNorm p B = ((Bᴴ * B) ^ p).trace.re ^ (2*p)⁻¹ := by
  have h : trPower p (B * Bᴴ) = trPower p (Bᴴ * B) := by
    rw [trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose B),
      trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self B)]
    exact PureOutput.complementary_moment B hp
  exact congrArg (fun x : ℝ => x ^ (2*p)⁻¹) h

/-- Equality of the four rectangular Gram trace powers transports the actual
compression inequality, including its scalar triangular comparison matrix. -/
theorem lower_iff_of_tracePowers {r s t u i j k l : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u] [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]
    [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]
    {L : Matrix r t ℂ} {M : Matrix s t ℂ} {N : Matrix s u ℂ}
    {A : Matrix i k ℂ} {B : Matrix j k ℂ} {C : Matrix j l ℂ}
    {p : ℝ} (hp : p ≠ 0) (h : triangleTracePowers p L M N = triangleTracePowers p A B C) :
    LowerCompressionAt p L M N ↔ LowerCompressionAt p A B C := by
  let root := fun x : ℝ => x ^ (2*p)⁻¹
  have hL : gramNorm p L = gramNorm p A := by
    rw [norm_eq_right hp, norm_eq_right hp]
    exact congrArg (fun v : ℝ × ℝ × ℝ × ℝ => root v.1) h
  have hM : gramNorm p M = gramNorm p B := by
    rw [norm_eq_right hp, norm_eq_right hp]
    exact congrArg (fun v : ℝ × ℝ × ℝ × ℝ => root v.2.1) h
  have hN : gramNorm p N = gramNorm p C := by
    rw [norm_eq_right hp, norm_eq_right hp]
    exact congrArg (fun v : ℝ × ℝ × ℝ × ℝ => root v.2.2.1) h
  have hZ : gramNorm p (fromBlocks L 0 M N) = gramNorm p (fromBlocks A 0 B C) := by
    rw [norm_eq_right hp, norm_eq_right hp]
    exact congrArg (fun v : ℝ × ℝ × ℝ × ℝ => root v.2.2.2) h
  simp only [LowerCompressionAt, normTriangle, hL, hM, hN, hZ]

/-- Embedding all three square blocks as upper-left corners preserves the
inequality, so the hypothesis at one size covers every smaller size,
including zero. -/
theorem squareLower_of_le {p : ℝ} (hp : p ≠ 0) {m d : ℕ} (hmd : m ≤ d)
    (hsquare : SquareLower p d) : SquareLower p m := by
  intro L M N
  let P := (1 : Matrix (Fin d) (Fin d) ℂ).submatrix id (Fin.castLE hmd)
  have hP : Pᴴ * P = 1 := Matrix.submatrix_one_id_right_isometry (Fin.castLE_injective hmd)
  let W := fromBlocks P 0 0 P
  have hW : Wᴴ * W = 1 := by
    simp [W, fromBlocks_conjTranspose, fromBlocks_multiply, hP, fromBlocks_one]
  let pad := fun A : Matrix (Fin m) (Fin m) ℂ => P * A * Pᴴ
  have he : fromBlocks (pad L) 0 (pad M) (pad N) = W * fromBlocks L 0 M N * Wᴴ := by
    simp [pad, W, fromBlocks_conjTranspose, fromBlocks_multiply]
  apply (lower_iff_of_tracePowers hp (A := pad L) (B := pad M) (C := pad N) ?_).mpr
    (hsquare _ _ _)
  unfold triangleTracePowers
  simp only [he, pad, BlockAlgebra.trace_gram_rpow_isometric_sandwich _ _ _ hP hP hp,
    BlockAlgebra.trace_gram_rpow_isometric_sandwich _ _ _ hW hW hp]

variable {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
  [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]

/-- These two weighted matrix inequalities, with positive outer weights, are
the stationary-minimizer conditions needed for support reduction. -/
def WeightedGrams (p : ℝ) (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧
    (b • ((Mᴴ * M)^p) - a • ((Lᴴ * L)^p)).PosSemidef ∧
    (b • ((M * Mᴴ)^p) - c • ((N * Nᴴ)^p)).PosSemidef

/-- A violating shape has some violating triple satisfying both weighted
Gram conditions. This is the only hypothesis on the variational argument. -/
def HasWeightedWitness (p : ℝ) (r s t u : Type*) [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u] : Prop :=
  (∃ (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ), ¬ LowerCompressionAt p L M N) →
  ∃ (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ),
    ¬ LowerCompressionAt p L M N ∧ WeightedGrams p L M N

/-- Under the square-block hypothesis, a triple satisfying the weighted
inequalities and the middle rank bound already obeys reverse compression. -/
theorem lower_of_weighted_rank {p : ℝ} (hp : p ≠ 0) {d : ℕ} (hsquare : SquareLower p d)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) (hM : M.rank ≤ d)
    (h : WeightedGrams p L M N) : LowerCompressionAt p L M N := by
  obtain ⟨a, b, c, ha, hc, hL, hN⟩ := h
  obtain ⟨A, B, C, _, he⟩ := exists_square_triangle_of_weighted_gram_rpow L M N ha hc hp hL hN
  exact (lower_iff_of_tracePowers hp (he p hp)).mpr ((squareLower_of_le hp hM hsquare) A B C)

/-- A bounded-rank weighted witness for any violation of one shape suffices.
The input triple need not be a stationary point and may have large rank. -/
theorem lower_of_rank_bounded_witness {p : ℝ} (hp : p ≠ 0) {d : ℕ} (hsquare : SquareLower p d)
    (hw : (∃ (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ),
        ¬ LowerCompressionAt p L M N) →
      ∃ (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ),
        ¬ LowerCompressionAt p L M N ∧ M.rank ≤ d ∧ WeightedGrams p L M N)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : LowerCompressionAt p L M N := by
  by_contra h
  obtain ⟨A, B, C, hn, hr, hg⟩ := hw ⟨L, M, N, h⟩
  exact hn (lower_of_weighted_rank hp hsquare A B C hr hg)

/-- Reverse compression for every compatible triangle whose middle block has
at most d rows or at most d columns, assuming a weighted witness exists for
a violating shape and reverse compression is known at exactly size d. -/
theorem lower_of_bounded_shape {p : ℝ} (hp : p ≠ 0) {d : ℕ} (hsquare : SquareLower p d)
    (hshape : Fintype.card s ≤ d ∨ Fintype.card t ≤ d) (hw : HasWeightedWitness p r s t u)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : LowerCompressionAt p L M N := by
  apply lower_of_rank_bounded_witness hp hsquare _ L M N
  intro h
  obtain ⟨A, B, C, hn, hg⟩ := hw h
  exact ⟨A, B, C, hn, hshape.elim B.rank_le_card_height.trans B.rank_le_card_width.trans, hg⟩

end Renyi.BoundedCompression
