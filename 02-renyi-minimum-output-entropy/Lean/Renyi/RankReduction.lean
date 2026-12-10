import Renyi.BlockAlgebra
import QuantumInfo.ForMathlib.Isometry

/-! # Compression onto the middle block's rank

After the two kernel and range inclusions have been established, one can
perform the orthogonal compression in actual finite matrix coordinates. -/

namespace Renyi.RankReduction

open Matrix Module
open scoped ComplexOrder MatrixOrder

/-- An orthonormal frame, in matrix coordinates, for a specified column space. -/
private theorem exists_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (ι → ℂ)) :
    ∃ P : Matrix ι (Fin (finrank ℂ K)) ℂ,
      P.conjTranspose * P = 1 ∧ LinearMap.range P.mulVecLin = K := by
  let e := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  let T := K.map e.toLinearMap
  let b := (stdOrthonormalBasis ℂ T).reindex (finCongr (e.finrank_map_eq K))
  let j := T.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let P := Matrix.toEuclideanLin.symm j.toLinearMap
  have hj : P.toEuclideanLin = j.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hJ : LinearMap.range j.toLinearMap = T := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (b.repr.symm x).property
    · intro hy
      exact ⟨b.repr ⟨y, hy⟩, by simp [j]⟩
  refine ⟨P, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
    change P.conjTranspose.toEuclideanLin ∘ₗ P.toEuclideanLin = _
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hj]
    exact j.adjoint_comp_self'
  · ext y
    have hT : e y ∈ T ↔ y ∈ K := by simp [T]
    rw [← hT, ← hJ, ← hj]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨WithLp.toLp 2 x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.ofLp, congrArg WithLp.ofLp hx⟩

private theorem project_of_range_le {s r t : Type*} [Fintype s] [Fintype r] [Fintype t]
    [DecidableEq r] (P : Matrix s r ℂ) (A : Matrix s t ℂ) (hP : P.conjTranspose * P = 1)
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    P * P.conjTranspose * A = A := by
  classical
  apply (Matrix.toLin' (R := ℂ)).injective
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := h (LinearMap.mem_range_self A.mulVecLin x)
  change P *ᵥ y = A *ᵥ x at hy
  change (P * P.conjTranspose * A) *ᵥ x = A *ᵥ x
  rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, Matrix.mul_assoc, hP, Matrix.mul_one]

private theorem project_right_of_adjoint_range_le {s r t : Type*}
    [Fintype s] [Fintype r] [Fintype t] [DecidableEq r]
    (P : Matrix t r ℂ) (A : Matrix s t ℂ) (hP : P.conjTranspose * P = 1)
    (h : LinearMap.range A.conjTranspose.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    A * (P * P.conjTranspose) = A := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (project_of_range_le P A.conjTranspose hP h)

/-- Nonzero Gram eigenvalues (with multiplicities) of the three blocks and
of the full triangle, in that order. -/
noncomputable def triangleSpectra {r s t u : Type*} [Fintype r] [Fintype s]
    [Fintype t] [Fintype u] [DecidableEq t] [DecidableEq u]
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    Multiset ℂ × Multiset ℂ × Multiset ℂ × Multiset ℂ :=
  (BlockAlgebra.nonzeroGramSpectrum L, BlockAlgebra.nonzeroGramSpectrum M,
   BlockAlgebra.nonzeroGramSpectrum N, BlockAlgebra.nonzeroGramSpectrum
     (fromBlocks L (0 : Matrix r u ℂ) M N))

private theorem diag_frame {r s t u : Type*} [Fintype r] [Fintype s]
    [DecidableEq t] [DecidableEq u] (P : Matrix r t ℂ) (Q : Matrix s u ℂ)
    (hP : P.conjTranspose * P = 1) (hQ : Q.conjTranspose * Q = 1) :
    (fromBlocks P (0 : Matrix r u ℂ) (0 : Matrix s t ℂ) Q).conjTranspose * fromBlocks P 0 0 Q = 1 := by
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hP, hQ, fromBlocks_one]

private theorem triangleSpectra_embed {r s t u i j k l : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u] [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u] [DecidableEq k] [DecidableEq l]
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    (P : Matrix i r ℂ) (Q : Matrix j s ℂ) (R : Matrix k t ℂ) (S : Matrix l u ℂ)
    (hP : P.conjTranspose * P = 1) (hQ : Q.conjTranspose * Q = 1)
    (hR : R.conjTranspose * R = 1) (hS : S.conjTranspose * S = 1) :
    triangleSpectra (P * L * R.conjTranspose) (Q * M * R.conjTranspose) (Q * N * S.conjTranspose) =
    triangleSpectra L M N := by
  have he : fromBlocks (P * L * R.conjTranspose) (0 : Matrix i l ℂ)
      (Q * M * R.conjTranspose) (Q * N * S.conjTranspose) =
      fromBlocks P 0 0 Q * fromBlocks L (0 : Matrix r u ℂ) M N * (fromBlocks R 0 0 S).conjTranspose := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  unfold triangleSpectra
  rw [he, BlockAlgebra.nonzeroGramSpectrum_isometric_sandwich L P R hP hR,
    BlockAlgebra.nonzeroGramSpectrum_isometric_sandwich M Q R hQ hR,
    BlockAlgebra.nonzeroGramSpectrum_isometric_sandwich N Q S hQ hS,
    BlockAlgebra.nonzeroGramSpectrum_isometric_sandwich _ _ _ (diag_frame _ _ hP hQ) (diag_frame _ _ hR hS)]

private def padFin {d m : ℕ} (h : d ≤ m) : Matrix (Fin m) (Fin d) ℂ :=
  (1 : Matrix (Fin m) (Fin m) ℂ).submatrix id (Fin.castLE h)

private theorem padFin_frame {d m : ℕ} (h : d ≤ m) : (padFin h).conjTranspose * padFin h = 1 :=
  Matrix.submatrix_one_id_right_isometry (Fin.castLE_injective h)

private theorem recover_block {s t a b : Type*}
    [Fintype s] [Fintype t] [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (P : Matrix s a ℂ) (Q : Matrix t b ℂ) (A : Matrix s t ℂ)
    (hP : P.conjTranspose * P = 1) (hQ : Q.conjTranspose * Q = 1)
    (h₁ : LinearMap.range A.mulVecLin ≤ LinearMap.range P.mulVecLin)
    (h₂ : LinearMap.range A.conjTranspose.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    P * (P.conjTranspose * A * Q) * Q.conjTranspose = A := by
  calc
    _ = (P * P.conjTranspose * A) * (Q * Q.conjTranspose) := by simp [Matrix.mul_assoc]
    _ = A := by rw [project_of_range_le P A hP h₁, project_right_of_adjoint_range_le Q A hQ h₂]

/-- From the support inclusions, construct three square blocks of size exactly
`M.rank` preserving the nonzero singular values of each block and of the
whole triangle, with multiplicities. This includes rank zero. -/
theorem exists_square_triangle_of_supports {r s t u : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    (hl : LinearMap.ker M.mulVecLin ≤ LinearMap.ker L.mulVecLin)
    (hn : LinearMap.range N.mulVecLin ≤ LinearMap.range M.mulVecLin) :
    ∃ L' M' N' : Matrix (Fin M.rank) (Fin M.rank) ℂ,
      triangleSpectra L M N = triangleSpectra L' M' N' := by
  have hleft : LinearMap.range L.conjTranspose.mulVecLin ≤ LinearMap.range M.conjTranspose.mulVecLin :=
    BlockAlgebra.range_le_of_adjoint_ker_le L.conjTranspose M.conjTranspose
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hl)
  obtain ⟨P, hP, eP⟩ := exists_frame (LinearMap.range L.mulVecLin)
  obtain ⟨Q, hQ, eQ⟩ := exists_frame (LinearMap.range M.mulVecLin)
  obtain ⟨R, hR, eR⟩ := exists_frame (LinearMap.range M.conjTranspose.mulVecLin)
  obtain ⟨S, hS, eS⟩ := exists_frame (LinearMap.range N.conjTranspose.mulVecLin)
  let X := P.conjTranspose * L * R
  let Y := Q.conjTranspose * M * R
  let Z := Q.conjTranspose * N * S
  have h₁ : P * X * R.conjTranspose = L := recover_block P R L hP hR (by rw [eP]) (by rw [eR]; exact hleft)
  have h₂ : Q * Y * R.conjTranspose = M := recover_block Q R M hQ hR (by rw [eQ]) (by rw [eR])
  have h₃ : Q * Z * S.conjTranspose = N := recover_block Q S N hQ hS (by rw [eQ]; exact hn) (by rw [eS])
  have he := triangleSpectra_embed X Y Z P Q R S hP hQ hR hS
  rw [h₁, h₂, h₃] at he
  have hLP : L.rank ≤ M.rank := by
    rw [← Matrix.rank_conjTranspose L, ← Matrix.rank_conjTranspose M]
    exact Submodule.finrank_mono hleft
  have hRP : M.conjTranspose.rank ≤ M.rank := (Matrix.rank_conjTranspose M).le
  have hSP : N.conjTranspose.rank ≤ M.rank := by
    rw [Matrix.rank_conjTranspose]
    exact Submodule.finrank_mono hn
  let I := padFin (show finrank ℂ L.mulVecLin.range ≤ M.rank from hLP)
  let J := padFin (show finrank ℂ M.mulVecLin.range ≤ M.rank from le_refl M.rank)
  let K := padFin (show finrank ℂ M.conjTranspose.mulVecLin.range ≤ M.rank from hRP)
  let V := padFin (show finrank ℂ N.conjTranspose.mulVecLin.range ≤ M.rank from hSP)
  refine ⟨I * X * K.conjTranspose, J * Y * K.conjTranspose, J * Z * V.conjTranspose, he.trans ?_⟩
  exact (triangleSpectra_embed X Y Z I J K V (padFin_frame _) (padFin_frame _)
    (padFin_frame _) (padFin_frame _)).symm

/-- The four trace powers in a triangular compression inequality. At exponent
`v = q/2` these quantities are the Schatten `q`-norms to the power `q`. -/
noncomputable def triangleTracePowers {r s t u : Type*} [Fintype r] [Fintype s]
    [Fintype t] [Fintype u] [DecidableEq t] [DecidableEq u]
    (v : ℝ) (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : ℝ × ℝ × ℝ × ℝ :=
  let Z := fromBlocks L (0 : Matrix r u ℂ) M N
  (((L.conjTranspose * L) ^ v).trace.re, ((M.conjTranspose * M) ^ v).trace.re,
   ((N.conjTranspose * N) ^ v).trace.re, ((Z.conjTranspose * Z) ^ v).trace.re)

private theorem triangleTracePowers_eq_of_spectra {r s t u i j k l : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u] [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq t] [DecidableEq u] [DecidableEq k] [DecidableEq l]
    {L : Matrix r t ℂ} {M : Matrix s t ℂ} {N : Matrix s u ℂ}
    {L' : Matrix i k ℂ} {M' : Matrix j k ℂ} {N' : Matrix j l ℂ}
    (h : triangleSpectra L M N = triangleSpectra L' M' N') {v : ℝ} (hv : v ≠ 0) :
    triangleTracePowers v L M N = triangleTracePowers v L' M' N' := by
  let F := fun S : Multiset ℂ => ((S.map (fun z => Complex.ofReal (z.re ^ v))).sum).re
  let weights := fun S : Multiset ℂ × Multiset ℂ × Multiset ℂ × Multiset ℂ =>
    (F S.1, F S.2.1, F S.2.2.1, F S.2.2.2)
  simpa only [triangleTracePowers, BlockAlgebra.trace_gram_rpow_eq_nonzero_sum _ hv,
    triangleSpectra, weights, F] using congrArg weights h

/-- Dimension reduction from the manuscript's two weighted Loewner bounds.
The same three rank-sized blocks preserve the four trace powers at every
nonzero exponent. This isolates precisely the consequence of the variational
inequalities, without assuming a compression result for any exponent. -/
theorem exists_square_triangle_of_weighted_gram_rpow {r s t u : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    {a b c p : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : p ≠ 0)
    (hL : (b • ((M.conjTranspose * M) ^ p) - a • ((L.conjTranspose * L) ^ p)).PosSemidef)
    (hN : (b • ((M * M.conjTranspose) ^ p) - c • ((N * N.conjTranspose) ^ p)).PosSemidef) :
    ∃ L' M' N' : Matrix (Fin M.rank) (Fin M.rank) ℂ,
      triangleSpectra L M N = triangleSpectra L' M' N' ∧
      ∀ v : ℝ, v ≠ 0 → triangleTracePowers v L M N = triangleTracePowers v L' M' N' := by
  obtain ⟨hker, hran, _, _⟩ := BlockAlgebra.triangle_support_of_weighted_gram_rpow L M N ha hc hp hL hN
  obtain ⟨L', M', N', h⟩ := exists_square_triangle_of_supports L M N hker hran
  exact ⟨L', M', N', h, fun _ hv => triangleTracePowers_eq_of_spectra h hv⟩

end Renyi.RankReduction
