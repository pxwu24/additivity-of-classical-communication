import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Trace-norm compression of block triangles

This file uses the trace norm and its unitary dual characterization from the
pinned QuantumInfo library. All blocks in the main theorem are arbitrary square
complex matrices of a common size. -/

namespace Renyi.TraceCompression

open Matrix Classical
noncomputable section

local instance (priority := 1000000) canonicalDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α
open scoped ComplexOrder Matrix

variable {n : Type*} [Fintype n]

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def lift₂ (W : QubitMatrix) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (W 0 0 • (1 : Matrix n n ℂ)) (W 0 1 • 1) (W 1 0 • 1) (W 1 1 • 1)

private theorem lift₂_mul (U V : QubitMatrix) :
    lift₂ (n := n) (U * V) = lift₂ U * lift₂ V := by
  simp [lift₂, fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two,
    smul_smul, add_smul, mul_comm]

omit [Fintype n] in
private theorem lift₂_star (U : QubitMatrix) :
    lift₂ (n := n) U.conjTranspose = (lift₂ U).conjTranspose := by
  simp [lift₂, fromBlocks_conjTranspose, Matrix.conjTranspose_apply]

omit [Fintype n] in
private theorem lift₂_one : lift₂ (n := n) (1 : QubitMatrix) = 1 := by
  simp [lift₂, fromBlocks_one]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private def liftUnitary (U : unitaryGroup (Fin 2) ℂ) : unitaryGroup (n ⊕ n) ℂ :=
  ⟨lift₂ U.val, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (lift₂ U.val).conjTranspose * lift₂ U.val = 1
    rw [← lift₂_star, ← lift₂_mul]
    have h : U.val.conjTranspose * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
    rw [h, lift₂_one]⟩

private theorem trace_fromBlocks (A B C D : Matrix n n ℂ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem trace_lift_pairing (U : QubitMatrix) (A B C D : Matrix n n ℂ) :
    (lift₂ U * fromBlocks A B C D).trace =
      (U * (!![A.trace, B.trace; C.trace, D.trace] : QubitMatrix)).trace := by
  rw [lift₂, fromBlocks_multiply, trace_fromBlocks]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Finset.sum_add_distrib, Finset.mul_sum]
  abel

/-- Taking the unnormalized partial trace over the common block space contracts
trace norm, including on matrices which are not Hermitian. -/
theorem block_trace_contractive (A B C D : Matrix n n ℂ) :
    (!![A.trace, B.trace; C.trace, D.trace] : QubitMatrix).traceNorm ≤
       (fromBlocks A B C D).traceNorm := by
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U
    (!![A.trace, B.trace; C.trace, D.trace] : QubitMatrix)).1
  refine (Matrix.traceNorm_eq_max_re_tr_U (fromBlocks A B C D)).2 ⟨liftUnitary U, ?_⟩
  simpa only [liftUnitary, trace_lift_pairing] using hU

private def diagUnitary (U V : unitaryGroup n ℂ) : unitaryGroup (n ⊕ n) ℂ :=
  ⟨fromBlocks U.val 0 0 V.val, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have hU : U.val.conjTranspose * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
    have hV : V.val.conjTranspose * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.prop
    change (fromBlocks U.val 0 0 V.val).conjTranspose * _ = _
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hU, hV, fromBlocks_one]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩

private theorem norm_left (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (U.val * A).traceNorm = A.traceNorm :=
  Matrix.traceNorm_isometry_left ((Matrix.mem_unitaryGroup_iff_isometry U.val).mp U.prop).1

private theorem norm_right (U : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (A * U.val).traceNorm = A.traceNorm := by
  let V := star U
  have hV := ((Matrix.mem_unitaryGroup_iff_isometry V.val).mp V.prop).1
  have h := Matrix.traceNorm_isometry_right (A := A) hV
  change (A * U.val.conjTranspose.conjTranspose).traceNorm = A.traceNorm at h
  simpa only [Matrix.conjTranspose_conjTranspose] using h

private theorem exact_trace_gauge (A : Matrix n n ℂ) :
    ∃ U : unitaryGroup n ℂ, (U.val * A).trace = (A.traceNorm : ℂ) := by
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U A).1
  refine ⟨U, ?_⟩
  have hn := (Matrix.abs_trace_le_traceNorm (U.val * A)).trans_eq (norm_left U A)
  have he : (U.val * A).trace.re = ‖(U.val * A).trace‖ :=
    le_antisymm (Complex.re_le_norm _) (hn.trans_eq hU.symm)
  have hi : (U.val * A).trace.im = 0 := (Complex.re_eq_norm.mp he).2.symm
  exact Complex.ext hU (by simpa using hi)

/-- Reverse triangular norm compression at Schatten order one, Lemma 3.3(b)
for square blocks of arbitrary finite size. -/
theorem traceNorm_triangle_compression (L M N : Matrix n n ℂ) :
    (!![(L.traceNorm : ℂ), 0; (M.traceNorm : ℂ), (N.traceNorm : ℂ)] : QubitMatrix).traceNorm ≤
      (fromBlocks L 0 M N).traceNorm := by
  obtain ⟨U, hU⟩ := exact_trace_gauge L
  obtain ⟨V, hV⟩ := exact_trace_gauge M
  obtain ⟨W, hW⟩ := exact_trace_gauge (V.val * N)
  have hNW : (V.val * N * W.val).trace = (N.traceNorm : ℂ) := by
    rw [Matrix.trace_mul_comm (V.val * N) W.val, hW, norm_left]
  let P := diagUnitary U V
  let Q := diagUnitary (1 : unitaryGroup n ℂ) W
  let Z := fromBlocks L (0 : Matrix n n ℂ) M N
  have hblock : P.val * Z * Q.val =
      fromBlocks (U.val * L) (0 : Matrix n n ℂ) (V.val * M) (V.val * N * W.val) := by
    simp [P, Q, Z, diagUnitary, fromBlocks_multiply]
  calc
    _ = (!![(U.val * L).trace, (0 : Matrix n n ℂ).trace;
            (V.val * M).trace, (V.val * N * W.val).trace] : QubitMatrix).traceNorm := by
          rw [hU, hV, hNW, Matrix.trace_zero]
    _ ≤ _ := block_trace_contractive _ _ _ _
    _ = Z.traceNorm := by rw [← hblock, norm_right, norm_left]

private theorem diag_isometry {r s t u : Type*} [Fintype r] [Fintype s]
    (P : Matrix r t ℂ) (Q : Matrix s u ℂ) (hP : P.Isometry) (hQ : Q.Isometry) :
    (fromBlocks P 0 0 Q).Isometry := by
  change P.conjTranspose * P = 1 at hP
  change Q.conjTranspose * Q = 1 at hQ
  unfold Matrix.Isometry
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hP, hQ, fromBlocks_one]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem padded_norm {r c k : Type*} [Fintype r] [Fintype c] [Fintype k]
    (A : Matrix r c ℂ) (P : Matrix k r ℂ) (Q : Matrix k c ℂ)
    (hP : P.Isometry) (hQ : Q.Isometry) :
    (P * A * Q.conjTranspose).traceNorm = A.traceNorm := by
  rw [Matrix.traceNorm_isometry_right hQ, Matrix.traceNorm_isometry_left hP]

private theorem rectangular_of_isometries {r s t u : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    (P : Matrix n r ℂ) (Q : Matrix n s ℂ) (R : Matrix n t ℂ) (S : Matrix n u ℂ)
    (hP : P.Isometry) (hQ : Q.Isometry) (hR : R.Isometry) (hS : S.Isometry) :
    (!![(L.traceNorm : ℂ), 0; (M.traceNorm : ℂ), (N.traceNorm : ℂ)] : QubitMatrix).traceNorm ≤
      (fromBlocks L 0 M N).traceNorm := by
  let Z := fromBlocks L (0 : Matrix r u ℂ) M N
  have ident : fromBlocks (P * L * R.conjTranspose) (0 : Matrix n n ℂ)
      (Q * M * R.conjTranspose) (Q * N * S.conjTranspose) =
      fromBlocks P 0 0 Q * Z * (fromBlocks R 0 0 S).conjTranspose := by
    simp [Z, fromBlocks_conjTranspose, fromBlocks_multiply]
  have h := traceNorm_triangle_compression (P * L * R.conjTranspose)
    (Q * M * R.conjTranspose) (Q * N * S.conjTranspose)
  rw [padded_norm L P R hP hR, padded_norm M Q R hQ hR, padded_norm N Q S hQ hS,
    ident, Matrix.traceNorm_isometry_right (diag_isometry _ _ hR hS),
    Matrix.traceNorm_isometry_left (diag_isometry _ _ hP hQ)] at h
  exact h

/-- Reverse triangular trace-norm compression for arbitrary compatible
rectangular blocks. The embeddings pad all four index spaces into their sum. -/
theorem traceNorm_rectangular_triangle_compression {r s t u : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    (!![(L.traceNorm : ℂ), 0; (M.traceNorm : ℂ), (N.traceNorm : ℂ)] : QubitMatrix).traceNorm ≤
      (fromBlocks L 0 M N).traceNorm := by
  let k := (r ⊕ s) ⊕ (t ⊕ u)
  let f₁ : r → k := Sum.inl ∘ Sum.inl
  let f₂ : s → k := Sum.inl ∘ Sum.inr
  let g₁ : t → k := Sum.inr ∘ Sum.inl
  let g₂ : u → k := Sum.inr ∘ Sum.inr
  let I : Matrix k k ℂ := 1
  apply rectangular_of_isometries L M N (I.submatrix id f₁) (I.submatrix id f₂)
      (I.submatrix id g₁) (I.submatrix id g₂)
  · exact Matrix.submatrix_one_id_right_isometry (Sum.inl_injective.comp Sum.inl_injective)
  · exact Matrix.submatrix_one_id_right_isometry (Sum.inl_injective.comp Sum.inr_injective)
  · exact Matrix.submatrix_one_id_right_isometry (Sum.inr_injective.comp Sum.inl_injective)
  · exact Matrix.submatrix_one_id_right_isometry (Sum.inr_injective.comp Sum.inr_injective)

end

end Renyi.TraceCompression
