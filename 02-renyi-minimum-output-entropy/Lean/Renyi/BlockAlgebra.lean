import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebra of two-by-two coefficient matrices

The pure-output and triangular reduction arguments in Sections 2 and 3 of
*Additivity of minimum output Rényi entropy for qubit channels* use two different
complex homogeneous quadratics.  The first is the determinant of a matrix pencil.
The second is the determinant of the two images of a vector.  This file treats
both and gives the rank-one factorization in the first case.
-/

namespace Renyi.BlockAlgebra

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- A complex homogeneous quadratic in two variables has a nonzero root. -/
theorem homogeneousQuadratic_has_projective_zero (a b c : ℂ) :
    ∃ z w : ℂ, (z ≠ 0 ∨ w ≠ 0) ∧ a * z ^ 2 + b * z * w + c * w ^ 2 = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) (n := 2)
      (by decide)
    refine ⟨d - b, 2 * a, Or.inr (mul_ne_zero (by norm_num) ha), ?_⟩
    linear_combination a * hd

/-- The coefficient of the mixed term in the two-by-two determinant pencil. -/
def mixedDet (A B : Mat₂) : ℂ :=
  A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0

theorem det_pencil (A B : Mat₂) (z w : ℂ) :
    (z • A + w • B).det = A.det * z ^ 2 + mixedDet A B * z * w + B.det * w ^ 2 := by
  simp [Matrix.det_fin_two, mixedDet, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The determinantal part of the pure-output argument. -/
theorem exists_singular_pencil (A B : Mat₂) :
    ∃ z w : ℂ, (z ≠ 0 ∨ w ≠ 0) ∧ (z • A + w • B).det = 0 := by
  obtain ⟨z, w, hn, h⟩ := homogeneousQuadratic_has_projective_zero A.det (mixedDet A B) B.det
  exact ⟨z, w, hn, (det_pencil A B z w).trans h⟩

private theorem cross_of_det_zero (C : Mat₂) (h : C.det = 0) (i j k l : Fin 2) :
    C i j * C k l = C i l * C k j := by
  rw [Matrix.det_fin_two] at h
  have h₁ := sub_eq_zero.mp h
  have h₂ : C 1 1 * C 0 0 = C 1 0 * C 0 1 := by
    rw [mul_comm (C 1 1), mul_comm (C 1 0)]
    exact h₁
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | rfl | exact mul_comm _ _ | exact h₁ | exact h₁.symm | exact h₂ | exact h₂.symm

/-- A nonzero singular two-by-two matrix factors as a nonzero column times a
nonzero row. The two factors are constructed from any nonzero pivot. -/
theorem outer_factor_of_singular (C : Mat₂) (hC : C ≠ 0) (hdet : C.det = 0) :
    ∃ u v : Fin 2 → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ ∀ i j, C i j = u i * v j := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra! hz
    apply hC
    ext i j
    exact hz i j
  let u : Fin 2 → ℂ := fun k => C k j
  let v : Fin 2 → ℂ := fun l => C i l / C i j
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro h
    exact hij (congrFun h i)
  · intro h
    have he : C i j / C i j = 0 := congrFun h j
    simp [hij] at he
  · intro k l
    change C k l = C k j * (C i l / C i j)
    field_simp [hij]
    linear_combination cross_of_det_zero C hdet i j k l

/-- An injectively parametrized pencil contains an element of rank one,
expressed by a nonzero outer product. -/
theorem exists_rank_one_in_pencil (A B : Mat₂)
    (hind : ∀ z w : ℂ, z • A + w • B = 0 → z = 0 ∧ w = 0) :
    ∃ (z w : ℂ) (u v : Fin 2 → ℂ), (z ≠ 0 ∨ w ≠ 0) ∧ u ≠ 0 ∧ v ≠ 0 ∧
      ∀ i j, (z • A + w • B) i j = u i * v j := by
  obtain ⟨z, w, hn, hdet⟩ := exists_singular_pencil A B
  have hne : z • A + w • B ≠ 0 := by
    intro h
    rcases hind z w h with ⟨hz, hw⟩
    exact hn.elim (fun h' => h' hz) (fun h' => h' hw)
  obtain ⟨u, v, hu, hv, huv⟩ := outer_factor_of_singular _ hne hdet
  exact ⟨z, w, u, v, hn, hu, hv, huv⟩

/-- Rank in mathlib's `Matrix.rank` sense equals one for a nonzero singular
complex two-by-two matrix. -/
theorem rank_one_of_det_zero (C : Mat₂) (hC : C ≠ 0) (hdet : C.det = 0) : C.rank = 1 := by
  obtain ⟨u, v, _, _, huv⟩ := outer_factor_of_singular C hC hdet
  have hfac : C = Matrix.vecMulVec u v := Matrix.ext huv
  have hle : C.rank ≤ 1 := hfac ▸ Matrix.rank_vecMulVec_le u v
  have hne : C.rank ≠ 0 := by
    intro hr
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hr
    apply hC
    ext i j
    have hm : C.col j ∈ Submodule.span ℂ (Set.range C.col) := Submodule.subset_span ⟨j, rfl⟩
    rw [hr] at hm
    exact congrFun ((Submodule.mem_bot ℂ).mp hm) i
  exact Nat.le_antisymm hle (Nat.one_le_iff_ne_zero.mpr hne)

/-- An injective two-dimensional complex matrix pencil meets the rank-one locus. -/
theorem exists_pencil_matrix_rank_one (A B : Mat₂)
    (hind : ∀ z w : ℂ, z • A + w • B = 0 → z = 0 ∧ w = 0) :
    ∃ z w : ℂ, (z ≠ 0 ∨ w ≠ 0) ∧ (z • A + w • B).rank = 1 := by
  obtain ⟨z, w, hn, hdet⟩ := exists_singular_pencil A B
  refine ⟨z, w, hn, rank_one_of_det_zero _ ?_ hdet⟩
  intro hz
  rcases hind z w hz with ⟨h₁, h₂⟩
  exact hn.elim (fun h => h h₁) (fun h => h h₂)

/-- The two entries of a coefficient matrix applied to the column `(z,w)`. -/
def imageCoord (A : Mat₂) (i : Fin 2) (z w : ℂ) : ℂ := A i 0 * z + A i 1 * w

/-- Two complex two-by-two matrices send some nonzero vector to dependent
vectors. Entries are displayed in coordinates to identify the quadratic. -/
theorem exists_parallel_images (A B : Mat₂) :
    ∃ z w : ℂ, (z ≠ 0 ∨ w ≠ 0) ∧
      imageCoord A 0 z w * imageCoord B 1 z w - imageCoord A 1 z w * imageCoord B 0 z w = 0 := by
  let a := A 0 0 * B 1 0 - A 1 0 * B 0 0
  let b := A 0 0 * B 1 1 + A 0 1 * B 1 0 - A 1 0 * B 0 1 - A 1 1 * B 0 0
  let c := A 0 1 * B 1 1 - A 1 1 * B 0 1
  obtain ⟨z, w, hn, h⟩ := homogeneousQuadratic_has_projective_zero a b c
  refine ⟨z, w, hn, ?_⟩
  dsimp [a, b, c] at h
  unfold imageCoord
  linear_combination h

private theorem common_annihilator (x y u v : ℂ) (h : x * v - y * u = 0) :
    ∃ r s : ℂ, (r ≠ 0 ∨ s ≠ 0) ∧ r * x + s * y = 0 ∧ r * u + s * v = 0 := by
  by_cases hxy : x ≠ 0 ∨ y ≠ 0
  · refine ⟨-y, x, hxy.elim Or.inr (fun hy => Or.inl (neg_ne_zero.mpr hy)), ?_, ?_⟩
    · ring
    · linear_combination h
  · have hx : x = 0 := by by_contra hx; exact hxy (Or.inl hx)
    have hy : y = 0 := by by_contra hy; exact hxy (Or.inr hy)
    by_cases huv : u ≠ 0 ∨ v ≠ 0
    · refine ⟨-v, u, huv.elim Or.inr (fun hv => Or.inl (neg_ne_zero.mpr hv)), ?_, ?_⟩
      · simp [hx, hy]
      · ring
    · have hu : u = 0 := by by_contra hu; exact huv (Or.inl hu)
      exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx], by simp [hu]⟩

/-- The common column and row used in the triangular reduction.  These are
unnormalized; the displayed products are the desired upper-right entries. -/
theorem exists_common_zero_entry (A B : Mat₂) :
    ∃ r s z w : ℂ, (r ≠ 0 ∨ s ≠ 0) ∧ (z ≠ 0 ∨ w ≠ 0) ∧
      r * imageCoord A 0 z w + s * imageCoord A 1 z w = 0 ∧
      r * imageCoord B 0 z w + s * imageCoord B 1 z w = 0 := by
  obtain ⟨z, w, hn, h⟩ := exists_parallel_images A B
  obtain ⟨r, s, hr, hA, hB⟩ := common_annihilator _ _ _ _ h
  exact ⟨r, s, z, w, hr, hn, hA, hB⟩

private theorem normalize_pair {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ t : ℂ, (t * a) * star (t * a) + (t * b) * star (t * b) = 1 := by
  let d := Complex.normSq a + Complex.normSq b
  have hd : 0 < d := h.elim
    (fun ha => add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ha) (Complex.normSq_nonneg b))
    (fun hb => add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (Complex.normSq_pos.mpr hb))
  let t : ℝ := (Real.sqrt d)⁻¹
  have ht : t * t * d = 1 := by
    dsimp [t]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hd)]
    exact (Real.sq_sqrt hd.le).symm
  refine ⟨(t : ℂ), ?_⟩
  rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  change (↑(Complex.normSq ((t : ℂ) * a) + Complex.normSq ((t : ℂ) * b)) : ℂ) = ↑(1 : ℝ)
  congr 1
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_add]
  exact ht

private def rotation (a b : ℂ) : Mat₂ := !![a, b; -star b, star a]

private theorem rotation_unitary (a b : ℂ) (h : a * star a + b * star b = 1) :
    (rotation a b).conjTranspose * rotation a b = 1 ∧
    rotation a b * (rotation a b).conjTranspose = 1 := by
  change a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 at h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> first | linear_combination h | ring

/-- The two matrices can be made lower triangular by the same left and right
unitaries, as required in the proof of the triangular reduction. -/
theorem simultaneous_unitary_triangularization (A B : Mat₂) :
    ∃ U V : Mat₂, (U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1) ∧
      (V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1) ∧
      (U * A * V) 0 1 = 0 ∧ (U * B * V) 0 1 = 0 := by
  obtain ⟨r, s, z, w, hrs, hzw, hA, hB⟩ := exists_common_zero_entry A B
  obtain ⟨c, hc⟩ := normalize_pair hrs
  obtain ⟨d, hd⟩ := normalize_pair hzw
  let U := rotation (c * r) (c * s)
  let V := rotation (star (d * w)) (d * z)
  refine ⟨U, V, rotation_unitary _ _ hc, rotation_unitary _ _ ?_, ?_, ?_⟩
  · rw [star_star]
    linear_combination hd
  · simp [U, V, rotation, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    unfold imageCoord at hA
    linear_combination c * d * hA
  · simp [U, V, rotation, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    unfold imageCoord at hB
    linear_combination c * d * hB

/-- The determinant of the qubit Gram matrix of a scalar real triangle is
independent of its middle entry. -/
theorem det_scalar_triangle_gram (a b c : ℝ) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; b, c]
    (D * D.transpose).det = a ^ 2 * c ^ 2 := by
  dsimp only
  rw [Matrix.det_mul, Matrix.det_transpose]
  simp [Matrix.det_fin_two]
  ring

section Support

open Matrix
open scoped ComplexOrder

/-- The support implication used after the variational inequalities in the
kernel lemma: `0 ≤ A ≤ B` implies `ker B ≤ ker A`. The Loewner comparison
is written as positive semidefiniteness of `B - A`. -/
theorem ker_le_of_posSemidef_difference {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  intro x hx
  change B *ᵥ x = 0 at hx
  change A *ᵥ x = 0
  apply hA.dotProduct_mulVec_zero_iff.mp
  apply le_antisymm _ (hA.dotProduct_mulVec_nonneg x)
  apply sub_nonneg.mp
  simpa only [Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_zero] using
    hBA.dotProduct_mulVec_nonneg x

/-- In particular, comparison of the Gram matrices gives the corresponding
kernel inclusion for rectangular matrices with the same column type. -/
theorem ker_le_of_gram_domination {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (L : Matrix ι μ ℂ) (M : Matrix κ μ ℂ)
    (h : (M.conjTranspose * M - L.conjTranspose * L).PosSemidef) :
    LinearMap.ker M.mulVecLin ≤ LinearMap.ker L.mulVecLin := by
  simpa only [Matrix.ker_mulVecLin_conjTranspose_mul_self] using
    ker_le_of_posSemidef_difference (Matrix.posSemidef_conjTranspose_mul_self L) h

section FractionalPowers

open scoped MatrixOrder

private theorem ker_le_of_spectral_zero_imp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ)
    (h : ∀ i, g (hA.eigenvalues i) = 0 → f (hA.eigenvalues i) = 0) :
    LinearMap.ker (hA.cfc g).mulVecLin ≤ LinearMap.ker (hA.cfc f).mulVecLin := by
  let k : ℝ → ℝ := fun x => f x / g x
  have he : hA.cfc f = hA.cfc k * hA.cfc g := by
    unfold Matrix.IsHermitian.cfc
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    apply congrArg _
    apply congrArg Matrix.diagonal
    funext i
    change (↑(f (hA.eigenvalues i)) : ℂ) = ↑(k (hA.eigenvalues i)) * ↑(g (hA.eigenvalues i))
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases hi : g (hA.eigenvalues i) = 0
    · simp [k, hi, h i hi]
    · exact (div_mul_cancel₀ (f (hA.eigenvalues i)) hi).symm
  intro x hx
  change (hA.cfc g) *ᵥ x = 0 at hx
  change (hA.cfc f) *ᵥ x = 0
  rw [he, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- Nonzero powers of a positive semidefinite matrix preserve its kernel. -/
theorem ker_posSemidef_rpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {p : ℝ} (hp : p ≠ 0) :
    LinearMap.ker (A ^ p).mulVecLin = LinearMap.ker A.mulVecLin := by
  have hid : hA.1.cfc id = A := hA.1.spectral_theorem.symm
  rw [CFC.rpow_eq_cfc_real (Matrix.nonneg_iff_posSemidef.mpr hA), hA.1.cfc_eq]
  conv_rhs => rw [← hid]
  exact le_antisymm
    (ker_le_of_spectral_zero_imp hA.1 id (fun x => x ^ p) fun i hi =>
      (Real.rpow_eq_zero (hA.eigenvalues_nonneg i) hp).mp hi)
    (ker_le_of_spectral_zero_imp hA.1 (fun x => x ^ p) id fun i hi =>
      (Real.rpow_eq_zero (hA.eigenvalues_nonneg i) hp).mpr hi)

/-- The weighted fractional-Gram dominance inequality from the kernel lemma
implies the corresponding kernel inclusion for the original rectangular blocks. -/
theorem ker_le_of_weighted_gram_rpow {ι κ μ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq μ]
    (L : Matrix ι μ ℂ) (M : Matrix κ μ ℂ) {a b p : ℝ} (ha : 0 < a) (hp : p ≠ 0)
    (h : (b • ((M.conjTranspose * M) ^ p) - a • ((L.conjTranspose * L) ^ p)).PosSemidef) :
    LinearMap.ker M.mulVecLin ≤ LinearMap.ker L.mulVecLin := by
  let A := (L.conjTranspose * L) ^ p
  let B := (M.conjTranspose * M) ^ p
  have hA : (a • A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (smul_nonneg ha.le (CFC.rpow_nonneg (a := L.conjTranspose * L) (y := p)))
  have hker := ker_le_of_posSemidef_difference hA h
  have hL : LinearMap.ker A.mulVecLin = LinearMap.ker L.mulVecLin :=
    (ker_posSemidef_rpow (Matrix.posSemidef_conjTranspose_mul_self L) hp).trans
      (Matrix.ker_mulVecLin_conjTranspose_mul_self L)
  have hM : LinearMap.ker B.mulVecLin = LinearMap.ker M.mulVecLin :=
    (ker_posSemidef_rpow (Matrix.posSemidef_conjTranspose_mul_self M) hp).trans
      (Matrix.ker_mulVecLin_conjTranspose_mul_self M)
  rw [← hL, ← hM]
  intro x hx
  change B *ᵥ x = 0 at hx
  have hb : (b • B) *ᵥ x = 0 := by rw [Matrix.smul_mulVec, hx, smul_zero]
  have hc : (a • A) *ᵥ x = 0 := hker hb
  rw [Matrix.smul_mulVec] at hc
  exact (smul_eq_zero.mp hc).resolve_left ha.ne'

/-- An inclusion between the kernels of the adjoint matrices reverses to an
inclusion between the original column spaces. -/
theorem range_le_of_adjoint_ker_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (N : Matrix ι κ ℂ) (M : Matrix ι μ ℂ)
    (h : LinearMap.ker M.conjTranspose.mulVecLin ≤ LinearMap.ker N.conjTranspose.mulVecLin) :
    LinearMap.range N.mulVecLin ≤ LinearMap.range M.mulVecLin := by
  classical
  have hk : LinearMap.ker M.toEuclideanLin.adjoint ≤ LinearMap.ker N.toEuclideanLin.adjoint := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    intro x hx
    have hm : M.conjTranspose *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp
      (show M.conjTranspose.toEuclideanLin x = 0 from hx)
    have hn : N.conjTranspose *ᵥ x.ofLp = 0 := h hm
    exact congrArg (WithLp.toLp 2) hn
  have hr := Submodule.orthogonal_le hk
  rw [LinearMap.orthogonal_ker, LinearMap.orthogonal_ker, LinearMap.adjoint_adjoint,
    LinearMap.adjoint_adjoint] at hr
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hr (LinearMap.mem_range_self N.toEuclideanLin (WithLp.toLp 2 x))
  exact ⟨y.ofLp, congrArg WithLp.ofLp hy⟩

/-- Both support inclusions and both rank bounds following from the two
weighted Löwner inequalities of the manuscript's kernel lemma. -/
theorem triangle_support_of_weighted_gram_rpow {r s t u : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u] [DecidableEq s] [DecidableEq t]
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    {a b c p : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : p ≠ 0)
    (hL : (b • ((M.conjTranspose * M) ^ p) - a • ((L.conjTranspose * L) ^ p)).PosSemidef)
    (hN : (b • ((M * M.conjTranspose) ^ p) - c • ((N * N.conjTranspose) ^ p)).PosSemidef) :
    LinearMap.ker M.mulVecLin ≤ LinearMap.ker L.mulVecLin ∧
    LinearMap.range N.mulVecLin ≤ LinearMap.range M.mulVecLin ∧
    L.rank ≤ M.rank ∧ N.rank ≤ M.rank := by
  have hker := ker_le_of_weighted_gram_rpow L M ha hp hL
  have hnc : LinearMap.ker M.conjTranspose.mulVecLin ≤ LinearMap.ker N.conjTranspose.mulVecLin :=
    ker_le_of_weighted_gram_rpow N.conjTranspose M.conjTranspose hc hp
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hN)
  have hran := range_le_of_adjoint_ker_le N M hnc
  refine ⟨hker, hran, ?_, Submodule.finrank_mono hran⟩
  have hdim := Submodule.finrank_mono hker
  have hl := L.mulVecLin.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

end FractionalPowers

end Support

section SupportFactorization

open Module LinearMap

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ F] in
private theorem apply_projected {A : E →ₗ[ℂ] F} {K : Submodule ℂ E} (h : K ≤ A.ker) (x : E) :
    A ((Kᗮ.orthogonalProjectionOnto x : Kᗮ) : E) = A x := by
  have hm : x - Kᗮ.starProjection x ∈ K := by
    simpa only [Submodule.orthogonal_orthogonal] using
      (Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) x)
  have hz : A (x - Kᗮ.starProjection x) = 0 := h hm
  exact (sub_eq_zero.mp ((A.map_sub _ _).symm.trans hz)).symm

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
/-- Orthogonal compression onto the four support spaces of a triangle.  The
middle block uses its complete initial and final support spaces. Each space
has dimension at most the rank of the middle block. -/
theorem triangle_factors_on_supports (L : E →ₗ[ℂ] F) (M : E →ₗ[ℂ] G) (N : H →ₗ[ℂ] G)
    (hker : M.ker ≤ L.ker) (hran : N.range ≤ M.range) :
    ∃ (L' : M.kerᗮ →ₗ[ℂ] L.range) (M' : M.kerᗮ →ₗ[ℂ] M.range)
      (N' : N.kerᗮ →ₗ[ℂ] M.range),
      (∀ x, (L' (M.kerᗮ.orthogonalProjectionOnto x) : F) = L x) ∧
      (∀ x, (M' (M.kerᗮ.orthogonalProjectionOnto x) : G) = M x) ∧
      (∀ x, (N' (N.kerᗮ.orthogonalProjectionOnto x) : G) = N x) ∧
      finrank ℂ L.range ≤ finrank ℂ M.range ∧
      finrank ℂ M.kerᗮ = finrank ℂ M.range ∧
      finrank ℂ N.kerᗮ ≤ finrank ℂ M.range := by
  let L' := L.rangeRestrict.comp M.kerᗮ.subtype
  let M' := M.rangeRestrict.comp M.kerᗮ.subtype
  let N' := (N.codRestrict M.range (fun x => hran ⟨x, rfl⟩)).comp N.kerᗮ.subtype
  refine ⟨L', M', N', apply_projected hker, apply_projected le_rfl,
    apply_projected le_rfl, ?_, ?_, ?_⟩
  · have hk := Submodule.finrank_mono hker
    have hL := L.finrank_range_add_finrank_ker
    have hM := M.finrank_range_add_finrank_ker
    omega
  · have h₁ := M.ker.finrank_add_finrank_orthogonal
    have h₂ := M.finrank_range_add_finrank_ker
    omega
  · have h₁ := N.ker.finrank_add_finrank_orthogonal
    have h₂ := N.finrank_range_add_finrank_ker
    have h₃ := Submodule.finrank_mono hran
    omega

end SupportFactorization

section IsometricPadding

open Matrix Polynomial
open scoped MatrixOrder ComplexOrder

private theorem nonzero_roots_X_pow_mul (d : ℕ) (q : ℂ[X]) (hq : q ≠ 0) :
    ((X ^ d * q).roots.filter (· ≠ 0)) = q.roots.filter (· ≠ 0) := by
  classical
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hq),
    Polynomial.roots_X_pow, Multiset.filter_add]
  have h : ∀ k : ℕ, (k • ({0} : Multiset ℂ)).filter (· ≠ 0) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [succ_nsmul, Multiset.filter_add, ih]
  simp [h]

/-- The nonzero squared singular values, with multiplicity, are the nonzero
roots of the characteristic polynomial of the Gram matrix. -/
noncomputable def nonzeroGramSpectrum {r t : Type*} [Fintype r] [Fintype t] [DecidableEq t]
    (A : Matrix r t ℂ) : Multiset ℂ :=
  (A.conjTranspose * A).charpoly.roots.filter (· ≠ 0)

/-- Left and right isometries preserve the complete nonzero Gram spectrum,
including multiplicity, for rectangular matrices of different sizes. -/
theorem nonzeroGramSpectrum_isometric_sandwich {r s t u : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u] [DecidableEq r] [DecidableEq t] [DecidableEq u]
    (A : Matrix r t ℂ) (P : Matrix s r ℂ) (Q : Matrix u t ℂ)
    (hP : P.conjTranspose * P = 1) (hQ : Q.conjTranspose * Q = 1) :
    nonzeroGramSpectrum (P * A * Q.conjTranspose) = nonzeroGramSpectrum A := by
  let G := A.conjTranspose * A
  have hGram : (P * A * Q.conjTranspose).conjTranspose * (P * A * Q.conjTranspose) =
      Q * G * Q.conjTranspose := by
    simp [G, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc P.conjTranspose P, hP]
  have hswap := Matrix.charpoly_mul_comm' (Q * G) Q.conjTranspose
  rw [← Matrix.mul_assoc Q.conjTranspose Q, hQ, Matrix.one_mul] at hswap
  have hc := congrArg (fun f : ℂ[X] => f.roots.filter (· ≠ 0)) hswap
  rw [nonzero_roots_X_pow_mul _ _ (Matrix.charpoly_monic _).ne_zero,
      nonzero_roots_X_pow_mul _ _ (Matrix.charpoly_monic _).ne_zero] at hc
  simpa only [nonzeroGramSpectrum, hGram] using hc

private theorem sum_map_filter_nonzero (f : ℂ → ℂ) (hf : f 0 = 0) (s : Multiset ℂ) :
    ((s.filter (· ≠ 0)).map f).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => by_cases hz : z = 0 <;> simp [hz, hf, ih]

/-- The trace of a real power of a Gram matrix is the sum of the same power
of its nonzero eigenvalues. The exponent uses mathlib's CFC matrix power. -/
theorem trace_gram_rpow_eq_nonzero_sum {r t : Type*} [Fintype r] [Fintype t] [DecidableEq t]
    (A : Matrix r t ℂ) {p : ℝ} (hp : p ≠ 0) :
    ((A.conjTranspose * A) ^ p).trace =
      ((nonzeroGramSpectrum A).map (fun z => (Complex.ofReal (z.re ^ p)))).sum := by
  let G := A.conjTranspose * A
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  change (G ^ p).trace =
    (((G.charpoly.roots.filter (· ≠ 0)).map (fun z => (Complex.ofReal (z.re ^ p)))).sum)
  rw [sum_map_filter_nonzero _ (by simp [Real.zero_rpow hp]), hG.1.roots_charpoly_eq_eigenvalues,
    CFC.rpow_eq_cfc_real (Matrix.nonneg_iff_posSemidef.mpr hG), hG.1.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp [Multiset.map_map, Function.comp_def]

/-- The trace powers that define Schatten norms are unchanged by an isometric
sandwich. Together with the support factorization this justifies discarding
zero singular directions. -/
theorem trace_gram_rpow_isometric_sandwich {r s t u : Type*}
    [Fintype r] [Fintype s] [Fintype t] [Fintype u] [DecidableEq r] [DecidableEq t] [DecidableEq u]
    (A : Matrix r t ℂ) (P : Matrix s r ℂ) (Q : Matrix u t ℂ)
    (hP : P.conjTranspose * P = 1) (hQ : Q.conjTranspose * Q = 1) {p : ℝ} (hp : p ≠ 0) :
    (((P * A * Q.conjTranspose).conjTranspose * (P * A * Q.conjTranspose)) ^ p).trace =
      ((A.conjTranspose * A) ^ p).trace := by
  rw [trace_gram_rpow_eq_nonzero_sum _ hp, trace_gram_rpow_eq_nonzero_sum _ hp,
    nonzeroGramSpectrum_isometric_sandwich A P Q hP hQ]

end IsometricPadding

section HilbertSchmidt

/-- Squared Hilbert–Schmidt norm as the sum of squared moduli of the entries. -/
noncomputable def hsMass {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)

/-- The Hilbert–Schmidt norm (Schatten order two). -/
noncomputable def hsNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : ℝ := Real.sqrt (hsMass A)

private theorem hsMass_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : 0 ≤ hsMass A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Agreement of the entrywise definition with `Tr (A* A)`. -/
theorem trace_adjoint_mul_eq_hsMass {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : (A.conjTranspose * A).trace = (hsMass A : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hsMass, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

/-- Decomposition of the Hilbert–Schmidt mass of a rectangular block triangle. -/
theorem hsMass_triangle {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    (L : Matrix ι μ ℂ) (M : Matrix κ μ ℂ) (N : Matrix κ ν ℂ) :
    hsMass (Matrix.fromBlocks L 0 M N) = hsMass L + hsMass M + hsMass N := by
  simp [hsMass, Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]

private theorem hsMass_scalar_triangle (a b c : ℝ) :
    hsMass (!![(a : ℂ), 0; (b : ℂ), (c : ℂ)] : Mat₂) = a * a + b * b + c * c := by
  simp [hsMass, Fin.sum_univ_two, Complex.normSq_ofReal, add_assoc]

/-- Schatten norm compression is an equality at order two for every rectangular
block triangle. The right hand side is the norm of its scalar compression. -/
theorem hilbertSchmidt_triangle_compression {ι κ μ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    (L : Matrix ι μ ℂ) (M : Matrix κ μ ℂ) (N : Matrix κ ν ℂ) :
    hsNorm (Matrix.fromBlocks L 0 M N) =
      hsNorm (!![(hsNorm L : ℂ), 0; (hsNorm M : ℂ), (hsNorm N : ℂ)] : Mat₂) := by
  change Real.sqrt (hsMass (Matrix.fromBlocks L 0 M N)) = Real.sqrt _
  rw [hsMass_triangle, hsMass_scalar_triangle]
  simp only [hsNorm, Real.mul_self_sqrt (hsMass_nonneg _)]

end HilbertSchmidt

end Renyi.BlockAlgebra
