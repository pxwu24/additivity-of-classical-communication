import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Gram moments for diagonal blocks

The trace of a real power of a triangular Gram matrix with diagonal blocks splits
into the traces of the corresponding two-dimensional Gram powers. We use the
actual matrix functional calculus, including at singular matrices.
-/
noncomputable section
namespace Renyi.DiagonalMoments
open Matrix Unitary
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem diagonal_intertwine (x : ι → ℝ) (y : κ → ℝ) (V : Matrix ι κ ℂ)
    (h : diagonal (fun i => (x i : ℂ)) * V = V * diagonal (fun j => (y j : ℂ)))
    (f : ℝ → ℝ) :
    diagonal (fun i => (f (x i) : ℂ)) * V = V * diagonal (fun j => (f (y j) : ℂ)) := by
  ext i j
  have e := congrArg (fun A => A i j) h
  simp only [diagonal_mul, mul_diagonal] at e ⊢
  by_cases hv : V i j = 0
  · simp [hv]
  have hxy : x i = y j := Complex.ofReal_injective
    (mul_right_cancel₀ hv (e.trans (mul_comm ..)))
  rw [hxy, mul_comm]

/-- Rectangular intertwiners are preserved by every real power on positive matrices. -/
theorem rpow_intertwine {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (V : Matrix ι κ ℂ) (h : A * V = V * B)
    (p : ℝ) : A ^ p * V = V * B ^ p := by
  let U := ha.isHermitian.eigenvectorUnitary
  let W := hb.isHermitian.eigenvectorUnitary
  let x := ha.isHermitian.eigenvalues
  let y := hb.isHermitian.eigenvalues
  have hu : (U.val) * star (U.val) = 1 := Unitary.mul_star_self_of_mem U.property
  have huw : star (U.val) * U.val = 1 := Unitary.star_mul_self_of_mem U.property
  have hw : W.val * star W.val = 1 := Unitary.mul_star_self_of_mem W.property
  have hww : star W.val * W.val = 1 := Unitary.star_mul_self_of_mem W.property
  have e : diagonal (fun i => (x i : ℂ)) * (star U.val * V * W.val) =
      (star U.val * V * W.val) * diagonal (fun j => (y j : ℂ)) := by
    have k := congrArg (fun X => star U.val * X * W.val) h
    rw [ha.isHermitian.spectral_theorem, hb.isHermitian.spectral_theorem,
      conjStarAlgAut_apply, conjStarAlgAut_apply] at k
    change star U.val * (U.val * diagonal (fun i => (x i : ℂ)) * star U.val * V) * W.val =
      star U.val * (V * (W.val * diagonal (fun j => (y j : ℂ)) * star W.val)) * W.val at k
    simp only [Matrix.mul_assoc, hww, Matrix.mul_one] at k
    rw [← Matrix.mul_assoc (star U.val) U.val, huw, Matrix.one_mul] at k
    simpa only [Matrix.mul_assoc] using k
  have g := congrArg (fun X => U.val * X * star W.val)
    (diagonal_intertwine x y _ e (fun t => t ^ p))
  simp only [Matrix.mul_assoc, hw, Matrix.mul_one] at g
  rw [← Matrix.mul_assoc U.val (star U.val), hu, Matrix.one_mul] at g
  rw [CFC.rpow_eq_cfc_real ha.nonneg, CFC.rpow_eq_cfc_real hb.nonneg,
    ha.isHermitian.cfc_eq, hb.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
    Matrix.IsHermitian.cfc, conjStarAlgAut_apply, conjStarAlgAut_apply]
  simp only [Matrix.mul_assoc]
  exact g

/-- The real matrix power acts entrywise on a nonnegative diagonal. -/
theorem rpow_diagonal (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (p : ℝ) :
    (diagonal (fun i => (x i : ℂ))) ^ p = diagonal (fun i => ((x i ^ p : ℝ) : ℂ)) := by
  have ha : (diagonal (fun i => (x i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by simpa using hx i)
  let U := ha.isHermitian.eigenvectorUnitary
  let y := ha.isHermitian.eigenvalues
  have hu : U.val * star U.val = 1 := Unitary.mul_star_self_of_mem U.property
  have huw : star U.val * U.val = 1 := Unitary.star_mul_self_of_mem U.property
  have e : diagonal (fun i => (x i : ℂ)) * U.val =
      U.val * diagonal (fun j => (y j : ℂ)) := by
    have k := congrArg (fun X => X * U.val) ha.isHermitian.spectral_theorem
    rw [conjStarAlgAut_apply] at k
    change diagonal (fun i => (x i : ℂ)) * U.val =
      U.val * diagonal (fun j => (y j : ℂ)) * star U.val * U.val at k
    rw [Matrix.mul_assoc, huw, Matrix.mul_one] at k
    exact k
  have g := diagonal_intertwine x y _ e (fun t => t ^ p)
  rw [CFC.rpow_eq_cfc_real ha.nonneg, ha.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
    conjStarAlgAut_apply]
  change U.val * diagonal (fun j => ((y j ^ p : ℝ) : ℂ)) * star U.val = _
  rw [← g, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- Gram moment of a diagonal matrix with nonnegative real entries. -/
theorem gram_diagonal (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (p : ℝ) :
    let A := diagonal (fun i => (x i : ℂ))
    ((A * Aᴴ) ^ p).trace.re = ∑ i, (x i) ^ (2*p) := by
  intro A
  have e : A * Aᴴ = diagonal (fun i => ((x i * x i : ℝ) : ℂ)) := by
    simp [A, diagonal_conjTranspose, diagonal_mul_diagonal, Pi.star_def]
  rw [e, rpow_diagonal _ (fun i => mul_self_nonneg (x i)) p, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re, Real.rpow_mul (hx i), Real.rpow_two, pow_two]

/-- The two coordinates attached to a given diagonal entry. -/
private def inclusion (i : ι) : Matrix (ι ⊕ ι) (Fin 2) ℂ :=
  Matrix.of (fun j k =>
    if k = 0 then (if j = Sum.inl i then 1 else 0)
    else (if j = Sum.inr i then 1 else 0))

private theorem mul_inclusion_zero (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (j : ι ⊕ ι) (i : ι) :
    (R * inclusion i) j 0 = R j (Sum.inl i) := by
  simp [Matrix.mul_apply, inclusion]

private theorem mul_inclusion_one (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (j : ι ⊕ ι) (i : ι) :
    (R * inclusion i) j 1 = R j (Sum.inr i) := by
  simp [Matrix.mul_apply, inclusion]

omit [Fintype ι] in
private theorem inclusion_mul_left (T : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : ι) (k : Fin 2) :
    (inclusion i * T) (Sum.inl j) k = if j = i then T 0 k else 0 := by
  by_cases hj : j = i <;> simp [Matrix.mul_apply, inclusion, hj]

omit [Fintype ι] in
private theorem inclusion_mul_right (T : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : ι) (k : Fin 2) :
    (inclusion i * T) (Sum.inr j) k = if j = i then T 1 k else 0 := by
  by_cases hj : j = i <;> simp [Matrix.mul_apply, inclusion, Fin.sum_univ_two, hj]

private theorem four_blocks (L K M N : ι → ℂ) (i : ι) :
    fromBlocks (diagonal L) (diagonal K) (diagonal M) (diagonal N) * inclusion i =
      inclusion i * !![L i, K i; M i, N i] := by
  ext j k
  cases j with
  | inl j =>
    fin_cases k <;> by_cases h : j = i <;>
      simp [mul_inclusion_zero, mul_inclusion_one, inclusion_mul_left, h]
  | inr j =>
    fin_cases k <;> by_cases h : j = i <;>
      simp [mul_inclusion_zero, mul_inclusion_one, inclusion_mul_right, h]

/-- Direct-sum reduction for any four diagonal blocks, with no nonsingularity
or positivity assumption. -/
theorem gram_four_diagonals (L K M N : ι → ℂ) (p : ℝ) :
    let Z := fromBlocks (diagonal L) (diagonal K) (diagonal M) (diagonal N)
    ((Z * Zᴴ) ^ p).trace.re =
      ∑ i, let T : Matrix (Fin 2) (Fin 2) ℂ := !![L i, K i; M i, N i]
           ((T * Tᴴ) ^ p).trace.re := by
  intro Z
  let T (i : ι) : Matrix (Fin 2) (Fin 2) ℂ := !![L i, K i; M i, N i]
  have hz (i : ι) : Z * inclusion i = inclusion i * T i := four_blocks L K M N i
  have hz' (i : ι) : Zᴴ * inclusion i = inclusion i * (T i)ᴴ := by
    have et : (T i)ᴴ = !![star (L i), star (M i); star (K i), star (N i)] := by
      ext j k
      fin_cases j <;> fin_cases k <;> rfl
    rw [et]
    simp only [Z, fromBlocks_conjTranspose, diagonal_conjTranspose]
    exact four_blocks (star L) (star M) (star K) (star N) i
  have he (i : ι) :
      (Z * Zᴴ) ^ p * inclusion i = inclusion i * (T i * (T i)ᴴ) ^ p := by
    apply rpow_intertwine (posSemidef_self_mul_conjTranspose _)
      (posSemidef_self_mul_conjTranspose _)
    rw [Matrix.mul_assoc, hz', ← Matrix.mul_assoc, hz, Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    Complex.re_sum, Fin.sum_univ_two]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₀ := congrArg (fun H => H (Sum.inl i) 0) (he i)
  have h₁ := congrArg (fun H => H (Sum.inr i) 1) (he i)
  simp only [mul_inclusion_zero, mul_inclusion_one, inclusion_mul_left,
    inclusion_mul_right, ite_true] at h₀ h₁
  rw [h₀, h₁]

/-- Diagonal block triangles split into scalar triangles in the left Gram moment. -/
theorem gram_triangle (L M N : ι → ℂ) (p : ℝ) :
    let Z := fromBlocks (diagonal L) 0 (diagonal M) (diagonal N)
    ((Z * Zᴴ) ^ p).trace.re =
      ∑ i, let T : Matrix (Fin 2) (Fin 2) ℂ := !![L i, 0; M i, N i]
           ((T * Tᴴ) ^ p).trace.re := by
  simpa only [diagonal_zero] using gram_four_diagonals L (fun _ => 0) M N p

/-- Spectral powers commute with unitary conjugation, even for singular input. -/
theorem rpow_conjugate (p : ℝ) (U A : Matrix ι ι ℂ) (hu : Uᴴ * U = 1)
    (ha : A.PosSemidef) : (U * A * Uᴴ) ^ p = U * (A ^ p) * Uᴴ := by
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  have h : U * A * Uᴴ * U = U * A := by
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  have k := rpow_intertwine (ha.mul_mul_conjTranspose_same U) ha U h p
  rw [← k, Matrix.mul_assoc _ U Uᴴ, hu', Matrix.mul_one]

/-- Unitary changes of the row and column bases preserve the left Gram moment. -/
theorem mass_bi (p : ℝ) (U A V : Matrix ι ι ℂ) (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1) :
    (((U * A * V) * (U * A * V)ᴴ) ^ p).trace.re = ((A * Aᴴ) ^ p).trace.re := by
  have e : U * A * V * (U * A * V)ᴴ = U * (A * Aᴴ) * Uᴴ := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (U * A) V,
        hv, Matrix.mul_one, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, rpow_conjugate p U _ hu (posSemidef_self_mul_conjTranspose A),
    trace_mul_cycle, hu, Matrix.one_mul]

end Renyi.DiagonalMoments

