import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Linarith

/-! A common coordinate realization of two isometric frames, used for splitting the environment. -/
noncomputable section
namespace Renyi.FrameSplitting
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder
variable {n e : Type*} [Fintype n] [DecidableEq n] [Fintype e]

private lemma conj_mul (U : Matrix.unitaryGroup n ℂ) : U.valᴴ * U.val = 1 :=
  (Matrix.mem_unitaryGroup_iff_isometry U.val |>.mp U.prop).1

private lemma overlap_defect (A B : Matrix e n ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (1 - (Aᴴ * B)ᴴ * (Aᴴ * B)).PosSemidef := by
  set D := Aᴴ * B
  have eqn : (B - A * D)ᴴ * (B - A * D) = 1 - Dᴴ * D := by
    have hcross : Bᴴ * A = Dᴴ := by simp [D]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, hB, ← Matrix.mul_assoc Bᴴ A, hcross,
      Matrix.mul_assoc Dᴴ Aᴴ B, Matrix.mul_assoc Dᴴ Aᴴ (A * D),
      ← Matrix.mul_assoc Aᴴ A, hA, one_mul]
    change 1 - Dᴴ * D - (Dᴴ * D - Dᴴ * D) = _
    abel
  rw [← eqn]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma diagonal_phase (a b : n → ℝ) (h : ∀ i, a i ^ 2 + b i ^ 2 = 1) :
    Matrix.diagonal (fun i => (a i : ℂ) + Complex.I * b i) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  have hn : Complex.normSq ((a i : ℂ) + Complex.I * b i) = 1 := by
    simpa [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] using h i
  change (starRingEnd ℂ) _ * _ = 1
  rw [← Complex.normSq_eq_conj_mul_self, hn]
  rfl

/-- The overlap of any two isometric frames is the midpoint of two unitaries. -/
theorem exists_unitary_overlap (A B : Matrix e n ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ∃ U V : Matrix.unitaryGroup n ℂ, U.val + V.val = Aᴴ * B + Aᴴ * B := by
  let C := Aᴴ * B
  let hH := Matrix.isHermitian_conjTranspose_mul_self C
  let a : n → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (a i : ℂ))
  obtain ⟨S,T,heq⟩ := Matrix.exists_svd_sqrt_eigenvalues C
  change C = S.val * D * T.valᴴ at heq
  have hD : Dᴴ = D := by simp [D, Matrix.diagonal_conjTranspose]
  have h : (T.valᴴ * (1 - Cᴴ * C) * T.val).PosSemidef :=
    (overlap_defect A B hA hB).conjTranspose_mul_mul_same T.val
  have hid : T.valᴴ * (1 - Cᴴ * C) * T.val = 1 - D * D := by
    rw [heq]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, mul_sub,
      sub_mul, mul_one]
    simp only [mul_assoc]
    simp only [← mul_assoc T.valᴴ T.val, ← mul_assoc S.valᴴ S.val,
      conj_mul, one_mul, mul_one]
  rw [hid] at h
  have ha (i : n) : a i ^ 2 ≤ 1 := by
    have hd := h.diag_nonneg (i := i)
    simpa [D, Matrix.diagonal_mul_diagonal, Complex.le_def, pow_two] using hd
  let b : n → ℝ := fun i => Real.sqrt (1 - a i ^ 2)
  have hb (i : n) : a i ^ 2 + b i ^ 2 = 1 := by
    rw [show b i ^ 2 = 1 - a i ^ 2 from Real.sq_sqrt (by linarith [ha i])]
    ring
  let P : Matrix.unitaryGroup n ℂ := ⟨_, diagonal_phase a b hb⟩
  let Q : Matrix.unitaryGroup n ℂ := ⟨_, diagonal_phase a (fun i => -b i) (by simpa using hb)⟩
  refine ⟨S * P * star T, S * Q * star T, ?_⟩
  change S.val * P.val * T.valᴴ + S.val * Q.val * T.valᴴ = C + C
  rw [heq, ← add_mul, ← mul_add, ← add_mul, ← mul_add]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst j
    simp [P,Q,D]
    ring
  · simp [P,Q,D,Matrix.diagonal_apply_ne _ hij]

/-- Stack the two unscaled branches. Each restricts to the identity on the first
frame, and to a unitary on the second frame. The squared Gram matrix of the
stack is twice the Gram matrix of the original frame pair. -/
def branchStack (U V : Matrix.unitaryGroup n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromRows (Matrix.fromCols 1 U.val) (Matrix.fromCols 1 V.val)

theorem branchStack_gram (A B : Matrix e n ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (U V : Matrix.unitaryGroup n ℂ) (hmid : U.val + V.val = Aᴴ * B + Aᴴ * B) :
    (branchStack U V)ᴴ * branchStack U V =
      (Matrix.fromCols A B)ᴴ * Matrix.fromCols A B + (Matrix.fromCols A B)ᴴ * Matrix.fromCols A B := by
  have hadj : U.valᴴ + V.valᴴ = Bᴴ * A + Bᴴ * A := by
    simpa using congrArg Matrix.conjTranspose hmid
  simp only [branchStack, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromRows_mul_fromCols, Matrix.conjTranspose_one, one_mul, mul_one,
    Matrix.fromBlocks_add, conj_mul, hA, hB, hmid, hadj]

/-- Splitting two equal-dimensional isometric frames on their actual joint range.
The single map stores the two unscaled branch outputs in its two coordinate
summands. It is well-defined even when the original frames intersect. -/
theorem split_frame_range (A B : Matrix e n ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    let F := (Matrix.fromCols A B).mulVecLin
    ∃ (U V : Matrix.unitaryGroup n ℂ) (K : LinearMap.range F →ₗ[ℂ] (n ⊕ n → ℂ)),
      K.comp F.rangeRestrict = (branchStack U V).mulVecLin ∧
      (branchStack U V)ᴴ * branchStack U V =
        (Matrix.fromCols A B)ᴴ * Matrix.fromCols A B + (Matrix.fromCols A B)ᴴ * Matrix.fromCols A B := by
  classical
  let R := Matrix.fromCols A B
  let F := R.mulVecLin
  obtain ⟨U,V,hm⟩ := exists_unitary_overlap A B hA hB
  let G := branchStack U V
  have hg : Gᴴ * G = Rᴴ * R + Rᴴ * R := branchStack_gram A B hA hB U V hm
  have hker : LinearMap.ker F ≤ LinearMap.ker G.mulVecLin := by
    rw [← Matrix.ker_mulVecLin_conjTranspose_mul_self G, hg]
    intro x hx
    change R *ᵥ x = 0 at hx
    change (Rᴴ * R + Rᴴ * R) *ᵥ x = 0
    simp [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx]
  let K := ((LinearMap.ker F).liftQ G.mulVecLin hker).comp F.quotKerEquivRange.symm.toLinearMap
  refine ⟨U,V,K,?_,hg⟩
  apply LinearMap.ext
  intro x
  change (LinearMap.ker F).liftQ G.mulVecLin hker
    (F.quotKerEquivRange.symm ⟨F x, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- Replacing two environment frames by the two unitary branches preserves
the reduced density operator on average. The coefficient matrices `P,Q`
may already include Schmidt weights and additional output indices. -/
theorem reduced_output_split {k : Type*} (A B : Matrix e n ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (P Q : Matrix k n ℂ) :
    ∃ U V : Matrix.unitaryGroup n ℂ,
      let X := P * Aᴴ + Q * Bᴴ
      let X₁ := P + Q * U.valᴴ
      let X₂ := P + Q * V.valᴴ
      X₁ * X₁ᴴ + X₂ * X₂ᴴ = X * Xᴴ + X * Xᴴ := by
  obtain ⟨U,V,hm⟩ := exists_unitary_overlap A B hA hB
  refine ⟨U,V,?_⟩
  dsimp only
  have hm' : U.valᴴ + V.valᴴ = Bᴴ * A + Bᴴ * A := by simpa using congrArg Matrix.conjTranspose hm
  have h₁ := congrArg (fun T : Matrix n n ℂ => P * T * Qᴴ) hm
  have h₂ := congrArg (fun T : Matrix n n ℂ => Q * T * Pᴴ) hm'
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] at h₁ h₂
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val,
    ← Matrix.mul_assoc V.valᴴ V.val, ← Matrix.mul_assoc Aᴴ A, ← Matrix.mul_assoc Bᴴ B,
    conj_mul, hA, hB, Matrix.one_mul]
  abel_nf at h₁ h₂ ⊢
  have hh := congrArg₂ (· + ·) h₁ h₂
  grind only [add_comm, add_left_comm, add_assoc]

end Renyi.FrameSplitting
