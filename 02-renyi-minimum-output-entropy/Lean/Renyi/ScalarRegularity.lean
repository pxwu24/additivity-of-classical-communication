import Renyi.OuterPinching
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Regularity of the scalar triangle

Continuity up to a zero middle block and positive homogeneity in the three
Gram masses allow the perspective argument to include the boundary.
-/
noncomputable section
namespace Renyi.OuterPinching
open Matrix Renyi.DiagonalMoments
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive powers remain continuous at the singular boundary of the cone. -/
theorem rpow_continuousOn {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun A : Matrix ι ι ℂ => A ^ p) {a | 0 ≤ a} := by
  lift p to ℝ≥0 using hp.le
  have hp' : 0 < p := hp
  simp_rw [← CFC.nnrpow_eq_rpow hp']
  exact CFC.continuousOn_nnrpow p

/-- Varying the middle mass continuously, including at zero. -/
theorem scalar_cont {p : ℝ} (hp : 0 < p) :
    ∀ x z, 0 ≤ x → 0 ≤ z → ContinuousOn (fun y => scalar p x y z) (Set.Ici 0) := by
  intro x z _ _
  let e := (2 * p)⁻¹
  let Z (y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![↑(x ^ e), 0; ↑(y ^ e), ↑(z ^ e)]
  have he : 0 ≤ e := inv_nonneg.mpr (mul_nonneg two_pos.le hp.le)
  have hz : Continuous Z := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (Real.continuous_rpow_const he)
    · exact continuous_const
  have hg : Continuous (fun y => (Z y * (Z y)ᴴ) ^ p) := by
    apply continuousOn_univ.mp
    exact (rpow_continuousOn hp).comp (hz.matrix_mul hz.matrix_conjTranspose).continuousOn
      (fun x _ => (posSemidef_self_mul_conjTranspose (Z x)).nonneg)
  exact (Complex.continuous_re.comp hg.matrix_trace).continuousOn

/-- Scalar multiplication commutes with the real matrix power on the positive cone. -/
theorem rpow_smul {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (p : ℝ) :
    (t • A) ^ p = t ^ p • (A ^ p) := by
  let U := hA.isHermitian.eigenvectorUnitary.val
  let x := hA.isHermitian.eigenvalues
  have hx (i : ι) : 0 ≤ x i := hA.eigenvalues_nonneg i
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.property
  have he : A = U * diagonal (fun i => (x i : ℂ)) * Uᴴ := by
    rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hd (r : ℝ) (v : ι → ℝ) :
      r • diagonal (fun i => (v i : ℂ)) = diagonal (fun i => ((r * v i : ℝ) : ℂ)) := by
    rw [← diagonal_smul]
    simp [Pi.smul_def, Complex.real_smul]
  have hpos (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
      (diagonal (fun i => (v i : ℂ))).PosSemidef :=
    PosSemidef.diagonal (fun i => by simpa using hv i)
  have htx (i : ι) := mul_nonneg ht (hx i)
  rw [he, ← Matrix.smul_mul, ← Matrix.mul_smul, hd,
    rpow_conjugate _ _ _ hu (hpos _ htx), rpow_conjugate _ _ _ hu (hpos _ hx),
    rpow_diagonal _ htx, rpow_diagonal _ hx, ← Matrix.smul_mul, ← Matrix.mul_smul, hd]
  have hpow (i : ι) : (t * x i) ^ p = t ^ p * x i ^ p := Real.mul_rpow ht (hx i)
  simp only [hpow]

/-- Homogeneity of the scalar triangle in mass coordinates, including zero scale. -/
theorem scalar_hom {p : ℝ} (hp : 0 < p) :
    ∀ t x y z, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      scalar p (t * x) (t * y) (t * z) = t * scalar p x y z := by
  intro t x y z ht hx hy hz
  let e := (2 * p)⁻¹
  let Z (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![↑(a ^ e), 0; ↑(b ^ e), ↑(c ^ e)]
  have hs : Z (t * x) (t * y) (t * z) = t ^ e • Z x y z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, Real.mul_rpow ht hx, Real.mul_rpow ht hy, Real.mul_rpow ht hz, Complex.real_smul]
  have he : (t ^ e * t ^ e) ^ p = t := by
    rw [← pow_two, ← Real.rpow_two, ← Real.rpow_mul (Real.rpow_nonneg ht e)]
    exact Real.rpow_inv_rpow ht (mul_pos two_pos hp).ne'
  change ((Z (t * x) (t * y) (t * z) * (Z (t * x) (t * y) (t * z))ᴴ) ^ p).trace.re =
    t * ((Z x y z * (Z x y z)ᴴ) ^ p).trace.re
  rw [hs, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    rpow_smul (posSemidef_self_mul_conjTranspose _) (mul_self_nonneg _), he,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re]

end Renyi.OuterPinching
