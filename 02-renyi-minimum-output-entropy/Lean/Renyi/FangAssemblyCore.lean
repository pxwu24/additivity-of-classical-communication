import Renyi.SquarePadding
import Renyi.FromCompression
import QuantumInfo.ForMathlib.Matrix

/-! Changes of coordinates, powers of diagonal Grams, and the row permutation
relating the central-diagonal zero block to the lower triangular convention. -/
noncomputable section
namespace Renyi.FangAssemblyCore
open Matrix RenyiAntinorm Renyi.GeneralCompression
open scoped Matrix MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mass_biisometry {p : ℝ} (hp : p ≠ 0) (R A T : Matrix ι ι ℂ)
    (hR : Rᴴ*R=1) (hT : T*Tᴴ=1) : gramMass p (R*A*T) = gramMass p A := by
  have h := BlockAlgebra.trace_gram_rpow_isometric_sandwich Aᴴ Tᴴ R
    (by simpa using hT) hR hp
  unfold gramMass trPower
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using
    congrArg (fun z : ℂ => z.re) h

theorem mass_adjoint {p : ℝ} (hp : p ≠ 0) (C : Matrix ι ι ℂ) :
    trPower p (Cᴴ*C) = gramMass p C := by
  rw [gramMass,trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self _),
    trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose _)]
  exact (PureOutput.complementary_moment C hp).symm

theorem mass_eq_sum_diag_power (p : ℝ) (s : ι → ℝ) :
    gramMass p (diagonal (fun i => (s i : ℂ))) = ∑ i, (s i ^ 2)^p := by
  let A : Matrix ι ι ℂ := diagonal (fun i => (s i : ℂ))
  have hh : A*Aᴴ = diagonal (fun i => (((s i)^2 : ℝ) : ℂ)) := by
    simp only [A, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    ext i
    simp [pow_two]
  change trPower p (A*Aᴴ) = _
  rw [trPower, CFC.rpow_eq_cfc_real (posSemidef_self_mul_conjTranspose A).nonneg,
    hh]
  have e := Matrix.cfc_diagonal (𝕜 := ℂ) (fun i => (s i)^2) (fun x => x^p)
  trans (Matrix.diagonal (fun i => ((((s i)^2)^p : ℝ) : ℂ))).trace.re
  · exact congrArg (fun (Z : Matrix ι ι ℂ) => Z.trace.re) e
  · simp [Matrix.trace_diagonal,Complex.re_sum]

theorem norm_square_power {p : ℝ} (hp : 0<p) (A : Matrix ι ι ℂ) :
    (gramNorm p A ^ 2)^p = gramMass p A := by
  rw [gramNorm,← Real.rpow_natCast _ 2, ← Real.rpow_mul (gramMass_nonneg p A),
      ← Real.rpow_mul (gramMass_nonneg p A)]
  convert! Real.rpow_one (gramMass p A) using 2
  push_cast
  field_simp

theorem triangle_mass_swap (p : ℝ) (hp : p ≠ 0) (L M N : Matrix ι ι ℂ) :
    gramMass p (fromBlocks L 0 M N) = gramMass p (fromBlocks M N L 0) := by
  let I : Matrix ι ι ℂ := 1
  let S := fromBlocks 0 I I 0
  have hS : Sᴴ * S = 1 := by
    simp [S,I,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_one]
  have h := mass_biisometry hp S (fromBlocks L 0 M N) 1 hS (by simp)
  simpa [S,I,fromBlocks_multiply] using h.symm

/-- The square-matrix mass comparison in the zero-bottom-right convention. -/
def SquareMassBound (p : ℝ) (A B C : Matrix ι ι ℂ) : Prop :=
  gramMass p (fromBlocks A B C 0) ≤ gramMass p
    (ScalarTriangle.triangle (gramNorm p C) (gramNorm p A) (gramNorm p B))

/-- Reduction to diagonal middle block using its left and right singular bases. -/
theorem square_mass_of_decomposition {p : ℝ} (hp : p ≠ 0)
    (A B C : Matrix ι ι ℂ) (U V : Matrix.unitaryGroup ι ℂ) (s : ι → ℝ)
    (hA : A = (U : Matrix ι ι ℂ) * diagonal (fun i => (s i : ℂ)) * star V)
    (hd : ∀ B' C' : Matrix ι ι ℂ,
      SquareMassBound p (diagonal (fun i => (s i : ℂ))) B' C') : SquareMassBound p A B C := by
  let R : Matrix ι ι ℂ := (star U : Matrix ι ι ℂ)
  let T : Matrix ι ι ℂ := V
  have hR : Rᴴ*R = 1 := by simp [R, ← Matrix.star_eq_conjTranspose]
  have hT : T*Tᴴ = 1 := by simp [T, ← Matrix.star_eq_conjTranspose]
  have hUR : R*(U : Matrix ι ι ℂ) = 1 := by simp [R]
  have hVT : (star V : Matrix ι ι ℂ)*T = 1 := by simp [T]
  have hdiag : R*A*T = diagonal (fun i => (s i : ℂ)) := by
    rw [hA]
    simp only [Unitary.coe_star, mul_assoc, ← mul_assoc R (U : Matrix ι ι ℂ),
      hUR, one_mul, hVT, mul_one]
  let RI := fromBlocks R 0 0 (1 : Matrix ι ι ℂ)
  let TI := fromBlocks T 0 0 (1 : Matrix ι ι ℂ)
  have hRI : RIᴴ*RI=1 := by simp [RI, fromBlocks_conjTranspose,fromBlocks_multiply,hR,fromBlocks_one]
  have hTI : TI*TIᴴ=1 := by simp [TI, fromBlocks_conjTranspose,fromBlocks_multiply,hT,fromBlocks_one]
  have hZ := mass_biisometry hp RI (fromBlocks A B C 0) TI hRI hTI
  have hB := mass_biisometry hp R B 1 hR (by simp)
  have hC := mass_biisometry hp 1 C T (by simp) hT
  have hM := mass_biisometry hp R A T hR hT
  simp only [one_mul, mul_one] at hB hC
  have cov : RI * fromBlocks A B C 0 * TI = fromBlocks (R*A*T) (R*B) (C*T) 0 := by
    simp [RI,TI,fromBlocks_multiply]
  rw [cov] at hZ
  have hb := hd (R*B) (C*T)
  unfold SquareMassBound at hb ⊢
  rw [← hdiag,hZ] at hb
  simpa only [gramNorm,hB,hC,hM] using hb

theorem upper_of_square_mass {p : ℝ} (hp : 0 < p) (L M N : Matrix ι ι ℂ)
    (h : SquareMassBound p M N L) : UpperCompressionAt p L M N := by
  unfold UpperCompressionAt
  apply Real.rpow_le_rpow (gramMass_nonneg p _) _ (by positivity : 0 ≤ (2*p)⁻¹)
  rw [triangle_mass_swap p hp.ne' L M N]
  exact h

end Renyi.FangAssemblyCore
