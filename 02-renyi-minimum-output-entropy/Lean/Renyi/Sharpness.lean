import Renyi.TriangularCompression

/-! # Sharpness of triangular compression

Every nonnegative triple of prescribed block norms is attained with equality
on a common diagonal coordinate. The construction works for every positive
Schatten index, independent of the direction of the compression inequality.
-/
noncomputable section
namespace Renyi.OuterPinching
open Matrix Renyi.DiagonalMoments Renyi.TriangularNormalForm
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A block whose only possibly nonzero entry is `x` at `(i,i)`. -/
def spike (i : ι) (x : ℝ) : Matrix ι ι ℂ :=
  diagonal (fun j => ((if j = i then x else 0 : ℝ) : ℂ))

private theorem spike_mass (i : ι) {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    mass p (spike i x) = x ^ (2*p) := by
  unfold mass spike
  rw [gram_diagonal (fun j => if j = i then x else 0)
    (fun _ => ite_nonneg hx le_rfl), Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, Real.zero_rpow (mul_pos two_pos hp).ne']
  · simp

/-- Equality in Theorem 1.2 for any prescribed triple of block norms.
With `q = 2*p`, the first three identities fix the Schatten q-norms
and the fourth identifies the norm of the full block triangle. -/
theorem compression_sharp (i : ι) {p x y z : ℝ} (hp : 0 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let L := spike i x
    let M := spike i y
    let N := spike i z
    (mass p L) ^ ((2*p)⁻¹) = x ∧
    (mass p M) ^ ((2*p)⁻¹) = y ∧
    (mass p N) ^ ((2*p)⁻¹) = z ∧
    (scalar p (mass p L) (mass p M) (mass p N)) ^ ((2*p)⁻¹) =
      (mass p (fromBlocks L 0 M N)) ^ ((2*p)⁻¹) := by
  have he := (mul_pos two_pos hp).ne'
  dsimp only
  rw [spike_mass i hp hx, spike_mass i hp hy, spike_mass i hp hz,
    Real.rpow_rpow_inv hx he, Real.rpow_rpow_inv hy he, Real.rpow_rpow_inv hz he]
  refine ⟨rfl, rfl, rfl, congrArg (fun w : ℝ => w ^ ((2*p)⁻¹)) ?_⟩
  unfold scalar spike mass
  dsimp only
  rw [Real.rpow_rpow_inv hx he, Real.rpow_rpow_inv hy he, Real.rpow_rpow_inv hz he,
    gram_triangle, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hzero : (!![(0 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    have hpow : (0 : Matrix (Fin 2) (Fin 2) ℂ) ^ p = 0 := CFC.zero_rpow hp.ne'
    simp only [hj, ↓reduceIte, Complex.ofReal_zero, hzero, Matrix.zero_mul, hpow,
      Matrix.trace_zero, Complex.zero_re]
  · simp

end Renyi.OuterPinching
