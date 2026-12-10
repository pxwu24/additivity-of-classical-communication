import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two branches in principal-angle coordinates

These are the explicit maps in Lemma 3.1, after choosing the principal
vectors, and the determinant estimate at the end of Proposition 3.2.
-/

noncomputable section
open scoped BigOperators
namespace Renyi.SplitPlanes

variable {ι : Type*} [Fintype ι]

/-- Twice the branch probabilities use the squared norm of this linear map.
The actual Kraus map is this map divided by the real square root of two. -/
def branch (phase : ℂ) : ((ι → ℂ) × (ι → ℂ)) →ₗ[ℂ] (ι → ℂ) where
  toFun x i := x.1 i + phase * x.2 i
  map_add' x y := by ext i; simp [mul_add]; ring
  map_smul' s v := by ext i; simp; ring

/-- Euclidean squared norm in the chosen orthonormal coordinates. -/
def mass (x : ι → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

theorem branch_completeness (x y : ι → ℂ) :
    (mass (branch Complex.I (x, y)) + mass (branch (-Complex.I) (x, y))) / 2 =
      mass x + mass y := by
  unfold mass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [branch, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

omit [Fintype ι] in
theorem first_plane (phase : ℂ) (x : ι → ℂ) :
    branch phase (x, 0) = x := by
  ext i
  simp [branch]

private theorem phase_normSq (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    Complex.normSq ((c : ℂ) + Complex.I * s) = 1 ∧
      Complex.normSq ((c : ℂ) + (-Complex.I) * s) = 1 := by
  constructor <;> simpa [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] using h

/-- Both unscaled branches preserve the norm on the second principal plane.
This also covers zero principal angle. -/
theorem second_plane (c s : ι → ℝ) (h : ∀ i, c i ^ 2 + s i ^ 2 = 1) (w : ι → ℂ) :
    let v := (fun i => (c i : ℂ) * w i, fun i => (s i : ℂ) * w i)
    mass (branch Complex.I v) = mass w ∧ mass (branch (-Complex.I) v) = mass w := by
  dsimp only
  have each (phase : ℂ) (hn : ∀ i, Complex.normSq ((c i : ℂ) + phase * s i) = 1) :
      mass (branch phase (fun i => (c i : ℂ) * w i, fun i => (s i : ℂ) * w i)) = mass w := by
    unfold mass
    apply Finset.sum_congr rfl
    intro i _
    change Complex.normSq ((c i : ℂ) * w i + phase * ((s i : ℂ) * w i)) = _
    rw [← mul_assoc, ← add_mul, map_mul, hn, one_mul]
  exact ⟨each _ (fun i => (phase_normSq _ _ (h i)).1),
    each _ (fun i => (phase_normSq _ _ (h i)).2)⟩

/-- For the two Schmidt weights, the product of the squared exterior
Hilbert--Schmidt norms is at least the qubit minimum determinant. Here
`d` is its nonnegative square root and `a,b,c,e` are diagonal moduli. -/
theorem branch_determinant (w v a b c e d : ℝ)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hsum : w + v = 1) (hd : 0 ≤ d)
    (h₁ : d ≤ a * c) (h₂ : d ≤ b * e) :
    d ^ 2 ≤ (w * a ^ 2 + v * b ^ 2) * (w * c ^ 2 + v * e ^ 2) := by
  have h : d ≤ w * (a*c) + v * (b*e) := by
    calc
      d = w*d + v*d := by rw [← add_mul, hsum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ hw) (mul_le_mul_of_nonneg_left h₂ hv)
  have hsq := sq_le_sq' (by linarith : -(w*(a*c) + v*(b*e)) ≤ d) h
  have hdiff := mul_nonneg (mul_nonneg hw hv) (sq_nonneg (a*e-b*c))
  nlinarith

end Renyi.SplitPlanes
