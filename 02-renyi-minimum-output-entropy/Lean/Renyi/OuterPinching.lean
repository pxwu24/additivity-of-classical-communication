import Renyi.DiagonalMoments
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous pinching of the outer variables

We use one sign flip per coordinate. The analytic input is the midpoint
inequality for the actual trace functional on pairs of positive matrices.
All pinching and diagonal evaluation steps use the matrix functional calculus.
-/
noncomputable section
namespace Renyi.OuterPinching
open Matrix Renyi.DiagonalMoments
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def phi (p : ℝ) (s : ι → ℝ) (R T : Mat) : ℝ :=
  let Z := fromBlocks (R ^ ((2*p)⁻¹)) 0 (diagonal (fun i => (s i : ℂ))) (T ^ ((2*p)⁻¹))
  ((Z * Zᴴ) ^ p).trace.re

def mid (A B : Mat) : Mat := (1/2 : ℝ) • A + (1/2 : ℝ) • B

/-- The midpoint consequence of the manuscript's joint convexity theorem. -/
def JointMidpoint (p : ℝ) (s : ι → ℝ) : Prop :=
  ∀ A B C D : Mat, A.PosSemidef → B.PosSemidef → C.PosSemidef → D.PosSemidef →
    phi p s (mid A B) (mid C D) ≤ (phi p s A C + phi p s B D) / 2

private def flipAt (j : ι) : Mat :=
  diagonal (fun i => if i = j then (-1 : ℂ) else 1)

omit [Fintype ι] in
private theorem flip_star (j : ι) : (flipAt j)ᴴ = flipAt j := by
  ext i k
  by_cases h : i = k
  · subst k
    by_cases e : i = j <;> simp [flipAt, e]
  · simp [flipAt, h, Ne.symm h]

private theorem flip_unitary (j : ι) : (flipAt j)ᴴ * flipAt j = 1 := by
  rw [flip_star, flipAt, diagonal_mul_diagonal]
  ext i k
  by_cases h : i = k
  · subst k
    by_cases e : i = j <;> simp [e]
  · simp [h]

private theorem phi_flip (p : ℝ) (s : ι → ℝ) (j : ι) (A B : Mat)
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    phi p s (flipAt j * A * (flipAt j)ᴴ) (flipAt j * B * (flipAt j)ᴴ) =
      phi p s A B := by
  let U := flipAt j
  let W := fromBlocks U 0 0 U
  let D : Mat := diagonal (fun i => (s i : ℂ))
  have hu : Uᴴ * U = 1 := flip_unitary j
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  have hw : Wᴴ * W = 1 := by
    simp [W, fromBlocks_conjTranspose, fromBlocks_multiply, hu, fromBlocks_one]
  have hd : U * D * Uᴴ = D := by
    have hc : U * D = D * U := by
      simp only [U, D, flipAt, diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    rw [hc, Matrix.mul_assoc, hu', Matrix.mul_one]
  let Z := fromBlocks (A ^ ((2*p)⁻¹)) 0 D (B ^ ((2*p)⁻¹))
  have he : W * Z * Wᴴ =
      fromBlocks ((U * A * Uᴴ) ^ ((2*p)⁻¹)) 0 D ((U * B * Uᴴ) ^ ((2*p)⁻¹)) := by
    rw [rpow_conjugate _ _ _ hu ha, rpow_conjugate _ _ _ hu hb]
    simp [W, Z, fromBlocks_conjTranspose, fromBlocks_multiply, hd]
  have hm := mass_bi p W Z Wᴴ hw (by rw [conjTranspose_conjTranspose, hw])
  rw [he] at hm
  exact hm

private def pinch (S : Finset ι) (A : Mat) : Mat :=
  Matrix.of (fun i k => if i = k ∨ (i ∉ S ∧ k ∉ S) then A i k else 0)

private theorem pinch_insert (S : Finset ι) (j : ι) (A : Mat) :
    pinch (insert j S) A = mid (pinch S A) (flipAt j * pinch S A * (flipAt j)ᴴ) := by
  rw [flip_star]
  ext i k
  simp only [mid, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, flipAt,
    Matrix.mul_diagonal, Matrix.diagonal_mul, pinch, Matrix.of_apply, Finset.mem_insert]
  by_cases hi : i = j <;> by_cases hk : k = j
  · subst i; subst k; simp; ring
  · subst i; simp [hk, Ne.symm hk]; split_ifs <;> ring
  · subst k; simp [hi]
  · simp [hi, hk]; split_ifs <;> ring

omit [Fintype ι] in
private theorem pinch_empty (A : Mat) : pinch ∅ A = A := by
  ext i k
  simp [pinch]

private theorem pinch_all (A : Mat) : pinch Finset.univ A = diagonal (fun i => A i i) := by
  ext i k
  by_cases h : i = k <;> simp [pinch, h]

private theorem pinch_psd {A : Mat} (ha : A.PosSemidef) (S : Finset ι) :
    (pinch S A).PosSemidef := by
  induction S using Finset.induction_on with
  | empty => rwa [pinch_empty]
  | @insert j S _ ih =>
    rw [pinch_insert]
    have h : (0 : ℝ) ≤ 1/2 := by norm_num
    exact (ih.smul h).add ((ih.mul_mul_conjTranspose_same (flipAt j)).smul h)

/-- Sign averaging decreases the trace functional, including on the boundary. -/
theorem simultaneous_pinching {p : ℝ} {s : ι → ℝ} (h : JointMidpoint p s)
    {R T : Mat} (hr : R.PosSemidef) (ht : T.PosSemidef) :
    phi p s (diagonal (fun i => R i i)) (diagonal (fun i => T i i)) ≤ phi p s R T := by
  have aux (S : Finset ι) : phi p s (pinch S R) (pinch S T) ≤ phi p s R T := by
    induction S using Finset.induction_on with
    | empty => simp only [pinch_empty, le_refl]
    | @insert j S _ ih =>
      rw [pinch_insert, pinch_insert]
      have a := pinch_psd hr S
      have b := pinch_psd ht S
      refine le_trans (h _ _ _ _ a (a.mul_mul_conjTranspose_same (flipAt j))
        b (b.mul_mul_conjTranspose_same (flipAt j))) ?_
      rw [phi_flip _ _ _ _ _ a b]
      linarith
  simpa only [pinch_all] using aux Finset.univ

/-- Scalar triangle in the three mass variables. -/
def scalar (p x y z : ℝ) : ℝ :=
  let e := (2*p)⁻¹
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![↑(x ^ e), 0; ↑(y ^ e), ↑(z ^ e)]
  ((Z * Zᴴ) ^ p).trace.re

def JointConvexity (p : ℝ) (s : ι → ℝ) : Prop :=
  ConvexOn ℝ {a : Mat × Mat | a.1.PosSemidef ∧ a.2.PosSemidef} (fun a => phi p s a.1 a.2)

theorem midpoint_of_joint {p : ℝ} {s : ι → ℝ} (h : JointConvexity p s) :
    JointMidpoint p s := by
  intro A B C D ha hb hc hd
  unfold JointConvexity at h
  have hm := h.2 (show (A,C) ∈ {a : Mat × Mat | a.1.PosSemidef ∧ a.2.PosSemidef} from ⟨ha,hc⟩)
    (show (B,D) ∈ {a : Mat × Mat | a.1.PosSemidef ∧ a.2.PosSemidef} from ⟨hb,hd⟩)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  change phi p s (mid A B) (mid C D) ≤ 1/2 * phi p s A C + 1/2 * phi p s B D at hm
  linarith

/-- The scalar sum inequality is isolated so it can also be obtained by perspective. -/
def ScalarSum (p : ℝ) (κ : Type*) [Fintype κ] : Prop :=
  ∀ x y z : κ → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) →
     scalar p (∑ i, x i) (∑ i, y i) (∑ i, z i) ≤ ∑ i, scalar p (x i) (y i) (z i)

theorem trace_bound {p : ℝ} (hp : 0 < p) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : JointConvexity p s) (hsum : ScalarSum p ι)
    {R T : Mat} (hr : R.PosSemidef) (ht : T.PosSemidef) :
    scalar p R.trace.re (∑ i, s i ^ (2*p)) T.trace.re ≤ phi p s R T := by
  apply le_trans _ (simultaneous_pinching (midpoint_of_joint h) hr ht)
  let x : ι → ℝ := fun i => (R i i).re
  let z : ι → ℝ := fun i => (T i i).re
  have hx (i : ι) : 0 ≤ x i := (Complex.nonneg_iff.mp (hr.diag_nonneg (i := i))).1
  have hz (i : ι) : 0 ≤ z i := (Complex.nonneg_iff.mp (ht.diag_nonneg (i := i))).1
  have rx : (fun i => R i i) = fun i => (x i : ℂ) := by
    funext i
    exact Complex.ext rfl (Complex.nonneg_iff.mp hr.diag_nonneg).2.symm
  have tz : (fun i => T i i) = fun i => (z i : ℂ) := by
    funext i
    exact Complex.ext rfl (Complex.nonneg_iff.mp ht.diag_nonneg).2.symm
  have hrx : R.trace.re = ∑ i, x i := by simp [Matrix.trace, Complex.re_sum, x]
  have htz : T.trace.re = ∑ i, z i := by simp [Matrix.trace, Complex.re_sum, z]
  rw [rx, tz, hrx, htz]
  refine le_trans (hsum x (fun i => s i ^ (2*p)) z hx
    (fun i => Real.rpow_nonneg (hs i) _) hz) (le_of_eq ?_)
  unfold phi
  rw [rpow_diagonal x hx, rpow_diagonal z hz]
  dsimp only
  rw [gram_triangle]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [scalar]
  rw [← Real.rpow_mul (hs i), mul_inv_cancel₀ (show 2*p ≠ 0 by positivity), Real.rpow_one]

end Renyi.OuterPinching
