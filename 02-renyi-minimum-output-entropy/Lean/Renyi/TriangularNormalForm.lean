import Renyi.DiagonalMoments

/-! # Unitary normal form for a block triangle

Using singular value decompositions, put the middle block into diagonal form
and the two outer blocks into positive polar form. The unitary changes of basis
preserve all four Gram moments. Taking powers of the outer blocks then makes
their moments ordinary traces, including for singular blocks.
-/
noncomputable section
namespace Renyi.TriangularNormalForm
open Matrix Renyi.DiagonalMoments
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left Gram moment, with the same convention as `GeneralCompression.gramMass`. -/
abbrev mass (p : ℝ) (A : Matrix ι ι ℂ) : ℝ := ((A * Aᴴ) ^ p).trace.re

/-- The finite-dimensional SVD statement used in the reduction. -/
def HasSVD (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ A : Matrix ι ι ℂ, ∃ (U V : Matrix.unitaryGroup ι ℂ) (s : ι → ℝ),
    (∀ i, 0 ≤ s i) ∧ A = (U : Matrix ι ι ℂ) * diagonal (fun i => (s i : ℂ)) * star V

/-- One unitary realizes both positive polar factors. -/
private theorem polar (svd : HasSVD ι) (A : Matrix ι ι ℂ) :
    ∃ W : Matrix ι ι ℂ, Wᴴ * W = 1 ∧ (W * A).PosSemidef ∧ (A * W).PosSemidef := by
  obtain ⟨U,V,s,hs,hA⟩ := svd A
  let W := V.val * U.valᴴ
  let D := diagonal (fun i => (s i : ℂ))
  have hd : D.PosSemidef := PosSemidef.diagonal (fun i => by simpa using hs i)
  have hu : U.valᴴ * U.val = 1 := by simp [← Matrix.star_eq_conjTranspose]
  have hv : V.valᴴ * V.val = 1 := by simp [← Matrix.star_eq_conjTranspose]
  have hu' : U.val * U.valᴴ = 1 := mul_eq_one_comm.mp hu
  change A = U.val * D * V.valᴴ at hA
  refine ⟨W, ?_, ?_, ?_⟩
  · simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.valᴴ, hv, Matrix.one_mul, hu']
  · have e : W * A = V.val * D * V.valᴴ := by
      simp only [W, hA, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.valᴴ, hu, Matrix.one_mul]
    exact e.symm ▸ hd.mul_mul_conjTranspose_same _
  · have e : A * W = U.val * D * U.valᴴ := by
      simp only [W, hA, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.valᴴ, hv, Matrix.one_mul]
    exact e.symm ▸ hd.mul_mul_conjTranspose_same _

/-- Convert the Gram moment of a positive block into a linear trace. -/
theorem positive_parameter {p : ℝ} (hp : 0 < p) {X : Matrix ι ι ℂ} (hx : X.PosSemidef) :
    ∃ R : Matrix ι ι ℂ, R.PosSemidef ∧ R ^ ((2 * p)⁻¹) = X ∧ R.trace.re = mass p X := by
  have hp' : 0 < 2 * p := mul_pos two_pos hp
  refine ⟨X ^ (2 * p), Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg, ?_, ?_⟩
  · rw [CFC.rpow_rpow_of_exponent_nonneg _ _ _ hp'.le (inv_nonneg.mpr hp'.le) hx.nonneg,
      mul_inv_cancel₀ hp'.ne', CFC.rpow_one _ hx.nonneg]
  · have sq : X ^ (2 : ℝ) = X * X := by
      simpa only [Nat.cast_ofNat, pow_two] using CFC.rpow_natCast X 2 hx.nonneg
    rw [← CFC.rpow_rpow_of_exponent_nonneg _ _ _ (le_of_lt two_pos) hp.le hx.nonneg, sq,
      mass, hx.isHermitian.eq]

/-- Normalize an arbitrary square triangle while preserving the four moments
and replacing the two outside moment constraints by ordinary traces. -/
theorem normal_form (svd : HasSVD ι) {p : ℝ} (hp : 0 < p) (L M N : Matrix ι ι ℂ) :
    ∃ (X Y R T : Matrix ι ι ℂ) (s : ι → ℝ),
      let D := diagonal (fun i => (s i : ℂ))
      X.PosSemidef ∧ Y.PosSemidef ∧ R.PosSemidef ∧ T.PosSemidef ∧
      (∀ i, 0 ≤ s i) ∧ R ^ ((2 * p)⁻¹) = X ∧ T ^ ((2 * p)⁻¹) = Y ∧
      R.trace.re = mass p L ∧ T.trace.re = mass p N ∧
      mass p X = mass p L ∧ mass p D = mass p M ∧ mass p Y = mass p N ∧
      mass p (fromBlocks X 0 D Y) = mass p (fromBlocks L 0 M N) := by
  obtain ⟨U,V,s,hs,hM⟩ := svd M
  let A := U.valᴴ
  let B := V.val
  let D := diagonal (fun i => (s i : ℂ))
  have ha : Aᴴ * A = 1 := by simp [A, ← Matrix.star_eq_conjTranspose]
  have hb : B * Bᴴ = 1 := by simp [B, ← Matrix.star_eq_conjTranspose]
  have ha' : A * Aᴴ = 1 := mul_eq_one_comm.mp ha
  have hb' : Bᴴ * B = 1 := mul_eq_one_comm.mp hb
  have hd : A * M * B = D := by
    have hm : M = Aᴴ * D * Bᴴ := by simpa [A, B, D, Matrix.star_eq_conjTranspose] using hM
    rw [hm, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, ha', Matrix.one_mul,
      Matrix.mul_assoc, hb', Matrix.mul_one]
  obtain ⟨P,hpU,hX,_⟩ := polar svd (L * B)
  obtain ⟨Q,hqU,_,hY⟩ := polar svd (A * N)
  have hqU' : Q * Qᴴ = 1 := mul_eq_one_comm.mp hqU
  let X := P * (L * B)
  let Y := A * N * Q
  have mx : mass p X = mass p L := by
    simpa only [Matrix.mul_assoc P L B] using mass_bi p P L B hpU hb
  have my : mass p Y = mass p N := mass_bi p A N Q ha hqU'
  have md : mass p D = mass p M := by
    rw [← hd]
    exact mass_bi p A M B ha hb
  obtain ⟨R,hR,hRX,hRL⟩ := positive_parameter hp hX
  obtain ⟨T,hT,hTY,hTN⟩ := positive_parameter hp hY
  refine ⟨X, Y, R, T, s, hX, hY, hR, hT, hs, hRX, hTY, hRL.trans mx, hTN.trans my,
    mx, md, my, ?_⟩
  let I := fromBlocks P 0 0 A
  let J := fromBlocks B 0 0 Q
  have hi : Iᴴ * I = 1 := by
    simp [I, fromBlocks_conjTranspose, fromBlocks_multiply, hpU, ha, fromBlocks_one]
  have hj : J * Jᴴ = 1 := by
    simp [J, fromBlocks_conjTranspose, fromBlocks_multiply, hb, hqU', fromBlocks_one]
  have hz : I * fromBlocks L 0 M N * J = fromBlocks X 0 D Y := by
    simp [I, J, fromBlocks_multiply, hd, X, Y, ← Matrix.mul_assoc]
  simpa only [hz] using mass_bi p I (fromBlocks L 0 M N) J hi hj

end Renyi.TriangularNormalForm
