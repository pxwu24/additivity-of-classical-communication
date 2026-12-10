import Renyi.BranchDeterminant
import Renyi.BranchMoments
import Renyi.GeneralQubit

/-! # Forward moment bound for one square qubit branch

The compression premise is restricted to partner coefficients coming from
the common pencil of the two Schmidt rows. The multiplicative factor may
depend on the dimensions and is carried through the bound unchanged.
-/

noncomputable section
namespace Renyi.CompressionBranchUpper

open Matrix RenyiChannels RenyiAntinorm Renyi.PureOutput Renyi.HalfOrder
open Renyi.GeneralCompression Renyi.HalfBranchBound Renyi.CoefficientFrames
open scoped Matrix ComplexOrder MatrixOrder

/-- An untriangularized coefficient pair with Grams realized by the qubit
channel satisfies the uniform branch bound whenever the partner coefficient
triangles from these two Schmidt rows satisfy the stated forward inequality. -/
theorem branch_upper {I J P : Basis} {p : ℝ} (hp : 1 < p)
    (C : Channel I GeneralQubit.Qubit) (D : Channel J P) (ρ₀ ρ₁ : SpectralState I)
    (T S : GeneralQubit.Mat) (h₀ : C.apply ρ₀.matrix = T*Tᴴ) (h₁ : C.apply ρ₁.matrix = S*Sᴴ)
    (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ)
    (hY : Y*Yᴴ = diagonal (fun i => (w i : ℂ))) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (k : ℝ) (hk : 0 ≤ k) (hcompress : ∀ a b c d e f : ℂ,
      let u := combine Y a b
      let v := combine Y c d
      let z := combine Y e f
      gramMass p (coefficientTriangle D u v z) ≤
        k * gramMass p (normTriangle p (coefficient D u) (coefficient D v) (coefficient D z))) :
    trPower p (jointOutput T S (coefficient D (Y.row 0)) (coefficient D (Y.row 1))) ≤
      k * (maxMoment p C * maxMoment p D) := by
  obtain ⟨R⟩ := TriangularBranches.exists_rotations T S
  let x (i j : Fin 2) := combine Y (R.rotate T i j) (R.rotate S i j)
  let L := coefficient D (Y.row 0)
  let N := coefficient D (Y.row 1)
  let H := sizeTriangle D (x 0 0) (x 1 0) (x 1 1)
  have hblock (i j : Fin 2) : coefficient D (x i j) = R.block i j L N :=
    coefficient_combine D Y _ _
  have hZ : R.triangle L N = coefficientTriangle D (x 0 0) (x 1 0) (x 1 1) := by
    simp only [TriangularBranches.Rotations.triangle, coefficientTriangle, hblock]
  have hH : H = BranchDeterminant.hsCompression (R.block 0 0 L N)
      (R.block 1 0 L N) (R.block 1 1 L N) := by
    simp only [H, sizeTriangle, BranchDeterminant.hsCompression, hblock]
  have ht : (T*Tᴴ).trace = 1 := by rw [← h₀, C.preserves_trace, ρ₀.matrix_trace]
  have hs : (S*Sᴴ).trace = 1 := by rw [← h₁, C.preserves_trace, ρ₁.matrix_trace]
  have hdet := BranchDeterminant.rotated_hsCompression_trace_det D R Y w hY hw hsum ht hs
  have hdet' : (H*Hᴴ).trace = 1 ∧ min (‖T.det‖^2) (‖S.det‖^2) ≤ (H*Hᴴ).det.re := by
    rw [hH]
    exact hdet
  have hC : gramMass p H ≤ maxMoment p C :=
    GeneralQubit.coefficientPair_trPower_upper C ρ₀ ρ₁ T S h₀ h₁ H hdet'.1 hdet'.2 hp
  have hcmp := hcompress (R.rotate T 0 0) (R.rotate S 0 0) (R.rotate T 1 0)
    (R.rotate S 1 0) (R.rotate T 1 1) (R.rotate S 1 1)
  have hb := coefficient_branch_upper_defect hp D (x 0 0) (x 1 0) (x 1 1) k hk hcmp
  rw [BranchMoments.trPower_jointOutput_eq_gramMass_triangle R L N (zero_lt_one.trans hp).ne', hZ]
  exact hb.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hC (maxMoment_pos hp D).le).trans_eq (mul_comm _ _)) hk)

end Renyi.CompressionBranchUpper
