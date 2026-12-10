import Renyi.BranchMoments
import Renyi.BranchDeterminant
import Renyi.GeneralQubit

/-! Local reverse Schatten compression of one Schmidt branch implies its
product lower bound at every real order strictly between zero and one. -/

noncomputable section
namespace Renyi.CompressionBranchLower

open Matrix RenyiChannels RenyiAntinorm Renyi.PureOutput Renyi.HalfOrder
open Renyi.GeneralCompression Renyi.BranchDeterminant Renyi.HalfBranchBound
open scoped Matrix Kronecker ComplexOrder BigOperators

/-- Only the three occupied Kraus blocks in this particular rotated branch
need to satisfy reverse compression. The two first-channel Gram matrices
are realized outputs, and the partner rows may have zero Schmidt weights. -/
theorem branch_lower {I J P : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel I Qubit) (D : Channel J P) (ρ₀ ρ₁ : SpectralState I)
    (T S : ScalarTriangle.Mat) (h₀ : C.apply ρ₀.matrix = T*Tᴴ)
    (h₁ : C.apply ρ₁.matrix = S*Sᴴ) (R : TriangularBranches.Rotations T S)
    (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ)
    (hY : Y*Yᴴ = diagonal (fun i => (w i : ℂ))) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1)
    (hcomp : let K := fun i j => R.block i j (coefficient D (Y.row 0)) (coefficient D (Y.row 1))
      LowerCompressionAt p (K 0 0) (K 1 0) (K 1 1)) :
    minMoment p C * minMoment p D ≤
      gramMass p (T ⊗ₖ coefficient D (Y.row 0) + S ⊗ₖ coefficient D (Y.row 1)) := by
  let L := coefficient D (Y.row 0)
  let N := coefficient D (Y.row 1)
  let u := fun i j => combine Y (R.rotate T i j) (R.rotate S i j)
  have hblock (i j : Fin 2) : coefficient D (u i j) = R.block i j L N :=
    coefficient_combine D Y _ _
  let H := hsCompression (R.block 0 0 L N) (R.block 1 0 L N) (R.block 1 1 L N)
  obtain ⟨ht, hd⟩ := rotated_hsCompression_trace_det D R Y w hY hw hsum
    (by rw [← h₀, C.preserves_trace, ρ₀.matrix_trace])
    (by rw [← h₁, C.preserves_trace, ρ₁.matrix_trace])
  have hone : minMoment p C ≤ gramMass p H :=
    GeneralQubit.coefficientPair_trPower_lower C ρ₀ ρ₁ T S h₀ h₁ H ht hd hp hp'
  have hc : LowerCompressionAt p (coefficient D (u 0 0)) (coefficient D (u 1 0))
      (coefficient D (u 1 1)) := by simpa only [hblock] using hcomp
  have htens := coefficient_branch_lower hp hp' D (u 0 0) (u 1 0) (u 1 1) hc
  simp only [coefficientTriangle, sizeTriangle, hblock] at htens
  change minMoment p D * gramMass p H ≤ gramMass p (R.triangle L N) at htens
  change minMoment p C * minMoment p D ≤ trPower p (CoefficientFrames.jointOutput T S L N)
  rw [BranchMoments.trPower_jointOutput_eq_gramMass_triangle R L N hp.ne']
  calc
    _ ≤ gramMass p H * minMoment p D :=
      mul_le_mul_of_nonneg_right hone (zero_le_one.trans (minMoment_ge_one hp' D))
    _ = minMoment p D * gramMass p H := mul_comm _ _
    _ ≤ _ := htens

end Renyi.CompressionBranchLower
