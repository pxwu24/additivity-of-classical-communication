import Renyi.TriangularCompression
import Renyi.RestrictedPartners
import OAI.InformationTheory.AmplitudeDamping.ZeroBlockEntropy

/-!
# Triangular compression and strong additivity at intermediate orders

For q = 2p, Theorem 5.1 gives the two convexity instances used by the
pinching and scalar perspective arguments. The square dimension can be
chosen to be the output dimension of the partner, with no bound on that
dimension. The results with suffix `of_inputs` display the analytic inputs
that still need formal proofs. They take no compression inequality as an argument.
-/

noncomputable section
namespace Renyi.JointAdditivity

open Matrix MeasureTheory RenyiChannels Renyi.HalfOrder
open Renyi.OuterPinching Renyi.BoundedCompression Renyi.GeneralCompression
open Renyi.TwoCompressions

/-- The square-block case of Theorem 1.2 from Theorem 5.1. The first
convexity statement is the scalar slice at middle mass one. -/
theorem square_of_joint {d : ℕ} {p : ℝ} (hp : 0 < p)
    (h₁ : JointConvexity p (fun _ : Fin 1 => 1))
    (h : ∀ s : Fin d → ℝ, (∀ i, 0 ≤ s i) → JointConvexity p s) :
    SquareLower p d := by
  intro L M N
  exact compression_of_joint (fun A => OAI.GAD.exists_unitary_singular_decomposition A)
    hp h₁ h L M N

/-- The channel step of Theorem 1.1 for arbitrary finite-dimensional
partners. No unitality, pure output or environment restriction is needed. -/
theorem strong_additivity_of_joint {J P : Basis} {p : ℝ} (hp : 1/2 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (D : Channel J P)
    (h₁ : JointConvexity p (fun _ : Fin 1 => 1))
    (h : ∀ s : Fin P.dim → ℝ, (∀ i, 0 ≤ s i) → JointConvexity p s) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D :=
  RestrictedPartners.additive_with_bounded_partner hp hp' C D
    (square_of_joint (by linarith) h₁ h) (Or.inl le_rfl)

variable {p : ℝ} {μ : Measure Renyi.StieltjesKernel.HalfLine} [SFinite μ]

/-- For a rectangular middle block of size m by n it suffices to use
spectral data in sizes one and m, even if the other spaces are larger. -/
theorem rectangular_of_inputs (hp : 1/2 < p) (hp' : p < 1)
    {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]
    (H : InterpolationInputs μ p⁻¹)
    (D₁ : SpectralInputs p (fun _ : Fin 1 => 1))
    (Ds : ∀ x : Fin (Fintype.card s) → ℝ, (∀ i, 0 ≤ x i) → SpectralInputs p x)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    LowerCompressionAt p L M N := by
  have hp₀ : 0 < p := by linarith
  exact RestrictedPartners.lower_compression_of_square hp hp'
    (square_of_joint hp₀ (jointConvexity_of_inputs hp₀ H D₁)
      (fun x hx => jointConvexity_of_inputs hp₀ H (Ds x hx)))
    (Or.inl le_rfl) L M N

/-- The scalar integral identities and the spectral second-derivative
construction imply the optimized entropy identity for an arbitrary partner. -/
theorem strong_additivity_of_inputs {J P : Basis} (hp : 1/2 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (D : Channel J P)
    (H : InterpolationInputs μ p⁻¹)
    (D₁ : SpectralInputs p (fun _ : Fin 1 => 1))
    (DP : ∀ x : Fin P.dim → ℝ, (∀ i, 0 ≤ x i) → SpectralInputs p x) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  have hp₀ : 0 < p := by linarith
  exact strong_additivity_of_joint hp hp' C D (jointConvexity_of_inputs hp₀ H D₁)
    (fun x hx => jointConvexity_of_inputs hp₀ H (DP x hx))

/-- Corollary 4.2 for intermediate orders. The library indexes a single
use by zero, so index k represents k + 1 tensor factors. -/
theorem tensor_powers_of_inputs (hp : 1/2 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (H : InterpolationInputs μ p⁻¹)
    (D : ∀ n : ℕ, ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → SpectralInputs p x)
    (k : ℕ) :
    minEntropy p (C.copies k) = ((k+1 : ℕ) : ℝ) * minEntropy p C := by
  refine minEntropy_tensor_powers p C (by decide) k ?_ k (Nat.le_succ k)
  intro J P B _
  exact strong_additivity_of_inputs hp hp' C B H
    (D 1 (fun _ => 1) (fun _ => zero_le_one)) (D P.dim)

end Renyi.JointAdditivity
