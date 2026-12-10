import Renyi.PureOutput
import Renyi.InfinityEndpoint

/-! The two unrestricted conclusions of Proposition 2.3 at order infinity. -/
namespace Renyi.PureOutput
open RenyiChannels Renyi.InfinityEndpoint

theorem infinity_tensor_ge_partner {I O J P : Basis} (C : Channel I O) (D : Channel J P) :
    minimum D ≤ minimum (C.tensor D) :=
  le_of_tendsto_of_tendsto' (tendsto_minEntropy D) (tendsto_minEntropy (C.tensor D))
    (fun n : ℕ => minEntropy_tensor_ge_partner_above_one C D
      (p := (n : ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem pure_output_strong_additivity_infinity {I O J P : Basis}
    (C : Channel I O) (D : Channel J P)
    (pureOutput : ∃ (ρ : SpectralState I) (σ : SpectralState O),
      C.apply ρ.matrix = σ.matrix ∧ σ.IsPure) :
    minimum (C.tensor D) = minimum C + minimum D :=
  additive_at_infinity_of_integer_orders C D (fun n =>
    pure_output_strong_additivity_above_one C D pureOutput
      (p := (n : ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

end Renyi.PureOutput
