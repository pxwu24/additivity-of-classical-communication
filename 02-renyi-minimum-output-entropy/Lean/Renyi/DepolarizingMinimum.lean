import Renyi.DepolarizingChannel
import Renyi.DepolarizingSquare

/-! Minimum output fractional moments and Rényi entropy of two copies of the qubit depolarizing channel. -/
noncomputable section
namespace Renyi.DepolarizingChannel
open Matrix RenyiChannels Renyi.HalfOrder
open scoped Matrix

/-- On arbitrary joint inputs, the minimum is the square of the one-copy moment. -/
theorem minimum_moments (C : Channel Qubit Qubit) {l p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hl : -1 ≤ l) (hl' : l ≤ 1)
    (hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C.apply X =
      (l : ℂ) • X + ((((1-l)/2 : ℝ) : ℂ)*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    minMoment p C = value l p ∧ minMoment p (C.tensor C) = (value l p)^2 := by
  apply minima_of_square_lower C hp' hl hl' hc
  exact minMoment_ge_of_vectors (C.tensor C) hp hp' (fun ψ hψ =>
    DepolarizingSquare.pure_moment (C := C) hp hp' hl hl' hc ψ hψ)

/-- Two-copy additivity throughout the fractional-order interval. -/
theorem square_additivity (C : Channel Qubit Qubit) {l p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hl : -1 ≤ l) (hl' : l ≤ 1)
    (hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C.apply X =
      (l : ℂ) • X + ((((1-l)/2 : ℝ) : ℂ)*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    minEntropy p (C.tensor C) = minEntropy p C + minEntropy p C := by
  obtain ⟨h₁,h₂⟩ := minimum_moments C hp hp' hl hl' hc
  exact (tensor_additive_iff_moment_multiplicative hp' C C).mpr (by rw [h₁,h₂,pow_two])

/-- The explicit five-Kraus channel satisfies the optimized equality. -/
theorem channel_square_additivity {l p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    minEntropy p ((channel l hl hl').tensor (channel l hl hl')) =
      minEntropy p (channel l hl hl') + minEntropy p (channel l hl hl') :=
  square_additivity _ hp hp' (by linarith) hl' (channel_apply l hl hl')

end Renyi.DepolarizingChannel
