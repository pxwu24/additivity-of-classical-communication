import Renyi.EntanglementBreaking
import Renyi.MeasurePrepareForm

/-! Minimum output Rényi entropy is strongly additive for finite-dimensional
channels admitting a rank-one Kraus representation at every positive order
below one. The conclusion refers only to the action of the channel. -/
noncomputable section
namespace Renyi.MeasurePrepare
open RenyiChannels
open scoped ComplexOrder

/-- Measure-and-prepare channels are strongly additive for arbitrary
finite-dimensional partners. -/
theorem strongly_additive {I O J B : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel I O) (hC : AdmitsRankOneKraus C) (D : Channel J B) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  obtain ⟨C',h,hC'⟩ := hC
  rw [minEntropy_congr p (tensor_apply_congr D hC'),minEntropy_congr p hC']
  apply strongly_additive_of_frame hp' C' h D
  intro V ω hk
  exact EntanglementBreaking.frame_lower hp hp'.le V (fun i => (ω i).matrix)
    (fun i => (ω i).matrix_positive) hk

/-- The same conclusion in the usual measurement-effect and prepared-state
notation, allowing mixed preparations and effects of arbitrary rank. -/
theorem strongly_additive_measure_prepare {I O J B : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel I O) (D : Channel J B) (outcomes : Basis)
    (E : outcomes.ι → Matrix I.ι I.ι ℂ) (R : outcomes.ι → Matrix O.ι O.ι ℂ)
    (hE : ∀ a, (E a).PosSemidef) (hR : ∀ a, (R a).PosSemidef)
    (h : ∀ X, C.apply X = ∑ a, (E a * X).trace • R a) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D :=
  strongly_additive hp hp' C (admitsRankOneKraus_of_measure_prepare C outcomes E R hE hR h) D

end Renyi.MeasurePrepare
