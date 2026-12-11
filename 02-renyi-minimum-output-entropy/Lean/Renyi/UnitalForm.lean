import Renyi.GeneralInput

/-! The standard Pauli-coordinate map for a unital qubit channel. The
maximal Bloch singular value is `l`, and the two equatorial multipliers
are `u+v` and `u-v`. -/
noncomputable section
namespace Renyi.UnitalForm
open Matrix RenyiChannels Renyi.HalfOrder
open scoped Matrix ComplexOrder
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ

def normal (l u v : ℝ) (X : QMat) : QMat :=
  !![((1+l)/2 : ℂ)*X 0 0 + ((1-l)/2 : ℂ)*X 1 1, (u:ℂ)*X 0 1 + (v:ℂ)*X 1 0;
     (u:ℂ)*X 1 0 + (v:ℂ)*X 0 1, ((1-l)/2 : ℂ)*X 0 0 + ((1+l)/2 : ℂ)*X 1 1]

def Admissible (l u v : ℝ) : Prop :=
  0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ l ∧ u ≤ (1+l)/2 ∧ v ≤ (1-l)/2
end Renyi.UnitalForm
