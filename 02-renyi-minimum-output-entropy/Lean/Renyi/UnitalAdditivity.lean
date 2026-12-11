import Renyi.UnitalFinish
import Renyi.UnitalGeometry
import Renyi.UnitalCanonical

/-! Strong additivity below order one for every unital qubit channel,
with an arbitrary finite-dimensional quantum channel on the other factor. -/
noncomputable section
namespace Renyi.UnitalAdditivity
open Matrix RenyiChannels Renyi.HalfOrder UnitalForm UnitalGeometry
open scoped Matrix MatrixOrder ComplexOrder

theorem strong_additivity {J P : Basis} {p : ℝ} (hp : 0<p) (hp' : p<1)
    (C : Channel Qubit Qubit) (hC : C.apply 1=1) (D : Channel J P) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  obtain ⟨l,u,v,U,V,had,hform⟩ := UnitalForm.canonical C hC
  exact of_normal hp hp' C D U V had hform (UnitalGeometry.normal_balanced had)

end Renyi.UnitalAdditivity
