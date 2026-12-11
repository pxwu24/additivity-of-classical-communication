import Renyi.UnitalLower
import Renyi.UnitalWitness

noncomputable section
namespace Renyi.UnitalAdditivity
open Matrix RenyiChannels Renyi.HalfOrder UnitalForm UnitalGeometry UnitalLower
open scoped Matrix MatrixOrder ComplexOrder

theorem of_normal {J P : Basis} {p l u v : ℝ} (hp : 0<p) (hp' : p<1)
    (C : Channel Qubit Qubit) (D : Channel J P) (U V : U2)
    (had : Admissible l u v) (hc : ∀ X : QMat, V.valᴴ*C.apply (U.val*X*U.valᴴ)*V.val = normal l u v X)
    (hph : ∀ r : QMat, r.IsHermitian → r.trace=1 → Balanced l r (normal l u v)) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  apply additivity_of_balanced hp hp' had.1 had.2.1 C D (witness_upper hp' had.1 had.2.1 C U V hc)
  intro r hr ht
  have hbal := hph (conj U⁻¹ r) (conj_herm _ hr) ((conj_trace _ _).trans ht)
  have h := twist U⁻¹ V hbal
  have eq : C.apply = fun X => conj V (normal l u v (conj U⁻¹ X)) :=
    funext (restore C U V l u v hc)
  rw [eq]
  exact h

end Renyi.UnitalAdditivity
