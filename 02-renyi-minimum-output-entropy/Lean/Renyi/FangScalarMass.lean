import Renyi.FangScalarCore
import OAI.InformationTheory.AmplitudeDamping.ScalarDeficit

noncomputable section
namespace Renyi.FangScalarMass
open Renyi.GeneralCompression

theorem scalar_mass_eigen {p : ℝ} (_hp : 1 < p) (a b c : ℝ)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) :
    gramMass p (Renyi.ScalarTriangle.triangle a b c) =
      (OAI.GAD.blockLambdaPlus (b^2) (c^2) (a^2))^p +
      (OAI.GAD.blockLambdaMinus (b^2) (c^2) (a^2))^p := by
  rw [scalar_mass_roots]
  simp only [ScalarWeights.gramPower, ScalarWeights.high, ScalarWeights.low,
    OAI.GAD.blockLambdaPlus, OAI.GAD.blockLambdaMinus, mul_assoc]

end Renyi.FangScalarMass
