import Renyi.UnitalPhased
import Renyi.UnitalCorners

/-! Canonical form for every qubit-to-qubit unital Kraus channel, including
degenerate axes and singular Kraus operators. -/
noncomputable section
namespace Renyi.UnitalForm
open Matrix RenyiChannels Renyi.HalfOrder
open scoped Matrix ComplexOrder

theorem canonical (C : Channel Qubit Qubit) (hC : C.apply 1 = 1) :
    ∃ (l u v : ℝ) (U V : QUnit), Admissible l u v ∧
    ∀ X : QMat, V.valᴴ * C.apply (U.val*X*U.valᴴ) * V.val = normal l u v X := by
  obtain ⟨U,V,hmax⟩ := exists_max_score C
  let E := rebase C U V
  have hE : E.apply 1=1 := rebase_unital C hC U V
  have hm : ∀ R S : QUnit,score E R.val S.val ≤ score E 1 1 := rebase_max C U V hmax
  let a := axis E
  let c := cross01 E
  let d := cross10 E
  obtain ⟨R,S,hphase,_,_⟩ := phased_coordinates a c d
  let F := rebase E R S
  have hF (X : QMat) : F.apply X = normal (2*a-1) ‖c‖ ‖d‖ X := by
    rw [show F.apply X = _ from rebase_apply E R S X,axis_canonical E hE hm]
    exact hphase X
  have ha : score E 1 1=a := by
    dsimp only [a,axis]
    rw [cf_diag,Complex.ofReal_re]
    simp only [score,conjTranspose_one,Matrix.mul_one,Matrix.one_mul]
  obtain ⟨W,hW1,hW2⟩ := UnitalCorners.plus_ray
  have m : score F W.val W.val ≤ a := by
    rw [show score F W.val W.val = _ from rebase_score E R S W W]
    exact (hm _ _).trans_eq ha
  change W.val*ray*W.valᴴ = _ at hW1
  rw [score_eq,hW1,hF,hW2] at m
  have val : (normal (2*a-1) ‖c‖ ‖d‖ (!![1/2,1/2;1/2,1/2] : QMat) 0 0 +
    normal (2*a-1) ‖c‖ ‖d‖ (!![1/2,1/2;1/2,1/2] : QMat) 0 1 +
    normal (2*a-1) ‖c‖ ‖d‖ (!![1/2,1/2;1/2,1/2] : QMat) 1 0 +
    normal (2*a-1) ‖c‖ ‖d‖ (!![1/2,1/2;1/2,1/2] : QMat) 1 1)/2 =
    (((1+‖c‖+‖d‖)/2:ℝ):ℂ) := by push_cast; norm_num [normal]; ring
  rw [val,Complex.ofReal_re] at m
  obtain ⟨h1,h2⟩ := cross_bounds E hE
  change ‖c‖ ≤ a at h1
  change ‖d‖ ≤ 1-a at h2
  have sum : ‖c‖+‖d‖ ≤ 2*a-1 := by linarith
  refine ⟨2*a-1,‖c‖,‖d‖,U*R,V*S,⟨?_,?_,norm_nonneg _,norm_nonneg _,sum,?_,?_⟩,?_⟩
  · exact (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans sum
  · linarith [norm_nonneg d]
  · linarith
  · linarith
  · intro X
    have h := hF X
    dsimp only [F,E] at h
    rw [rebase_apply,rebase_apply] at h
    change (V.val*S.val)ᴴ * C.apply (U.val*R.val*X*(U.val*R.val)ᴴ) * (V.val*S.val) = _
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using h
end Renyi.UnitalForm
