import Renyi.UnitalAction
noncomputable section
namespace Renyi.UnitalLower
open Matrix RenyiAntinorm RenyiChannels Renyi.HalfOrder Renyi.PureOutput
open UnitalBranch UnitalAction UnitalForm UnitalGeometry
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem balanced_lower {J P : Basis} {p l : ℝ} (hp : 0<p) (hp' : p<1) (hl : 0≤l) (hl' : l≤1)
    (D : Channel J P) (x : Fin 2 × J.ι → ℂ) {f : QMat→QMat} (hf : Balanced l (marginal x) f) :
    let F := fun i => coefficient D (fun j => x (i,j))
    (action f F).PosSemidef ∧ DepolarizingChannel.value l p * minMoment p D ≤ trPower p (action f F) := by
  let F i := coefficient D (fun j => x (i,j))
  change (action f F).PosSemidef ∧ _ ≤ trPower p (action f F)
  induction hf with
  | phase U V hb =>
    rw [action_phase]
    have hre : rotatedF U F = fun i => coefficient D (rotate U x i) := funext fun i => (rotate_coeff D U x i).symm
    rw [hre]
    constructor
    · unfold branch
      apply Matrix.PosSemidef.mul_mul_conjTranspose_same
      apply Matrix.PosSemidef.mul_mul_conjTranspose_same
      exact Matrix.PosSemidef.one.kronecker (H_pos hl hl')
    · exact branch_lower hp hp' hl hl' D V (rotate U x) (fun i => (rotate_balance U x i).trans (hb i))
  | mix t ht ht' hF hG ihF ihG =>
    rw [action_mix]
    have h1 : 0≤1-t := sub_nonneg.mpr ht'
    constructor
    · exact (ihF.1.smul ht).add (ihG.1.smul h1)
    · have hconc := trPower_concave hp.le hp'.le ihF.1 ihG.1 ht h1 (by ring)
      have a := mul_le_mul_of_nonneg_left ihF.2 ht
      have b := mul_le_mul_of_nonneg_left ihG.2 h1
      linarith only [a,b,hconc]

theorem additivity_of_balanced {J P : Basis} {p l : ℝ} (hp : 0<p) (hp' : p<1) (hl : 0≤l) (hl' : l≤1)
    (C : Channel Qubit Qubit) (D : Channel J P) (hvalue : minMoment p C ≤ DepolarizingChannel.value l p)
    (hphases : ∀ r : QMat, r.IsHermitian → r.trace=1 → Balanced l r C.apply) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  apply (tensor_additive_iff_moment_multiplicative hp' C D).mpr
  apply le_antisymm (GeneralInput.minMoment_tensor_le_product hp' C D)
  apply DepolarizingChannel.minMoment_ge_of_vectors (C.tensor D) hp hp'
  intro x hx
  let X : Matrix (Fin 2) J.ι ℂ := fun i j => x (i,j)
  have hm : (marginal x).IsHermitian := (posSemidef_self_mul_conjTranspose X).isHermitian
  have ht : (marginal x).trace=1 := by
    change (X*Xᴴ).trace=1
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply]
    simpa only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,vecMulVec_apply,Pi.star_apply] using hx
  rw [channel_action]
  exact (mul_le_mul_of_nonneg_right hvalue (zero_le_one.trans (minMoment_ge_one hp' D))).trans
    (balanced_lower hp hp' hl hl' D x (hphases _ hm ht)).2

end Renyi.UnitalLower
