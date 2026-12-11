import Renyi.UnitalForm
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! A maximizing product of an input ray and an output measurement ray. -/
noncomputable section
namespace Renyi.UnitalForm
open Matrix RenyiChannels Renyi.HalfOrder Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
abbrev QUnit := Matrix.unitaryGroup (Fin 2) ℂ

def score (C : Channel Qubit Qubit) (U V : QMat) : ℝ := ∑ k, ‖(Vᴴ * C.K k * U) 0 0‖^2

private theorem compact_units : IsCompact {U : QMat | Uᴴ*U=1} := by
  have hclosed : IsClosed {U : QMat | Uᴴ*U=1} := isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : QMat) 1).of_isClosed_subset hclosed
  intro U hU
  have h : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hU
  simpa only [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary h] using (le_refl (1 : ℝ))

theorem exists_max_score (C : Channel Qubit Qubit) : ∃ U V : QUnit,
    ∀ U' V' : QUnit, score C U'.val V'.val ≤ score C U.val V.val := by
  let K := {U : QMat | Uᴴ * U = 1}
  have oneK : (1 : QMat) ∈ K := by simp [K]
  have hcont : Continuous (fun W : QMat × QMat => score C W.1 W.2) := by
    unfold score
    fun_prop
  obtain ⟨⟨U,V⟩,hh,hm⟩ := (compact_units.prod compact_units).exists_isMaxOn
    (show (K ×ˢ K).Nonempty from ⟨(1,1),oneK,oneK⟩) hcont.continuousOn
  refine ⟨⟨U,Matrix.mem_unitaryGroup_iff'.mpr hh.1⟩,⟨V,Matrix.mem_unitaryGroup_iff'.mpr hh.2⟩,?_⟩
  intro R S
  exact isMaxOn_iff.mp hm (R.val,S.val) ⟨Matrix.mem_unitaryGroup_iff'.mp R.prop,Matrix.mem_unitaryGroup_iff'.mp S.prop⟩

def rebase (C : Channel Qubit Qubit) (U V : QUnit) : Channel Qubit Qubit where
  env := C.env
  K k := V.valᴴ * C.K k * U.val
  complete := by
    have hV : V.val * V.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp V.prop
    have hU : U.valᴴ * U.val=1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
    calc _ = U.valᴴ * (∑ k, (C.K k)ᴴ * C.K k) * U.val := by
           simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_sum,Matrix.sum_mul]
           apply Finset.sum_congr rfl
           intro k _
           simp only [Matrix.mul_assoc,← Matrix.mul_assoc V.val V.valᴴ,hV,Matrix.one_mul]
         _ = _ := by rw [C.complete,Matrix.mul_one,hU]

theorem rebase_apply (C : Channel Qubit Qubit) (U V : QUnit) (X : QMat) :
    (rebase C U V).apply X = V.valᴴ * C.apply (U.val*X*U.valᴴ) * V.val := by
  simp only [Channel.apply,rebase,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rfl

theorem rebase_unital (C : Channel Qubit Qubit) (hC : C.apply 1=1) (U V : QUnit) :
    (rebase C U V).apply 1=1 := by
  rw [rebase_apply,Matrix.mul_one,show U.val*U.valᴴ=1 from Matrix.mem_unitaryGroup_iff.mp U.prop,
    hC,Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff'.mp V.prop

theorem rebase_score (C : Channel Qubit Qubit) (U V R S : QUnit) :
    score (rebase C U V) R.val S.val = score C (U*R).val (V*S).val := by
  simp [score,rebase,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rfl

theorem rebase_max (C : Channel Qubit Qubit) (U V : QUnit)
    (h : ∀ R S : QUnit,score C R.val S.val ≤ score C U.val V.val) :
    ∀ R S : QUnit,score (rebase C U V) R.val S.val ≤ score (rebase C U V) 1 1 := by
  intro R S
  rw [rebase_score]
  simpa only [show (1:QMat)=(1:QUnit).val from rfl,rebase_score,mul_one] using h (U*R) (V*S)

end Renyi.UnitalForm
