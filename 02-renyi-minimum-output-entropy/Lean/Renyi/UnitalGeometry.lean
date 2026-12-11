import Renyi.UnitalPolygon
import Renyi.UnitalCorners
import Renyi.UnitalAxis
import Renyi.UnitalIsotropic

/-! King's balanced phase-damping decomposition for the whole standard-form
unital qubit polygon. The two rotations successively remove the imaginary
and real off-diagonal coordinates of the marginal. -/
noncomputable section
namespace Renyi.UnitalGeometry
open Matrix Renyi.UnitalForm
open scoped Matrix

private theorem edge_core {l : ℝ} (hl : 0≤l) (hl' : l≤1) (hb : (1-l)/2≤l)
    (r : QMat) (hr : r.IsHermitian) (ht : r.trace=1) (hIm : (r 0 1).im=0) :
    Balanced l r (normal l (l-(1-l)/2) ((1-l)/2)) := by
  let b := (1-l)/2
  obtain ⟨V,hV,hdiag⟩ := QubitRotations.diagonalizeY r hr hIm
  have h01 : conj V r 0 1 = 0 := by
    have hh := congrArg (fun A : QMat => A 0 1) hdiag
    simpa [Matrix.diagonal_apply,QubitRotations.act,conj] using hh
  have hd := UnitalCorners.diagonal l (l-b) b hl hl' (by rw [abs_of_nonneg (by dsimp [b]; linarith : 0≤l-b)]; dsimp [b]; linarith)
    (by rw [abs_of_nonneg (by dsimp [b]; linarith : 0≤b)]) (conj V r) (conj_herm V hr) ((conj_trace _ _).trans ht) h01
  have hh := twist V V⁻¹ hd
  simpa only [← UnitalAxis.axisY l V hV,conj_inv,b] using hh

private theorem edge {l : ℝ} (hl : 0≤l) (hl' : l≤1) (hb : (1-l)/2≤l) :
    AllBalanced l (normal l (l-(1-l)/2) (-((1-l)/2))) := by
  intro r hr ht
  let b := (1-l)/2
  let a := (1+l)/2
  let k := l-b
  have hk : 0≤k := sub_nonneg.mpr hb
  have hka : k≤a := by dsimp [k,b,a]; linarith
  obtain ⟨U,hU,hIm,_⟩ := QubitRotations.balanceX r hr
  let r' := conj U r
  have hr' := conj_herm U hr
  have ht' := (conj_trace U r).trans ht
  have hy := UnitalCorners.cornerY l r' hr' ht' hIm
  have hn := negative (edge_core hl hl' hb r' hr' ht' hIm)
  obtain ⟨s,hs,hs',he⟩ := fraction (by linarith : 0≤2*k) (by linarith : 2*k≤a+k)
  have hh := normal_mix s hs hs' hy hn
  change Balanced l r' (normal l (s*a+(1-s)*(-k)) (s*(-b)+(1-s)*(-b))) at hh
  have hu : s*a+(1-s)*(-k)=k := by nlinarith
  have hv : s*(-b)+(1-s)*(-b) = -b := by ring
  rw [hu,hv] at hh
  have hh' := twist U U⁻¹ hh
  simpa only [k,b,← UnitalAxis.axisX l U hU,conj_inv] using hh'

/-- Every canonical unital map admits a balanced decomposition for each marginal. -/
theorem normal_balanced {l u v : ℝ} (h : Admissible l u v) : AllBalanced l (normal l u v) := by
  have hl := h.1
  have hl' := h.2.1
  apply polygon h (UnitalIsotropic.isotropic l hl hl')
  rcases le_total l ((1-l)/2) with hb | hb
  · rw [min_eq_left hb,sub_self]
    exact UnitalIsotropic.transposeIsotropic l hl hl' hb
  · rw [min_eq_right hb]
    simpa only [neg_neg] using negate_v (edge hl hl' hb)

end Renyi.UnitalGeometry
