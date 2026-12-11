import Renyi.UnitalIsotropicCore
import Renyi.UnitalCorners
import Renyi.QubitRotations

/-! Balanced decompositions for the two isotropic vertices in King's
canonical polygon, obtained by diagonalizing the actual input marginal. -/
noncomputable section
namespace Renyi.UnitalIsotropic
open Matrix Renyi.UnitalForm Renyi.UnitalGeometry
open scoped Matrix ComplexOrder

private theorem diagonalize {r : QMat} (hr : r.IsHermitian) :
    ∃ U : U2, conj U r 0 1 = 0 := by
  obtain ⟨U,he⟩ := QubitRotations.diagonalize r hr
  change conj U r = _ at he
  exact ⟨U,by rw [he]; simp⟩

theorem isotropic (l : ℝ) (hl : 0≤l) (hl' : l≤1) (r : QMat)
    (hr : r.IsHermitian) (ht : r.trace=1) : Balanced l r (normal l l 0) := by
  obtain ⟨U,hU⟩ := diagonalize hr
  have h := UnitalCorners.diagonal l l 0 hl hl' (by rw [abs_of_nonneg hl]; linarith)
    (by rw [abs_zero]; linarith) (conj U r) (conj_herm U hr) ((conj_trace U r).trans ht) hU
  have eq : (fun X => conj U⁻¹ (normal l l 0 (conj U X))) = normal l l 0 := by
    funext X
    rw [covariance,conj_inv]
  exact eq ▸ twist U U⁻¹ h

theorem transposeIsotropic (l : ℝ) (hl : 0≤l) (hl' : l≤1) (hlb : l≤(1-l)/2) (r : QMat)
    (hr : r.IsHermitian) (ht : r.trace=1) : Balanced l r (normal l 0 l) := by
  obtain ⟨U,hU⟩ := diagonalize hr
  have h := UnitalCorners.diagonal l 0 l hl hl' (by rw [abs_zero]; linarith)
    (by rwa [abs_of_nonneg hl]) (conj U r) (conj_herm U hr) ((conj_trace U r).trans ht) hU
  let V := Matrix.UnitaryGroup.map_star U
  have eq : (fun X => conj V⁻¹ (normal l 0 l (conj U X))) = normal l 0 l := by
    funext X
    rw [transposed_covariance,conj_inv]
  exact eq ▸ twist U V⁻¹ h

end Renyi.UnitalIsotropic
