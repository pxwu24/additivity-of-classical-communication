import Renyi.UnitalSigns

/-! The scalar feasible polygon for the two equatorial coordinates. -/
noncomputable section
namespace Renyi.UnitalGeometry
open Matrix Renyi.UnitalForm
open scoped Matrix

/-- Horizontal segments follow from the sign symmetry of the first coordinate. -/
theorem horizontal {l U u v : ℝ} (hu : 0≤u) (hu' : u≤U)
    (h : AllBalanced l (normal l U v)) : AllBalanced l (normal l u v) := by
  obtain ⟨s,hs,hs',he⟩ := fraction hu hu'
  intro r hr ht
  have hh := normal_mix ((1+s)/2) (by linarith) (by linarith) (h r hr ht) (negate_u h r hr ht)
  convert hh using 2 <;> nlinarith

theorem polygon {l u v : ℝ} (h : Admissible l u v)
    (hleft : AllBalanced l (normal l l 0))
    (hright : AllBalanced l (normal l (l-min l ((1-l)/2)) (min l ((1-l)/2)))) :
    AllBalanced l (normal l u v) := by
  obtain ⟨hl,hl',hu,hv,huv,_,hvb⟩ := h
  let b := min l ((1-l)/2)
  have hvb' : v ≤ b := le_min (by linarith) hvb
  obtain ⟨t,ht,ht',he⟩ := fraction hv hvb'
  apply horizontal hu (by linarith : u≤l-v)
  intro r hr htR
  have hh := normal_mix t ht ht' (hright r hr htR) (hleft r hr htR)
  change Balanced l r (normal l (t*(l-b)+(1-t)*l) (t*b+(1-t)*0)) at hh
  convert hh using 2 <;> nlinarith

end Renyi.UnitalGeometry
