import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The scalar perspective in triangular norm compression

Convexity of the fixed-middle slice at one and degree-one homogeneity
give subadditivity on the full nonnegative cone. Only continuity in the
middle coordinate is needed to include zero middle entries.
-/

open Filter Set Topology
namespace Renyi.ScalarPerspective

private theorem positive_subadd {g : ℝ → ℝ → ℝ → ℝ}
    (hhom : ∀ t x y z, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      g (t*x) (t*y) (t*z) = t*g x y z)
    (hconv : ConvexOn ℝ {a : ℝ × ℝ | 0 ≤ a.1 ∧ 0 ≤ a.2} (fun a => g a.1 1 a.2))
    {x y z u v w : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 ≤ w) :
    g (x+u) (y+v) (z+w) ≤ g x y z + g u v w := by
  have hp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) :
      g a b c = b * g (a/b) 1 (c/b) := by
    rw [← hhom b (a/b) 1 (c/b) hb.le (div_nonneg ha hb.le) zero_le_one
      (div_nonneg hc hb.le), mul_div_cancel₀ _ hb.ne', mul_one, mul_div_cancel₀ _ hb.ne']
  have hsum := add_pos hy hv
  have h := hconv.2 (x := (x/y,z/y))
    ⟨div_nonneg hx hy.le, div_nonneg hz hy.le⟩ (y := (u/v,w/v))
    ⟨div_nonneg hu hv.le, div_nonneg hw hv.le⟩
    (div_nonneg hy.le hsum.le) (div_nonneg hv.le hsum.le)
    (by rw [← add_div, div_self hsum.ne'])
  have norm (s t : ℝ) :
      y / (y + v) * (s / y) + v / (y + v) * (t / v) = (s + t)/(y + v) := by
    field_simp
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm] at h
  rw [hp (add_nonneg hx hu) hsum (add_nonneg hz hw), hp hx hy hz, hp hu hv hw]
  refine le_trans (mul_le_mul_of_nonneg_left h hsum.le) ?_
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hsum.ne',
    ← mul_assoc (y+v), mul_div_cancel₀ _ hsum.ne']

theorem subadd {g : ℝ → ℝ → ℝ → ℝ}
    (hcont : ∀ x z, 0 ≤ x → 0 ≤ z → ContinuousOn (fun y => g x y z) (Set.Ici 0))
    (hhom : ∀ t x y z, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      g (t*x) (t*y) (t*z) = t*g x y z)
    (hconv : ConvexOn ℝ {a : ℝ × ℝ | 0 ≤ a.1 ∧ 0 ≤ a.2} (fun a => g a.1 1 a.2))
    {x y z u v w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    g (x+u) (y+v) (z+w) ≤ g x y z + g u v w := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hleft : Tendsto (fun t => y+t) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add ht
  have hright : Tendsto (fun t => v+t) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).add ht
  have hg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 b))
      (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t) :
      Tendsto (fun t => g a (f t) c) (𝓝[>] 0) (𝓝 (g a b c)) :=
    (hcont a c ha hc b hb).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hf, hp⟩)
  have hp := pos.mono fun _ h => add_nonneg hy h.le
  have hq := pos.mono fun _ h => add_nonneg hv h.le
  refine le_of_tendsto_of_tendsto
    (hg (add_nonneg hx hu) (add_nonneg hy hv) (add_nonneg hz hw) (hleft.add hright)
      (hp.and hq |>.mono fun _ h => add_nonneg h.1 h.2))
    ((hg hx hy hz hleft hp).add (hg hu hv hw hright hq)) ?_
  exact pos.mono fun _ h => positive_subadd hhom hconv hx (add_pos_of_nonneg_of_pos hy h)
    hz hu (add_pos_of_nonneg_of_pos hv h) hw

theorem sum_bound {g : ℝ → ℝ → ℝ → ℝ}
    (hcont : ∀ x z, 0 ≤ x → 0 ≤ z → ContinuousOn (fun y => g x y z) (Set.Ici 0))
    (hhom : ∀ t x y z, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      g (t*x) (t*y) (t*z) = t*g x y z)
    (hconv : ConvexOn ℝ {a : ℝ × ℝ | 0 ≤ a.1 ∧ 0 ≤ a.2} (fun a => g a.1 1 a.2))
    {ι : Type*} [Fintype ι] (x y z : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i) :
    g (∑ i, x i) (∑ i, y i) (∑ i, z i) ≤ ∑ i, g (x i) (y i) (z i) := by
  classical
  have hzero : g 0 0 0 = 0 := by
    simpa using hhom 0 0 0 0 le_rfl le_rfl le_rfl le_rfl
  suffices ∀ s : Finset ι, g (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) ≤
      ∑ i ∈ s, g (x i) (y i) (z i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (subadd hcont hhom hconv (hx i) (hy i) (hz i)
      (Finset.sum_nonneg fun j _ => hx j) (Finset.sum_nonneg fun j _ => hy j)
      (Finset.sum_nonneg fun j _ => hz j)).trans (add_le_add le_rfl ih)

end Renyi.ScalarPerspective
