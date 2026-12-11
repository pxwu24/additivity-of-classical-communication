import Renyi.CompressionHessian
import Renyi.OuterPinching
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-!
# From the open cone to singular outer blocks

The Schatten trace functional is continuous on pairs of positive semidefinite
matrices. Adding the same positive multiple of the identity to each block
therefore reduces joint convexity to the positive definite case.
-/

noncomputable section

namespace Renyi.TwoCompressions

open Matrix Filter Topology MeasureTheory TriangularHessian OuterPinching
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def pdPairs (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ × Matrix ι ι ℂ) :=
  {x | x.1.PosDef ∧ x.2.PosDef}

def psdPairs (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ × Matrix ι ι ℂ) :=
  {x | x.1.PosSemidef ∧ x.2.PosSemidef}

def pairPhi (p : ℝ) (s : ι → ℝ) (x : Mat × Mat) := phi p s x.1 x.2

private theorem matrix_rpow_continuousOn {V : Type*} [TopologicalSpace V] {S : Set V}
    {A : V → Mat} (hc : ContinuousOn A S) (hp : ∀ x ∈ S, (A x).PosSemidef)
    {p : ℝ} (h : 0 ≤ p) : ContinuousOn (fun x => (A x) ^ p) S := by
  simp only [CFC.rpow_def]
  exact hc.cfc_nnreal_of_mem_nhdsSet (s := Set.univ) (fun x : ℝ≥0 => x ^ p)
    Filter.univ_mem (fun x hx => (hp x hx).nonneg) (NNReal.continuousOn_rpow_const (.inr h))

theorem pairPhi_continuousOn {p : ℝ} (hp : 0 < p) (s : ι → ℝ) :
    ContinuousOn (pairPhi p s) (psdPairs ι) := by
  have he : 0 ≤ (2*p)⁻¹ := by positivity
  have hR := matrix_rpow_continuousOn
    (continuous_fst.continuousOn (s := psdPairs ι)) (fun _ hx => hx.1) he
  have hT := matrix_rpow_continuousOn
    (continuous_snd.continuousOn (s := psdPairs ι)) (fun _ hx => hx.2) he
  have hb : Continuous (fun a : Mat × Mat =>
      fromBlocks a.1 (0 : Mat) (diagonal (fun i => (s i : ℂ))) a.2) :=
    continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
  have hZ := hb.comp_continuousOn (hR.prodMk hT)
  have hG := matrix_rpow_continuousOn (hZ.mul hZ.star)
    (fun x _ => Matrix.posSemidef_self_mul_conjTranspose _) hp.le
  exact Complex.continuous_re.comp_continuousOn
    (continuous_id.matrix_trace.comp_continuousOn hG)

omit [DecidableEq ι] in
theorem pdPairs_subset_psdPairs : pdPairs ι ⊆ psdPairs ι :=
  fun _ hx => ⟨hx.1.posSemidef, hx.2.posSemidef⟩

omit [DecidableEq ι] in
theorem convex_pdPairs : Convex ℝ (pdPairs ι) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with ha' | ha'
  · subst a
    rw [zero_add] at hab
    simpa [hab] using hy
  · exact ⟨(hx.1.smul ha').add_posSemidef (hy.1.posSemidef.smul hb),
           (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)⟩

omit [DecidableEq ι] in
theorem convex_psdPairs : Convex ℝ (psdPairs ι) := by
  intro x hx y hy a b ha hb _
  exact ⟨(hx.1.smul ha).add (hy.1.smul hb), (hx.2.smul ha).add (hy.2.smul hb)⟩

/-- Continuous extension using the shifts (R + εI, T + εI). -/
theorem convexOn_psdPairs_of_pdPairs {f : Mat × Mat → ℝ}
    (hc : ContinuousOn f (psdPairs ι)) (h : ConvexOn ℝ (pdPairs ι) f) :
    ConvexOn ℝ (psdPairs ι) f := by
  let reg (x : Mat × Mat) (ε : ℝ) := ε • ((1 : Mat), (1 : Mat)) + x
  have hreg (x : Mat × Mat) (hx : x ∈ psdPairs ι) {ε : ℝ} (he : 0 < ε) :
      reg x ε ∈ pdPairs ι :=
    ⟨(Matrix.PosDef.one.smul he).add_posSemidef hx.1,
     (Matrix.PosDef.one.smul he).add_posSemidef hx.2⟩
  have hlim (x : Mat × Mat) (hx : x ∈ psdPairs ι) :
      Tendsto (fun ε => f (reg x ε)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    have hcont : Continuous (reg x) := by unfold reg; fun_prop
    have ht : Tendsto (reg x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa only [reg, zero_smul, zero_add] using (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    refine (hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩)
    exact eventually_mem_nhdsWithin.mono fun _ he => pdPairs_subset_psdPairs (hreg x hx he)
  refine ⟨convex_psdPairs, ?_⟩
  intro x hx y hy a b ha hb hab
  refine le_of_tendsto_of_tendsto (hlim _ (convex_psdPairs hx hy ha hb hab))
    (((hlim x hx).const_smul a).add ((hlim y hy).const_smul b)) ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have eq : a • reg x ε + b • reg y ε = reg (a • x + b • y) ε := by
    unfold reg
    rw [smul_add, smul_add, add_add_add_comm, Convex.combo_self hab]
  rw [← eq]
  exact h.2 (hreg x hx hε) (hreg y hy hε) ha hb hab

/-- The data only concern chords between strictly positive pairs.
The trace formula and the conclusion use the actual matrix powers on
the full closed cone, including singular matrices. -/
theorem jointConvexity_of_stieltjes (s : ι → ℝ) {p : ℝ} (hp : 0 < p)
    {μ : Measure StieltjesKernel.HalfLine} [SFinite μ]
    {A B K : ℝ → ℝ → ℝ → ℝ} (H : KernelToCost.Hypotheses μ (p⁻¹-1) A B K)
    (Df : DiagonalData (outerPower (profile p⁻¹) (1-p⁻¹/2)) A)
    (Dh : DiagonalData (profile p⁻¹) B)
    (Dk : MixedData (p⁻¹/2) (1-p⁻¹/2) (profile p⁻¹) K)
    (hd : ∀ x ∈ pdPairs ι, ∀ y ∈ pdPairs ι,
      DifferentiableOn ℝ (chord (pairPhi p s) x y) (Set.Ioo 0 1))
    (hdd : ∀ x ∈ pdPairs ι, ∀ y ∈ pdPairs ι, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ d : CompressionPoint p⁻¹ ι ι (ι ⊕ ι),
        HasDerivAt (deriv (chord (pairPhi p s) x y)) (p * d.raw) t) :
    JointConvexity p s := by
  refine convexOn_psdPairs_of_pdPairs (pairPhi_continuousOn hp s) ?_
  refine convexOn_of_stieltjes ι ι (ι ⊕ ι) convex_pdPairs (pairPhi p s) H Df Dh Dk ?_ hd ?_
  · intro x hx y hy
    have hc : Continuous (fun t : ℝ => (1 - t) • x + t • y) := by fun_prop
    exact (pairPhi_continuousOn hp s).comp hc.continuousOn fun t ht =>
      pdPairs_subset_psdPairs (convex_pdPairs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  · simpa only [inv_inv] using hdd

end Renyi.TwoCompressions

