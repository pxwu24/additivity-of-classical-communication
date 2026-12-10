import Renyi.RatioScale
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Attainment of the triangular compression ratio on a fixed, finite rectangular shape. -/
noncomputable section
namespace Renyi.RatioMinimum
open Matrix RenyiAntinorm Renyi.GeneralCompression Renyi.Variational
open scoped NNReal Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- Continuity of the trace-power of a rectangular Gram matrix at all ranks. -/
theorem continuous_gramMass {r t : Type*} [Fintype r] [Fintype t] [DecidableEq r]
    {p : ℝ} (hp : 0 < p) : Continuous (gramMass (r := r) (c := t) p) := by
  let e : ℝ≥0 := ⟨p,hp.le⟩
  have he : 0 < e := hp
  have hgram : Continuous (fun X : Matrix r t ℂ => X*Xᴴ) :=
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  have hc : Continuous (fun X : Matrix r t ℂ => (X*Xᴴ)^e) :=
    (CFC.continuousOn_nnrpow e).comp_continuous hgram (fun X => (posSemidef_self_mul_conjTranspose X).nonneg)
  have h : Continuous (fun X : Matrix r t ℂ => ((X*Xᴴ)^e).trace.re) :=
    Complex.continuous_re.comp hc.matrix_trace
  change Continuous (fun X : Matrix r t ℂ => ((X*Xᴴ)^p).trace.re)
  simp only [CFC.nnrpow_eq_rpow he] at h
  exact h

abbrev Triple (r s t u : Type*) := Matrix r t ℂ × Matrix s t ℂ × Matrix s u ℂ

variable {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
  [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]

private def denom (p : ℝ) (V : Triple r s t u) : ℝ := compressedMass p V.1 V.2.1 V.2.2
private def numer (p : ℝ) (V : Triple r s t u) : ℝ := gramMass p (fromBlocks V.1 0 V.2.1 V.2.2)

omit [DecidableEq t] [DecidableEq u] in
private theorem continuous_numer {p : ℝ} (hp : 0 < p) : Continuous (numer (r:=r) (s:=s) (t:=t) (u:=u) p) := by
  apply (continuous_gramMass hp).comp
  exact continuous_fst.matrix_fromBlocks continuous_const (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd)

omit [DecidableEq t] [DecidableEq u] in
private theorem continuous_denom {p : ℝ} (hp : 0 < p) : Continuous (denom (r:=r) (s:=s) (t:=t) (u:=u) p) := by
  have hL : Continuous (fun V : Triple r s t u => gramMass p V.1) := (continuous_gramMass hp).comp continuous_fst
  have hM : Continuous (fun V : Triple r s t u => gramMass p V.2.1) :=
    (continuous_gramMass hp).comp (continuous_fst.comp continuous_snd)
  have hN : Continuous (fun V : Triple r s t u => gramMass p V.2.2) :=
    (continuous_gramMass hp).comp (continuous_snd.comp continuous_snd)
  unfold denom compressedMass ScalarWeights.mass ScalarWeights.massTrace ScalarWeights.massDet
    ScalarWeights.gramPower ScalarWeights.high ScalarWeights.low
  fun_prop (disch := positivity)

private theorem denom_pos_iff {p : ℝ} (hp : 0 < p) (V : Triple r s t u) :
    0 < denom p V ↔ V ≠ 0 := by
  let x := gramMass p V.1
  let y := gramMass p V.2.1
  let z := gramMass p V.2.2
  have hx : 0 ≤ x := gramMass_nonneg _ _
  have hy : 0 ≤ y := gramMass_nonneg _ _
  have hz : 0 ≤ z := gramMass_nonneg _ _
  have hz0 : V = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
    rw [show (x = 0) ↔ V.1 = 0 from ViolationInterior.gramMass_eq_zero_iff hp _,
        show (y = 0) ↔ V.2.1 = 0 from ViolationInterior.gramMass_eq_zero_iff hp _,
        show (z = 0) ↔ V.2.2 = 0 from ViolationInterior.gramMass_eq_zero_iff hp _]
    exact ⟨fun h => by simp [h], fun ⟨a,b,c⟩ => Prod.ext a (Prod.ext b c)⟩
  let D := ScalarTriangle.triangle (x ^ (1/(2*p))) (y ^ (1/(2*p))) (z ^ (1/(2*p)))
  have hid : denom p V = gramMass p D := ScalarWeights.mass_eq_triangle_trPower hp hx hy hz
  have hQ : 1/(2*p) ≠ 0 := (one_div_pos.mpr (mul_pos (by norm_num) hp)).ne'
  constructor
  · intro h hv
    obtain ⟨a,b,c⟩ := hz0.mp hv
    have hd : D = 0 := by
      dsimp only [D]
      rw [a,b,c,Real.zero_rpow hQ]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hid,(ViolationInterior.gramMass_eq_zero_iff hp D).mpr hd] at h
    exact lt_irrefl 0 h
  · intro hv
    have hd : D ≠ 0 := by
      intro he
      have a := congrArg (fun T : ScalarTriangle.Mat => T 0 0) he
      have b := congrArg (fun T : ScalarTriangle.Mat => T 1 0) he
      have c := congrArg (fun T : ScalarTriangle.Mat => T 1 1) he
      apply hv (hz0.mpr ?_)
      refine ⟨?_,?_,?_⟩
      · apply (Real.rpow_eq_zero hx hQ).mp
        change ((x ^ (1/(2*p)) : ℝ) : ℂ) = 0 at a
        exact_mod_cast a
      · apply (Real.rpow_eq_zero hy hQ).mp
        change ((y ^ (1/(2*p)) : ℝ) : ℂ) = 0 at b
        exact_mod_cast b
      · apply (Real.rpow_eq_zero hz hQ).mp
        change ((z ^ (1/(2*p)) : ℝ) : ℂ) = 0 at c
        exact_mod_cast c
    rw [hid]
    exact (gramMass_nonneg _ _).lt_of_ne (Ne.symm ((ViolationInterior.gramMass_eq_zero_iff hp D).not.mpr hd))

/-- Compactness and positive homogeneity turn an arbitrary strict violation
into an attained minimum below one on that very same rectangular shape. -/
theorem exists_minimizer_of_mass_violation {p : ℝ} (hp : 0 < p)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    (violation : gramMass p (fromBlocks L 0 M N) < compressedMass p L M N) :
    ∃ (δ : ℝ) (A : Matrix r t ℂ) (B : Matrix s t ℂ) (C : Matrix s u ℂ),
      δ < 1 ∧ MinimizesRatio p δ A B C := by
  let E := Triple r s t u
  let V₀ : E := (L,M,N)
  let F := fun V : E => triangleRatio p V.1 V.2.1 V.2.2
  let S := Metric.sphere (0:E) 1
  let normal := fun V : E => ‖V‖⁻¹ • V
  have onSphere (V : E) (hV : V ≠ 0) : normal V ∈ S := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [show normal V = ‖V‖⁻¹ • V from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hV)]
  have sphere_ne {V : E} (hV : V ∈ S) : V ≠ 0 := by
    intro he
    have h := mem_sphere_zero_iff_norm.mp hV
    exact zero_ne_one (by simpa only [he,norm_zero] using h)
  have hom (V : E) (hV : V ≠ 0) : F (normal V) = F V :=
    RatioScale.triangleRatio_smul hp (inv_pos.mpr (norm_pos_iff.mpr hV)) V.1 V.2.1 V.2.2
  have hd : 0 < denom p V₀ := (gramMass_nonneg p _).trans_lt violation
  have hv₀ : V₀ ≠ 0 := (denom_pos_iff hp V₀).mp hd
  have hF : ContinuousOn F S := by
    change ContinuousOn (fun V : E => numer p V / denom p V) S
    exact (continuous_numer hp).continuousOn.div (continuous_denom hp).continuousOn
      fun V hV => ((denom_pos_iff hp V).mpr (sphere_ne hV)).ne'
  have hc : IsCompact S := isCompact_sphere _ _
  obtain ⟨V,hV,hmin⟩ := hc.exists_isMinOn ⟨_,onSphere V₀ hv₀⟩ hF
  have hdom := (denom_pos_iff hp V).mpr (sphere_ne hV)
  have lower (Q : E) (hQ : Q ≠ 0) : F V ≤ F Q :=
    (isMinOn_iff.mp hmin _ (onSphere Q hQ)).trans_eq (hom Q hQ)
  refine ⟨F V,V.1,V.2.1,V.2.2,(lower V₀ hv₀).trans_lt ?_,hdom,rfl,?_⟩
  · apply (div_lt_iff₀ hd).mpr
    rw [one_mul]
    exact violation
  · intro A B C hQ
    exact lower (A,B,C) ((denom_pos_iff hp (A,B,C)).mp hQ)

omit [DecidableEq t] [DecidableEq u] in
theorem lowerCompression_iff {p : ℝ} (hp : 0 < p)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    LowerCompressionAt p L M N ↔ compressedMass p L M N ≤ gramMass p (fromBlocks L 0 M N) := by
  rw [RatioScale.compressedMass_eq hp]
  exact Real.rpow_le_rpow_iff (gramMass_nonneg p _) (gramMass_nonneg p _)
    (inv_pos.mpr (mul_pos (by norm_num) hp))

/-- An actual failure of Schatten reverse compression admits a strict
minimizing witness for the manuscript's ratio and remains a failure there. -/
theorem exists_violating_minimizer {p : ℝ} (hp : 0 < p)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    (h : ¬ LowerCompressionAt p L M N) :
    ∃ (δ : ℝ) (A : Matrix r t ℂ) (B : Matrix s t ℂ) (C : Matrix s u ℂ),
      δ < 1 ∧ MinimizesRatio p δ A B C ∧ ¬ LowerCompressionAt p A B C := by
  have hv := lt_of_not_ge ((lowerCompression_iff hp L M N).not.mp h)
  obtain ⟨δ,A,B,C,hδ,hm⟩ := exists_minimizer_of_mass_violation hp L M N hv
  refine ⟨δ,A,B,C,hδ,hm,(lowerCompression_iff hp A B C).not.mpr ?_⟩
  exact not_le_of_gt ((hm.attains_mass A B C).trans_lt (mul_lt_of_lt_one_left hm.domain hδ))

end Renyi.RatioMinimum
