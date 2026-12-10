import Renyi.KingScalar

/-! # Positive two-by-two scalar block aggregation

The psd condition is retained under normalization, weighted averaging and
enlargement of the exterior moments. Coordinates with zero middle mass
are filled with a feasible reference pair and have zero weight. -/
noncomputable section
namespace Renyi.KingAggregation
open Renyi.KingScalar
open scoped BigOperators

private theorem normalized {m u v : ℝ} (hm : 0<m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : m^2 ≤ u*v) : (u/m,v/m) ∈ domain := by
  refine ⟨div_nonneg hu hm.le,div_nonneg hv hm.le,?_⟩
  change 1 ≤ u/m * (v/m)
  rw [div_mul_div_comm]
  exact (le_div_iff₀ (mul_pos hm hm)).mpr (by nlinarith)

variable {ι : Type*} [Fintype ι]

/-- The compressed scalar matrix is positive semidefinite. -/
theorem norm_gain_domain {p : ℝ} (hp : 1 < p)
    (x y z : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hps : ∀ i, (x i)^2 ≤ y i * z i)
    {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hXmass : (∑ i, x i ^ p) = X^p) (hYmass : (∑ i, y i^p) ≤ Y^p)
    (hZmass : (∑ i, z i^p) ≤ Z^p) : X^2 ≤ Y*Z := by
  have hp0 : 0 < p := by linarith
  have hpow (u : ℝ) (hu : 0 ≤ u) : (u^2)^p = (u^p)^2 := by
    rw [pow_two, Real.mul_rpow hu hu, pow_two]
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r:=fun i => x i ^ p) (f:=fun i => y i^p) (g:=fun i => z i^p)
    (fun i _ => Real.rpow_nonneg (hy i) _) (fun i _ => Real.rpow_nonneg (hz i) _)
    (fun i _ => by
      rw [← hpow _ (hx i), ← Real.mul_rpow (hy i) (hz i)]
      exact Real.rpow_le_rpow (sq_nonneg _) (hps i) hp0.le)
  rw [hXmass] at hs
  apply (Real.rpow_le_rpow_iff (sq_nonneg X) (mul_nonneg hY hZ) hp0).mp
  rw [hpow _ hX,Real.mul_rpow hY hZ]
  exact hs.trans (mul_le_mul hYmass hZmass
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hz i) p) (Real.rpow_nonneg hY p))

/-- King's scalar power-moment conclusion for diagonal psd triangles.
Only separate Schatten moment caps for the exterior blocks are required. -/
theorem norm_gain_le_sum {p : ℝ} (hp : 1 < p) (f : ℝ → ℝ → ℝ → ℝ)
    (hh : ∀ t x y z : ℝ, 0 < t → 0 ≤ x → 0 ≤ y → 0 ≤ z → x^2 ≤ y*z →
      f (t*x) (t*y) (t*z) = t^p * f x y z)
    (h0 : ∀ y z : ℝ, 0 ≤ y → 0 ≤ z → f 0 y z = 0)
    (hc : ConvexOn ℝ domain (fun a : ℝ × ℝ => f 1 a.1 a.2))
    (hm : ∀ {a b c d : ℝ}, (a,b) ∈ domain → a ≤ c → b ≤ d → f 1 c d ≤ f 1 a b)
    (x y z : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hps : ∀ i, (x i)^2 ≤ y i * z i)
    {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hXmass : (∑ i, x i ^ p) = X^p) (hYmass : (∑ i, y i^p) ≤ Y^p)
    (hZmass : (∑ i, z i^p) ≤ Z^p) : f X Y Z ≤ ∑ i, f (x i) (y i) (z i) := by
  classical
  have hp0 : 0 < p := by linarith
  rcases hX.eq_or_lt with hzX | hposX
  · subst X
    rw [Real.zero_rpow hp0.ne'] at hXmass
    have hzero (i : ι) : x i = 0 := by
      apply (Real.rpow_eq_zero (hx i) hp0.ne').mp
      apply le_antisymm _ (Real.rpow_nonneg (hx i) _)
      rw [← hXmass]
      exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hx j) _) (Finset.mem_univ i)
    simp [hzero,h0,hy,hz,hY,hZ]
  let w (i : ι) := x i^p / X^p
  let v (i : ι) : ℝ × ℝ := if x i = 0 then (1,1) else (y i/x i,z i/x i)
  have hXp : 0 < X^p := Real.rpow_pos_of_pos hposX p
  have hwt : ∑ i, w i = 1 := by dsimp [w]; rw [← Finset.sum_div, hXmass, div_self hXp.ne']
  have hw (i : ι) : 0 ≤ w i := div_nonneg (Real.rpow_nonneg (hx i) _) hXp.le
  have hv (i : ι) : v i ∈ domain := by
    dsimp [v]; split_ifs with e
    · norm_num [domain]
    · exact normalized (lt_of_le_of_ne (hx i) (Ne.symm e)) (hy i) (hz i) (hps i)
  have hj := hc.map_sum_le (fun i (_ : i ∈ Finset.univ) => hw i) hwt
    (fun i (_ : i ∈ Finset.univ) => hv i)
  have hbar := hc.1.sum_mem (fun i (_ : i ∈ Finset.univ) => hw i) hwt (fun i _ => hv i)
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hj
  have hcoord (i : ι) : w i * (v i).1 = w i * (y i/x i) ∧
      w i * (v i).2 = w i * (z i/x i) := by
    dsimp [v]; split_ifs with e
    · simp [w,e,Real.zero_rpow hp0.ne']
    · exact ⟨rfl,rfl⟩
  have hMeanY : (∑ i, w i*(v i).1) ≤ Y/X := by
    calc
      _ = ∑ i, w i*(y i/x i) := Finset.sum_congr rfl (fun i _ => (hcoord i).1)
      _ ≤ _ := FangAggregation.ratio_mean_le hp hposX hY x y hx hy hYmass hwt
  have hMeanZ : (∑ i, w i*(v i).2) ≤ Z/X := by
    calc
      _ = ∑ i, w i*(z i/x i) := Finset.sum_congr rfl (fun i _ => (hcoord i).2)
      _ ≤ _ := FangAggregation.ratio_mean_le hp hposX hZ x z hx hz hZmass hwt
  have hb : ((∑ i, w i*(v i).1),(∑ i, w i*(v i).2)) ∈ domain := by
    simpa only [domain,Set.mem_ofPred_eq,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] using hbar
  have newdom : (Y/X,Z/X) ∈ domain :=
    ⟨div_nonneg hY hposX.le,div_nonneg hZ hposX.le,
      hb.2.2.trans (mul_le_mul hMeanY hMeanZ hb.2.1 (div_nonneg hY hposX.le))⟩
  have hom (s u v : ℝ) (hs : 0 < s) (hd : (u/s,v/s) ∈ domain) :
      f s u v = s^p * f 1 (u/s) (v/s) := by
    have e := hh s 1 (u/s) (v/s) hs zero_le_one hd.1 hd.2.1 (by simpa using hd.2.2)
    simpa [mul_one, mul_div_cancel₀ _ hs.ne', mul_div_cancel_left₀ _ hs.ne'] using e
  calc
    f X Y Z = X^p * f 1 (Y/X) (Z/X) := hom X Y Z hposX newdom
    _ ≤ X^p * ∑ i, w i * f 1 (v i).1 (v i).2 :=
      mul_le_mul_of_nonneg_left ((hm hb hMeanY hMeanZ).trans hj) hXp.le
    _ = ∑ i, f (x i) (y i) (z i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases (hx i).eq_or_lt with hi | hi
      · simp [w,v,← hi,h0 _ _ (hy i) (hz i),Real.zero_rpow hp0.ne']
      · rw [hom _ _ _ hi (normalized hi (hy i) (hz i) (hps i))]
        simp [v,w,hi.ne']
        field_simp

end Renyi.KingAggregation
