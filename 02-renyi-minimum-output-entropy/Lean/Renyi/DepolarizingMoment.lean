import Renyi.DepolarizingRankTwo
import Renyi.SubunitIntegral
import OAI.InformationTheory.AmplitudeDamping.ZeroBlockEntropy

noncomputable section
namespace Renyi.DepolarizingRankTwo
open Matrix RenyiAntinorm OAI.GAD
open scoped Matrix MatrixOrder ComplexOrder

private theorem determinant_lower {a b l r : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hl : l=a-b) (hr : 0≤r) (x y : Q → ℂ) (hx : pair x x=1) (hy : pair y y=1)
    (W : Matrix Q Q ℂ)
    (hW : W = ((a*b:ℝ):ℂ) • 1 + ((l*a:ℝ):ℂ) • outer x - ((l*b:ℝ):ℂ) • outer y) :
    (1+r*a^2)*(1+r*a*b)^2*(1+r*b^2) ≤ (1+r • W).det.re := by
  let s := 1+r*a*b
  have hs : 0<s := by dsimp [s]; positivity
  have conv : 1+r • W =
      (s:ℂ) • (1 : Matrix Q Q ℂ) + (((r*l*a:ℝ):ℂ)) • outer x - (((r*l*b:ℝ):ℂ)) • outer y := by
    rw [hW]
    ext i j
    simp [s,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  rw [conv,det_two_updates (by exact_mod_cast hs.ne') x y hx hy]
  rw [Complex.star_def,Complex.mul_conj']
  have castEq : ((s:ℂ)^2*((s+((r*l*a:ℝ):ℂ))*(s-((r*l*b:ℝ):ℂ))+((r*l*a:ℝ):ℂ)*((r*l*b:ℝ):ℂ)*(‖pair x y‖:ℂ)^2)) =
      ((s^2*((s+r*l*a)*(s-r*l*b)+(r*l*a)*(r*l*b)*‖pair x y‖^2):ℝ):ℂ) := by push_cast; ring
  rw [castEq,Complex.ofReal_re]
  have e : s+r*l*a = 1+r*a^2 := by dsimp [s]; rw [hl]; ring
  have f : s-r*l*b = 1+r*b^2 := by dsimp [s]; rw [hl]; ring
  rw [e,f]
  change (1+r*a^2)*s^2*(1+r*b^2) ≤ _
  have he : 0 ≤ s^2*r^2*l^2*a*b*‖pair x y‖^2 := by positivity
  nlinarith only [he]

/-- Every positive output with the spin-flip rank-two representation has
the product-state moment lower bound. -/
theorem moment_lower {a b l p : ℝ} (hp : 0<p) (hp' : p<1) (ha : 0≤a) (hb : 0≤b)
    (hl : l=a-b) (x y : Q → ℂ) (hx : pair x x=1) (hy : pair y y=1)
    (W : Matrix Q Q ℂ) (hpos : W.PosSemidef)
    (hW : W = ((a*b:ℝ):ℂ) • 1 + ((l*a:ℝ):ℂ) • outer x - ((l*b:ℝ):ℂ) • outer y) :
    (a^p+b^p)^2 ≤ trPower p W := by
  let v : Fin 4 → ℝ := ![a*a,a*b,a*b,b*b]
  have hv (i : Fin 4) : 0≤v i := by fin_cases i <;> simp [v] <;> positivity
  have hlog (t : ℝ) (ht : 0<t) : ∑ i, Real.log (1+v i/t) ≤
      ∑ i, Real.log (1+hpos.isHermitian.eigenvalues i/t) := by
    rw [← logDetShift_inv_eq_sum hpos ht,logDetShift]
    have hh := determinant_lower ha hb hl (inv_nonneg.mpr ht.le) x y hx hy W hW
    have ppos (i : Fin 4) : 0 < 1+v i/t := by have := hv i; positivity
    rw [← Real.log_prod (fun i _ => (ppos i).ne')]
    apply Real.log_le_log (Finset.prod_pos (fun i _ => ppos i))
    apply le_trans _ (Complex.re_le_norm _)
    convert hh using 1
    simp [v,Fin.prod_univ_succ,div_eq_mul_inv]
    ring
  let c : Q ⊕ Fin 4 → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let u := Sum.elim hpos.isHermitian.eigenvalues v
  have h := SubunitIntegral.moment_nonneg_of_log_nonneg hp hp' c u
    (fun | .inl i => hpos.eigenvalues_nonneg i | .inr i => hv i)
    (fun t ht => by simpa [u,c,Fintype.sum_sum_type,←sub_eq_add_neg] using sub_nonneg.mpr (hlog t ht))
  rw [trPower_eq_sum_eigenvalues _ hpos]
  have hg : ∑ i, (v i)^p ≤ ∑ i, (hpos.isHermitian.eigenvalues i)^p :=
    sub_nonneg.mp (by simpa [u,c,Fintype.sum_sum_type,←sub_eq_add_neg] using h)
  convert hg using 1
  simp [Fin.sum_univ_succ,v,Real.mul_rpow ha ha,Real.mul_rpow ha hb,Real.mul_rpow hb hb]
  ring

end Renyi.DepolarizingRankTwo
