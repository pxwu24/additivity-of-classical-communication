import Renyi.GeneralQubit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Scalar chord coefficients and the gradient of the triangular Gram power
sum, at strictly positive block masses and 0 < p < 1 (q = 2p). -/
namespace Renyi.ScalarWeights
open scoped ComplexOrder
noncomputable section

def high (t d : ℝ) : ℝ := (t + Real.sqrt (t^2-4*d))/2
def low (t d : ℝ) : ℝ := (t - Real.sqrt (t^2-4*d))/2

def slope (p H L : ℝ) := (H^p-L^p)/(H-L)
def intercept (p H L : ℝ) := (H*L^p-L*H^p)/(H-L)

private theorem pow_deriv_mul {x : ℝ} (hx : 0 < x) (p : ℝ) : x^(p-1)*x = x^p := by
  simpa using (Real.rpow_add_one hx.ne' (p-1)).symm

theorem chord_coefficients_pos {p H L : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hL : 0 < L) (hHL : L < H) :
    0 < slope p H L ∧ 0 < intercept p H L := by
  refine ⟨div_pos (sub_pos.mpr (Real.rpow_lt_rpow hL.le hHL hp)) (sub_pos.mpr hHL), ?_⟩
  have h := Real.rpow_lt_rpow_of_neg hL hHL (sub_neg.mpr hp')
  have hH := hL.trans hHL
  unfold intercept
  apply div_pos _ (sub_pos.mpr hHL)
  rw [← pow_deriv_mul hH p, ← pow_deriv_mul hL p]
  nlinarith only [mul_pos (mul_pos hL hH) (sub_pos.mpr h)]

private theorem chord_at_roots {p H L : ℝ} (hHL : L < H) :
    H^p = slope p H L * H + intercept p H L ∧
    L^p = slope p H L * L + intercept p H L := by
  unfold slope intercept
  constructor <;> field_simp [(sub_pos.mpr hHL).ne'] <;> ring

theorem root_info {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (hg : 0 < t^2-4*d) :
    0 < low t d ∧ low t d < high t d ∧ low t d * high t d = d := by
  have hs := Real.sq_sqrt hg.le
  have hr := Real.sqrt_pos.mpr hg
  dsimp [low, high]
  refine ⟨by nlinarith, by linarith, by nlinarith⟩

def gramPower (p t d : ℝ) : ℝ := (high t d)^p + (low t d)^p

/-- Derivative with independent perturbations of trace and determinant. -/
theorem gramPower_deriv {p u t' d' : ℝ} {t d : ℝ → ℝ}
    (ht : HasDerivAt t t' u) (hd : HasDerivAt d d' u)
    (ht0 : 0 < t u) (hd0 : 0 < d u) (hg : 0 < (t u)^2 - 4*d u) :
    HasDerivAt (fun v => gramPower p (t v) (d v))
      (p*(slope p (high (t u) (d u)) (low (t u) (d u))*t' +
          intercept p (high (t u) (d u)) (low (t u) (d u)) * d'/(d u))) u := by
  let H := high (t u) (d u)
  let L := low (t u) (d u)
  let G := Real.sqrt ((t u)^2 - 4*d u)
  have hG : 0 < G := Real.sqrt_pos.mpr hg
  obtain ⟨hL,hHL,hLH⟩ := root_info ht0 hd0 hg
  change 0 < L at hL
  change L < H at hHL
  change L*H=d u at hLH
  have hH := hL.trans hHL
  have hHL' : H-L=G := by dsimp [H,L,high,low,G]; ring
  have hsum : H+L=t u := by dsimp [H,L,high,low]; ring
  let Hv := (H*t'-d')/G
  let Lv := (d'-L*t')/G
  have hsum' : Hv+Lv=t' := by dsimp [Hv,Lv]; field_simp [hG.ne']; nlinarith only [congrArg (fun a => a*t') hHL']
  have hprod' : Hv*L+H*Lv=d' := by dsimp [Hv,Lv]; field_simp [hG.ne']; nlinarith only [congrArg (fun a => a*d') hHL']
  have hdr := ((ht.pow 2).sub (hd.const_mul 4)).sqrt hg.ne'
  have HH : HasDerivAt (fun v => high (t v) (d v)) Hv u := by
    convert (ht.add hdr).div_const 2 using 1
    · rfl
    · dsimp [Hv, H, high, G] at *
      field_simp
      ring
  have LL : HasDerivAt (fun v => low (t v) (d v)) Lv u := by
    convert (ht.sub hdr).div_const 2 using 1
    · rfl
    · dsimp [Lv, L, low, G] at *
      field_simp
      ring
  have hpow := (HH.rpow_const (p := p) (Or.inl hH.ne')).add (LL.rpow_const (p := p) (Or.inl hL.ne'))
  convert hpow using 1
  · rfl
  · change p*(slope p H L*t' + intercept p H L*d'/d u) =
      Hv*p*H^(p-1)+Lv*p*L^(p-1)
    obtain ⟨cH,cL⟩ := chord_at_roots (p := p) hHL
    have eH : H^(p-1) = slope p H L + intercept p H L/H := by
      apply (mul_right_cancel₀ hH.ne')
      rw [pow_deriv_mul hH, cH, add_mul, div_mul_cancel₀ _ hH.ne']
    have eL : L^(p-1) = slope p H L + intercept p H L/L := by
      apply (mul_right_cancel₀ hL.ne')
      rw [pow_deriv_mul hL, cL, add_mul, div_mul_cancel₀ _ hL.ne']
    rw [eH,eL,← hLH,← hsum',← hprod']
    field_simp [hL.ne', hH.ne']
    ring

/-- The three variables are the q-th powers of the block norms. -/
def massTrace (p x y z : ℝ) := x^(1/p)+y^(1/p)+z^(1/p)
def massDet (p x z : ℝ) := x^(1/p)*z^(1/p)
def mass (p x y z : ℝ) := gramPower p (massTrace p x y z) (massDet p x z)

def slopeAt (p x y z : ℝ) := slope p
  (high (massTrace p x y z) (massDet p x z)) (low (massTrace p x y z) (massDet p x z))
def interceptAt (p x y z : ℝ) := intercept p
  (high (massTrace p x y z) (massDet p x z)) (low (massTrace p x y z) (massDet p x z))

theorem mass_data {p x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < massTrace p x y z ∧ 0 < massDet p x z ∧
    0 < (massTrace p x y z)^2 - 4*massDet p x z := by
  let a := x^(1/p)
  let b := y^(1/p)
  let c := z^(1/p)
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  have hb : 0 < b := Real.rpow_pos_of_pos hy _
  have hc : 0 < c := Real.rpow_pos_of_pos hz _
  change 0 < a+b+c ∧ 0 < a*c ∧ 0 < (a+b+c)^2-4*(a*c)
  refine ⟨by positivity, mul_pos ha hc, ?_⟩
  nlinarith only [sq_nonneg (a-c), mul_pos hb hb, mul_pos ha hb, mul_pos hb hc]

theorem weights_pos {p x y z : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < slopeAt p x y z ∧ 0 < interceptAt p x y z := by
  obtain ⟨ht,hd,hg⟩ := mass_data (p := p) hx hy hz
  obtain ⟨hL,hHL,_⟩ := root_info ht hd hg
  exact chord_coefficients_pos hp hp' hL hHL

/-- The scalar gradient evaluated along an arbitrary differentiable curve:
the coefficients of x', y', z' are the three partial derivatives. -/
theorem mass_gradient {p u X Y Z : ℝ} {x y z : ℝ → ℝ} (hp : 0 < p)
    (hx : HasDerivAt x X u) (hy : HasDerivAt y Y u) (hz : HasDerivAt z Z u)
    (hx0 : 0 < x u) (hy0 : 0 < y u) (hz0 : 0 < z u) :
    let k₁ := slopeAt p (x u) (y u) (z u)
    let k₀ := interceptAt p (x u) (y u) (z u)
    HasDerivAt (fun v => mass p (x v) (y v) (z v))
      ((k₁*(x u)^(1/p-1)+k₀/(x u))*X +
       (k₁*(y u)^(1/p-1))*Y +
       (k₁*(z u)^(1/p-1)+k₀/(z u))*Z) u := by
  dsimp only
  obtain ⟨ht,hd,hg⟩ := mass_data (p := p) hx0 hy0 hz0
  have hX := hx.rpow_const (p := 1/p) (Or.inl hx0.ne')
  have hY := hy.rpow_const (p := 1/p) (Or.inl hy0.ne')
  have hZ := hz.rpow_const (p := 1/p) (Or.inl hz0.ne')
  have h := gramPower_deriv (p := p) ((hX.add hY).add hZ) (hX.mul hZ) ht hd hg
  convert h using 1
  · rfl
  · let k := slopeAt p (x u) (y u) (z u)
    let c := interceptAt p (x u) (y u) (z u)
    let U := (x u)^(1/p-1)
    let V := (y u)^(1/p-1)
    let W := (z u)^(1/p-1)
    change (k*U+c/x u)*X + k*V*Y + (k*W+c/z u)*Z =
      p*(k*(X*(1/p)*U + Y*(1/p)*V + Z*(1/p)*W)
        + c*(X*(1/p)*U*(z u)^(1/p)+(x u)^(1/p)*(Z*(1/p)*W))/((x u)^(1/p)*(z u)^(1/p)))
    have hU : U ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have hW : W ≠ 0 := (Real.rpow_pos_of_pos hz0 _).ne'
    rw [← pow_deriv_mul hx0 (1/p), ← pow_deriv_mul hz0 (1/p)]
    change (k*U+c/x u)*X + k*V*Y + (k*W+c/z u)*Z =
      p*(k*(X*(1/p)*U + Y*(1/p)*V + Z*(1/p)*W)
        + c*(X*(1/p)*U*(W*z u)+(U*x u)*(Z*(1/p)*W))/((U*x u)*(W*z u)))
    field_simp [hp.ne',hx0.ne',hz0.ne',hU,hW]
    ring

/-- Differentiability in the three real masses together, including interior points
where the two exterior masses coincide. -/
theorem differentiableAt_mass {p x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    DifferentiableAt ℝ (fun a : ℝ × ℝ × ℝ => mass p a.1 a.2.1 a.2.2) (x,y,z) := by
  obtain ⟨ht,hd,hg⟩ := mass_data (p := p) hx hy hz
  obtain ⟨hL,hHL,_⟩ := root_info ht hd hg
  let P : ℝ × ℝ × ℝ := (x,y,z)
  let t := fun a : ℝ × ℝ × ℝ => massTrace p a.1 a.2.1 a.2.2
  let d := fun a : ℝ × ℝ × ℝ => massDet p a.1 a.2.2
  have h₁ : DifferentiableAt ℝ (fun a : ℝ × ℝ × ℝ => a.1^(1/p)) P := by
    exact differentiableAt_fst.rpow_const (Or.inl hx.ne')
  have h₂ : DifferentiableAt ℝ (fun a : ℝ × ℝ × ℝ => a.2.1^(1/p)) P :=
    (differentiableAt_fst.comp P differentiableAt_snd).rpow_const (Or.inl hy.ne')
  have h₃ : DifferentiableAt ℝ (fun a : ℝ × ℝ × ℝ => a.2.2^(1/p)) P :=
    (differentiableAt_snd.comp P differentiableAt_snd).rpow_const (Or.inl hz.ne')
  have ht' : DifferentiableAt ℝ t P := (h₁.add h₂).add h₃
  have hd' : DifferentiableAt ℝ d P := h₁.mul h₃
  have hs := ((ht'.pow 2).sub (hd'.const_mul 4)).sqrt hg.ne'
  have hh : DifferentiableAt ℝ (fun a => high (t a) (d a)) P := by
    unfold high
    apply (ht'.add hs).mul_const (1/2 : ℝ) |>.congr_of_eventuallyEq
    filter_upwards with a
    simp [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, div_eq_mul_inv]
  have hl : DifferentiableAt ℝ (fun a => low (t a) (d a)) P := by
    unfold low
    apply (ht'.sub hs).mul_const (1/2 : ℝ) |>.congr_of_eventuallyEq
    filter_upwards with a
    simp [Pi.sub_apply, Pi.pow_apply, div_eq_mul_inv]
  exact (hh.rpow_const (Or.inl (hL.trans hHL).ne')).add (hl.rpow_const (Or.inl hL.ne'))

/-- In the paper's norm variables, the exterior powers become a^(2-q) and
a^(-q). The analogous middle coefficient has no intercept term. -/
theorem norm_coordinate_weights {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    (a^(2*p))^(1/p-1) = a^(2-2*p) ∧ (a^(2*p))⁻¹ = a^(-(2*p)) := by
  constructor
  · rw [← Real.rpow_mul ha.le]
    congr 1
    field_simp
  · exact (Real.rpow_neg ha.le _).symm

/-- The eigenvalue expression is the actual CFC trace power, including
degenerate spectra. -/
theorem gramPower_eq_trPower (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) :
    gramPower p A.trace.re A.det.re = RenyiAntinorm.trPower p A := by
  let e := hA.isHermitian.eigenvalues
  have ht := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  have hd := congrArg Complex.re hA.isHermitian.det_eq_prod_eigenvalues
  have hs : A.trace.re = e 0 + e 1 := by
    simpa only [Fin.sum_univ_two, Complex.add_re, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using ht
  have hm : A.det.re = e 0 * e 1 := by
    simpa only [Fin.prod_univ_two, Complex.mul_re, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hd
  rw [RenyiAntinorm.trPower_eq_sum_eigenvalues _ hA, Fin.sum_univ_two]
  change gramPower p A.trace.re A.det.re = (e 0)^p + (e 1)^p
  simp only [gramPower, high, low, hs, hm,
    show (e 0+e 1)^2-4*(e 0*e 1)=(e 0-e 1)^2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_total (e 1) (e 0) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      show (e 0+e 1+(e 0-e 1))/2=e 0 by ring,
      show (e 0+e 1-(e 0-e 1))/2=e 1 by ring]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      show (e 0+e 1+ -(e 0-e 1))/2=e 1 by ring,
      show (e 0+e 1- -(e 0-e 1))/2=e 0 by ring, add_comm]

/-- The scalar function differentiated above is exactly the q-th power of the
Schatten norm of the triangle with block masses x,y,z, where q=2p. -/
theorem mass_eq_triangle_trPower {p x y z : ℝ} (hp : 0 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let D := Renyi.ScalarTriangle.triangle (x^(1/(2*p))) (y^(1/(2*p))) (z^(1/(2*p)))
    mass p x y z = RenyiAntinorm.trPower p (D*D.conjTranspose) := by
  dsimp only
  rw [← gramPower_eq_trPower _ _ (Matrix.posSemidef_self_mul_conjTranspose _)]
  obtain ⟨hT,hD⟩ := Renyi.GeneralQubit.triangle_gram_invariants
    (x^(1/(2*p))) (y^(1/(2*p))) (z^(1/(2*p)))
  rw [hT,hD, Complex.ofReal_re,mul_pow]
  have hsq {t : ℝ} (ht : 0 ≤ t) : (t^(1/(2*p)))^2 = t^(1/p) := by
    rw [← Real.rpow_natCast (t^(1/(2*p))) 2, ← Real.rpow_mul ht]
    congr 1
    push_cast
    field_simp
  simp only [hsq hx,hsq hy,hsq hz,mass,massTrace,massDet]

end
end Renyi.ScalarWeights
