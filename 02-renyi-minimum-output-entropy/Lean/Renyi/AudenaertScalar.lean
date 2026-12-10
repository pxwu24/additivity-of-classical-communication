import Renyi.ScalarWeights
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Entrywise monotonicity of positive scalar two-by-two Schatten powers

This is the scalar comparison in Audenaert, Section 4.4. It applies to
nonnegative entries of two positive semidefinite scalar matrices. -/
namespace Renyi.AudenaertScalar
noncomputable section
open Matrix Renyi.ScalarWeights RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder

def symm (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)]

private def peak (a b c : ℝ) := high (a+c) (a*c-b^2)
private def base (a b c : ℝ) := low (a+c) (a*c-b^2)

private theorem roots (a b c : ℝ) :
    let h := peak a b c
    let l := base a b c
    l ≤ h ∧ a ≤ h ∧ c ≤ h ∧ h+l=a+c ∧
    ∀ x : ℝ, (x-h)*(x-l)=(x-a)*(x-c)-b^2 := by
  let G := Real.sqrt ((a+c)^2-4*(a*c-b^2))
  have d : (a+c)^2-4*(a*c-b^2)=(a-c)^2+4*b^2 := by ring
  have hh : 0 ≤ (a+c)^2-4*(a*c-b^2) := by rw [d]; positivity
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hS : G^2 = (a+c)^2-4*(a*c-b^2) := Real.sq_sqrt hh
  have h : |a-c| ≤ G := by
    simpa only [abs_of_nonneg hG] using sq_le_sq.mp
      (show (a-c)^2 ≤ G^2 by rw [hS,d]; nlinarith [sq_nonneg b])
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  change (a+c-G)/2 ≤ (a+c+G)/2 ∧ a ≤ (a+c+G)/2 ∧ c ≤ (a+c+G)/2 ∧
    (a+c+G)/2+(a+c-G)/2=a+c ∧ ∀ x : ℝ, (x-(a+c+G)/2)*(x-(a+c-G)/2)=(x-a)*(x-c)-b^2
  exact ⟨by linarith,by linarith,by linarith,by ring,fun x => by nlinarith only [hS]⟩

private theorem peak_le {a b c A B C : ℝ} (hb : 0 ≤ b) (ha' : a ≤ A) (hb' : b ≤ B) (hc' : c ≤ C) :
    peak a b c ≤ peak A B C := by
  obtain ⟨_,_,_,_,r⟩ := roots a b c
  obtain ⟨hs,hA,hC,_,R⟩ := roots A B C
  let x := peak a b c
  by_contra! hf
  change peak A B C < x at hf
  have hprod : (x-A)*(x-C) ≤ (x-a)*(x-c) :=
    mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr (hC.trans hf.le))
      (sub_nonneg.mpr (ha'.trans (hA.trans hf.le)))
  have h1 : (x-a)*(x-c)=b^2 := by have e := r x; change (x-x)*_= _ at e; simp only [sub_self,zero_mul] at e; linarith
  have h2 : B^2 < (x-A)*(x-C) := by
    have e := R x
    linarith only [e,mul_pos (sub_pos.mpr hf) (sub_pos.mpr (hs.trans_lt hf))]
  nlinarith only [h1,h2,hprod, sq_le_sq₀ hb (hb.trans hb') |>.mpr hb']

private theorem weak_pair {l h L H p : ℝ} (hl : 0 ≤ l) (hL : 0 ≤ L) (hh : l ≤ h)
    (hH : L ≤ H) (hle : h ≤ H) (hsum : h+l ≤ H+L) (hp : 1 ≤ p) :
    h^p+l^p ≤ H^p+L^p := by
  have h0 : 0 ≤ p := zero_le_one.trans hp
  rcases le_or_gt l L with e | e
  · exact add_le_add (Real.rpow_le_rpow (hl.trans hh) hle h0) (Real.rpow_le_rpow hl e h0)
  have hlt : L < H := e.trans_le (hh.trans hle)
  let a := (h-L)/(H-L)
  let b := (H-h)/(H-L)
  have hd := sub_pos.mpr hlt
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (e.le.trans hh)) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hle) hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have ht : a*H+b*L=h := by dsimp [a,b]; field_simp; ring
  have ht' : b*H+a*L=H+L-h := by dsimp [a,b]; field_simp; ring
  have k₁ := (convexOn_rpow hp).2 (show H ∈ Set.Ici 0 from hL.trans hH)
    (show L ∈ Set.Ici 0 from hL) ha hb hab
  have k₂ := (convexOn_rpow hp).2 (show H ∈ Set.Ici 0 from hL.trans hH)
    (show L ∈ Set.Ici 0 from hL) hb ha (by linarith : b+a=1)
  change (a*H+b*L)^p ≤ a*H^p+b*L^p at k₁
  change (b*H+a*L)^p ≤ b*H^p+a*L^p at k₂
  rw [ht] at k₁
  rw [ht'] at k₂
  have k₃ := Real.rpow_le_rpow hl (show l ≤ H+L-h by linarith) h0
  nlinarith only [k₁,k₂,k₃,congrArg (fun x : ℝ => x*H^p) hab,congrArg (fun x : ℝ => x*L^p) hab]

private theorem invariants (a b c : ℝ) : (symm a b c).trace.re=a+c ∧
    (symm a b c).det.re=a*c-b^2 := by
  simp [symm,Matrix.trace_fin_two,Matrix.det_fin_two_of,Complex.mul_re,pow_two]

private theorem base_nonneg {a b c : ℝ} (h : (symm a b c).PosSemidef) : 0 ≤ base a b c := by
  obtain ⟨ht,hd⟩ := invariants a b c
  have t : 0 ≤ (symm a b c).trace.re := (Complex.nonneg_iff.mp h.trace_nonneg).1
  have e := h.isHermitian.det_eq_prod_eigenvalues
  have d : 0 ≤ (symm a b c).det.re := by
    rw [e,Fin.prod_univ_two]
    simpa using mul_nonneg (h.eigenvalues_nonneg 0) (h.eigenvalues_nonneg 1)
  rw [ht] at t
  rw [hd] at d
  have hS := (Real.sqrt_le_iff).mpr ⟨t, show (a+c)^2-4*(a*c-b^2) ≤ (a+c)^2 by linarith⟩
  exact div_nonneg (sub_nonneg.mpr hS) (by norm_num)

/-- Audenaert's scalar monotonicity for all real exponents at least one, in
the positive-power form used with King's positive-block compression. -/
theorem trPower_entrywise_mono {a b c A B C p : ℝ} (hp : 1 ≤ p)
    (h₁ : (symm a b c).PosSemidef) (h₂ : (symm A B C).PosSemidef)
    (hb : 0 ≤ b) (ha' : a ≤ A) (hb' : b ≤ B) (hc' : c ≤ C) :
    trPower p (symm a b c) ≤ trPower p (symm A B C) := by
  rw [← gramPower_eq_trPower p _ h₁, ← gramPower_eq_trPower p _ h₂,
    (invariants a b c).1,(invariants a b c).2,(invariants A B C).1,(invariants A B C).2]
  obtain ⟨hs,_,_,hT,_⟩ := roots a b c
  obtain ⟨hS,_,_,hT',_⟩ := roots A B C
  exact weak_pair (base_nonneg h₁) (base_nonneg h₂) hs hS (peak_le hb ha' hb' hc')
    (by change peak a b c + base a b c ≤ peak A B C + base A B C; rw [hT,hT']; exact add_le_add ha' hc') hp

end
end Renyi.AudenaertScalar
