import Renyi.FangIntegral
import Renyi.PositiveAntinorm
import OAI.InformationTheory.AmplitudeDamping.ZeroBlockEntropy

/-! # Pinching for the triangular fractional power inequality
Uses the logdet bounds proved by openai/math (amplitude-damping
formalization, Apache-2.0). The transfer from logdet to the Schatten
powers of order between one and two is given by `FangIntegral`. -/
noncomputable section
namespace Renyi.FangPinching
open Matrix OAI.GAD RenyiAntinorm Renyi.FangIntegral Set
open scoped BigOperators ComplexOrder MatrixOrder

/-- Excess of the scalar triangle's Gram moment over its separate block
moments. The first argument after the exponent is the central block energy. -/
def gain (p x y z : ℝ) : ℝ :=
  (blockLambdaPlus x y z)^p + (blockLambdaMinus x y z)^p - x^p - y^p - z^p

private theorem gain_spectrum (p x y z : ℝ) :
    ∑ i, deficitSigns i * (deficitSpectrum x y z i)^p = -gain p x y z := by
  simp [gain,deficitSpectrum,deficitSigns,Fin.sum_univ_succ]
  ring

/-- Every pointwise logarithmic comparison between scalar deficits yields
the same comparison between the corresponding gains. -/
theorem gain_weighted_le_of_log_le {α : Type*} [Fintype α] {p : ℝ}
    (hp : 1 < p) (hp' : p < 2) (c x y z : α → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hlog : ∀ t : ℝ, 0 < t → ∑ i, c i * deficitLog (x i) (y i) (z i) t ≤ 0) :
    ∑ i, c i * gain p (x i) (y i) (z i) ≤ 0 := by
  have h := moment_nonneg_of_log_nonpos hp hp'
    (fun i : α × Fin 5 ↦ c i.1 * deficitSigns i.2)
    (fun i ↦ deficitSpectrum (x i.1) (y i.1) (z i.1) i.2)
    (fun i ↦ deficitSpectrum_nonneg (hx i.1) (hy i.1) (hz i.1) i.2) ?_ ?_
  · simpa only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum,gain_spectrum,
      mul_neg,Finset.sum_neg_distrib,Left.nonneg_neg_iff] using h
  · simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum,
      deficitSpectrum_trace (hx _) (hy _) (hz _), mul_zero, Finset.sum_const_zero]
  · intro t ht
    simpa only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum,
      deficitSpectrum_log (hx _) (hy _) (hz _) ht] using hlog t ht

theorem gain_homogeneous {p a x y z : ℝ} (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    gain p (a*x) (a*y) (a*z) = a^p * gain p x y z := by
  have hs : Real.sqrt ((a*x+a*y+a*z)^2-4*(a*y)*(a*z)) =
      a * Real.sqrt ((x+y+z)^2-4*y*z) := by
    rw [show (a*x+a*y+a*z)^2-4*(a*y)*(a*z) = a^2*((x+y+z)^2-4*y*z) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have hp : blockLambdaPlus (a*x) (a*y) (a*z) = a * blockLambdaPlus x y z := by
    dsimp [blockLambdaPlus]; rw [hs]; ring
  have hm : blockLambdaMinus (a*x) (a*y) (a*z) = a * blockLambdaMinus x y z := by
    dsimp [blockLambdaMinus]; rw [hs]; ring
  simp only [gain,hp,hm,Real.mul_rpow ha hx,Real.mul_rpow ha hy,Real.mul_rpow ha hz,
    Real.mul_rpow ha (blockLambda_properties hx hy hz).1,
    Real.mul_rpow ha (blockLambda_properties hx hy hz).2.1]
  ring

theorem gain_concave {s : ℝ} (hs : 1 < s) (hs' : s < 2) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (fun p ↦ gain s 1 p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
       add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩
  intro p hp q hq a b ha hb hab
  have hy : ∀ i : Fin 3, 0 ≤ (![p.1,q.1,a*p.1+b*q.1] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp
    · exact hp.1
    · exact hq.1
    · exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)
  have hz : ∀ i : Fin 3, 0 ≤ (![p.2,q.2,a*p.2+b*q.2] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp
    · exact hp.2
    · exact hq.2
    · exact add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)
  have h := gain_weighted_le_of_log_le hs hs' ![a,b,-1] (fun _ : Fin 3 ↦ 1)
    ![p.1,q.1,a*p.1+b*q.1] ![p.2,q.2,a*p.2+b*q.2] (by intro i; positivity) hy hz
    (by
      intro t ht
      have h := (concaveOn_deficitLog_one ht).2 hp hq ha hb hab
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one, neg_one_mul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
      linarith)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, neg_one_mul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
  linarith


theorem gain_mono {p : ℝ} (hp : 1 < p) (hp' : p < 2) {x y z y' z' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyy : y ≤ y') (hzz : z ≤ z') : gain p x y z ≤ gain p x y' z' := by
  have h := gain_weighted_le_of_log_le hp hp' ![1,-1] (fun _ : Fin 2 ↦ x)
    ![y,y'] ![z,z'] (fun _ ↦ hx)
    (by intro i; fin_cases i <;> simp; exact hy; exact hy.trans hyy)
    (by intro i; fin_cases i <;> simp; exact hz; exact hz.trans hzz)
    (by
      intro t ht
      have h := deficitLog_mono hx hy hz hyy hzz ht
      simpa [Fin.sum_univ_succ] using sub_nonpos.mpr h)
  simpa [Fin.sum_univ_succ, sub_nonpos] using h

theorem gain_zero {p : ℝ} (hp : 1 < p) (hp' : p < 2) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    gain p 0 y z = 0 := by
  have h (c : ℝ) : c * gain p 0 y z ≤ 0 := by
    have h := gain_weighted_le_of_log_le hp hp' (fun _ : Fin 1 ↦ c) (fun _ ↦ 0)
      (fun _ ↦ y) (fun _ ↦ z) (fun _ ↦ le_rfl) (fun _ ↦ hy) (fun _ ↦ hz)
      (by intro t ht; simp [deficitLog])
    simpa using h
  have hp := h 1
  have hm := h (-1)
  linarith


theorem tracePower_gain_le {p : ℝ} (hp : 1 < p) (hp' : p < 2) {ι : Type*} {κ : Type*} {μ : Type*} {ν : Type*} {τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {C : Matrix μ μ ℂ} {D : Matrix ν ν ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) (hD : D.PosSemidef)
    (x y z : τ → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (htrace : A.trace.re+B.trace.re+C.trace.re-D.trace.re = 0)
    (hlog : ∀ r : ℝ, 0 < r → logDetShift r A+logDetShift r B+logDetShift r C-logDetShift r D ≤
      ∑ i, deficitLog (x i) (y i) (z i) r⁻¹) :
    trPower p D-trPower p A-trPower p B-trPower p C ≤ ∑ i, gain p (x i) (y i) (z i) := by
  classical
  have hh := moment_nonneg_of_log_nonpos hp hp'
    (Sum.elim (Sum.elim (fun _ : ι ↦ (1 : ℝ))
      (Sum.elim (fun _ : κ ↦ (1 : ℝ)) (Sum.elim (fun _ : μ ↦ (1 : ℝ)) (fun _ : ν ↦ (-1 : ℝ)))))
      (fun i : τ × Fin 5 ↦ -deficitSigns i.2))
    (Sum.elim (Sum.elim hA.isHermitian.eigenvalues
      (Sum.elim hB.isHermitian.eigenvalues (Sum.elim hC.isHermitian.eigenvalues hD.isHermitian.eigenvalues)))
      (fun i : τ × Fin 5 ↦ deficitSpectrum (x i.1) (y i.1) (z i.1) i.2)) ?_ ?_ ?_
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      one_mul, neg_mul, Finset.sum_neg_distrib,
      ← trPower_eq_sum_eigenvalues p hA, ← trPower_eq_sum_eigenvalues p hB,
      ← trPower_eq_sum_eigenvalues p hC, ← trPower_eq_sum_eigenvalues p hD, gain_spectrum, Finset.sum_neg_distrib, neg_neg] at hh
    linarith
  · intro i
    rcases i with i | i
    · rcases i with i | i
      · exact hA.eigenvalues_nonneg i
      · rcases i with i | i
        · exact hB.eigenvalues_nonneg i
        · rcases i with i | i
          · exact hC.eigenvalues_nonneg i
          · exact hD.eigenvalues_nonneg i
    · exact deficitSpectrum_nonneg (hx i.1) (hy i.1) (hz i.1) i.2
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      one_mul, neg_mul, Finset.sum_neg_distrib,
      ← trace_re_eq_sum_eigenvalues hA, ← trace_re_eq_sum_eigenvalues hB, ← trace_re_eq_sum_eigenvalues hC, ← trace_re_eq_sum_eigenvalues hD,
      deficitSpectrum_trace (hx _) (hy _) (hz _), Finset.sum_const_zero, neg_zero, add_zero]
    linarith
  · intro t ht'
    have h := hlog t⁻¹ (inv_pos.mpr ht')
    simp only [inv_inv] at h
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      one_mul, neg_mul, Finset.sum_neg_distrib,
      deficitSpectrum_log (hx _) (hy _) (hz _) ht', ← logDetShift_inv_eq_sum hA ht', ← logDetShift_inv_eq_sum hB ht', ← logDetShift_inv_eq_sum hC ht', ← logDetShift_inv_eq_sum hD ht']
    linarith

theorem diagonal_gain_bound {ι μ ν : Type*} [Fintype ι] [Fintype μ] [Fintype ν]
    [DecidableEq ι] [DecidableEq μ] [DecidableEq ν] {p : ℝ}
    (hp : 1 < p) (hp' : p < 2) (s : ι → ℝ) (B : Matrix ι μ ℂ) (C : Matrix ν ι ℂ) :
    let A := Matrix.diagonal (fun i ↦ (s i : ℂ))
    trPower p (gram (zeroBlock A B C)) - trPower p (gram A) - trPower p (gram B) - trPower p (gram C) ≤
      ∑ i, gain p ((s i)^2) ((gram B i i).re) (((Cᴴ*C) i i).re) := by
  dsimp only
  let A := Matrix.diagonal (fun i ↦ (s i : ℂ))
  have hx (i : ι) : 0 ≤ (s i)^2 := sq_nonneg _
  have hy (i : ι) : 0 ≤ (gram B i i).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_self_mul_conjTranspose B).diag_nonneg (i := i))).1
  have hz (i : ι) : 0 ≤ ((Cᴴ*C) i i).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_conjTranspose_mul_self C).diag_nonneg (i := i))).1
  exact tracePower_gain_le hp hp' (Matrix.posSemidef_self_mul_conjTranspose A)
    (Matrix.posSemidef_self_mul_conjTranspose B) (Matrix.posSemidef_self_mul_conjTranspose C)
    (Matrix.posSemidef_self_mul_conjTranspose (zeroBlock A B C))
    (fun i ↦ (s i)^2) (fun i ↦ (gram B i i).re) (fun i ↦ ((Cᴴ*C) i i).re) hx hy hz
    (by change mass A+mass B+mass C-mass (zeroBlock A B C) = 0; rw [mass_zeroBlock]; ring)
    (fun r hr ↦ zeroBlock_diagonal_log_bound s B C hr)

end Renyi.FangPinching
