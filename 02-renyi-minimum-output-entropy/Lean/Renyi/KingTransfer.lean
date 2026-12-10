import Renyi.FangIntegral
import Renyi.AudenaertScalar
import OAI.InformationTheory.AmplitudeDamping.LogDetEntropy

/-! Spectral transfer of a pointwise determinant comparison for a positive
two-by-two block matrix to a fractional trace-power comparison. -/
noncomputable section
namespace Renyi.KingTransfer
open Matrix RenyiAntinorm Renyi.AudenaertScalar OAI.GAD
open scoped ComplexOrder BigOperators Matrix MatrixOrder

theorem two_spectrum_moment {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ}
    (hp : 1 < p) (hp' : p < 2) (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (ht : ∑ i, x i = ∑ j, y j)
    (hlog : ∀ t : ℝ, 0 < t → ∑ i, Real.log (1 + x i/t) ≤ ∑ j, Real.log (1+y j/t)) :
    ∑ j, (y j)^p ≤ ∑ i, (x i)^p := by
  let c : ι ⊕ κ → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let v : ι ⊕ κ → ℝ := Sum.elim x y
  have h := FangIntegral.moment_nonneg_of_log_nonpos hp hp' c v
    (fun | .inl i => hx i | .inr j => hy j)
    (by simpa [c,v,Fintype.sum_sum_type,sub_eq_add_neg] using sub_eq_zero.mpr ht)
    (fun t h => by simpa [c,v,Fintype.sum_sum_type,sub_eq_add_neg] using sub_nonpos.mpr (hlog t h))
  simpa [c,v,Fintype.sum_sum_type,← sub_eq_add_neg] using h

private theorem trace_real_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∑ i, hA.isHermitian.eigenvalues i = A.trace.re := by
  simpa using (congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues).symm

theorem diagonal_power_gap_of_log_gap {d : Type*} [Fintype d] [DecidableEq d]
    {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (A C : Matrix d d ℂ) (W : Matrix (d ⊕ d) (d ⊕ d) ℂ)
    (a b c : d → ℝ) (hA : A.PosSemidef) (hC : C.PosSemidef) (hW : W.PosSemidef)
    (hK : ∀ i, (symm (a i) (b i) (c i)).PosSemidef)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (htr : W.trace.re = A.trace.re + C.trace.re)
    (hlog : ∀ r : ℝ, 0 < r → logDetShift r W - logDetShift r A - logDetShift r C ≤
      ∑ i, (logDetShift r (symm (a i) (b i) (c i)) -
        Real.log (1+r*a i) - Real.log (1+r*c i))) :
    (∑ i, (trPower p (symm (a i) (b i) (c i)) - (a i)^p - (c i)^p)) ≤
      trPower p W - trPower p A - trPower p C := by
  let X : (d ⊕ d) ⊕ (d ⊕ d) → ℝ := Sum.elim hW.isHermitian.eigenvalues (Sum.elim a c)
  let Y : (d ⊕ d) ⊕ (d × Fin 2) → ℝ := Sum.elim
    (Sum.elim hA.isHermitian.eigenvalues hC.isHermitian.eigenvalues)
    (fun ij => (hK ij.1).isHermitian.eigenvalues ij.2)
  have hx : ∀ i, 0 ≤ X i := by
    rintro (i | (i | i))
    · exact hW.eigenvalues_nonneg i
    · exact ha i
    · exact hc i
  have hy : ∀ i, 0 ≤ Y i := by
    rintro ((i|i)|⟨i,j⟩)
    · exact hA.eigenvalues_nonneg i
    · exact hC.eigenvalues_nonneg i
    · exact (hK i).eigenvalues_nonneg j
  have htK (i : d) : ∑ j, (hK i).isHermitian.eigenvalues j = a i + c i := by
    rw [trace_real_spectrum (hK i)]
    simp [Renyi.AudenaertScalar.symm,trace_fin_two]
  have sumx (f : ℝ → ℝ) : (∑ i, f (X i)) =
      (∑ i, f (hW.isHermitian.eigenvalues i)) + ((∑ i, f (a i))+(∑ i, f (c i))) := by
    simp only [X,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  have sumy (f : ℝ → ℝ) : (∑ i, f (Y i)) =
      ((∑ i, f (hA.isHermitian.eigenvalues i)) + (∑ i, f (hC.isHermitian.eigenvalues i))) +
      (∑ i, ∑ j, f ((hK i).isHermitian.eigenvalues j)) := by
    simp only [Y,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr]
  have ht : ∑ i, X i = ∑ j, Y j := by
    have hxi := sumx id
    have hyi := sumy id
    simp only [id_eq] at hxi hyi
    rw [hxi,hyi]
    rw [trace_real_spectrum hW,trace_real_spectrum hA,trace_real_spectrum hC,htr]
    simp only [htK,Finset.sum_add_distrib]
  have hh := two_spectrum_moment hp hp' X Y hx hy ht (fun t ht => by
    have h := hlog t⁻¹ (inv_pos.mpr ht)
    simp only [logDetShift_eq_sum hW (inv_pos.mpr ht).le,logDetShift_eq_sum hA (inv_pos.mpr ht).le,
      logDetShift_eq_sum hC (inv_pos.mpr ht).le,logDetShift_eq_sum (hK _) (inv_pos.mpr ht).le,
      Finset.sum_sub_distrib,← div_eq_inv_mul] at h
    rw [sumx (fun z => Real.log (1+z/t)),sumy (fun z => Real.log (1+z/t))]
    linarith)
  rw [sumy (fun z => z^p),sumx (fun z => z^p)] at hh
  simp only [trPower_eq_sum_eigenvalues _ hW,trPower_eq_sum_eigenvalues _ hA,
    trPower_eq_sum_eigenvalues _ hC,trPower_eq_sum_eigenvalues _ (hK _),Finset.sum_sub_distrib]
  linarith

end Renyi.KingTransfer
