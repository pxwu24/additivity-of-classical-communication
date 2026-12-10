import Renyi.PureOutput
import Renyi.PositiveAntinorm
import Renyi.ScalarTriangle

/-! Determinant comparisons for normalized qubit Gram matrices in the general
Rényi-order triangular reduction. The determinant certificate comes from the
original channel output and need not be recomputed after a change of basis. -/
namespace Renyi.GeneralQubit
open Matrix RenyiChannels RenyiAntinorm Renyi.PureOutput
open scoped Matrix ComplexOrder BigOperators

abbrev Qubit : Basis where
  ι := Fin 2
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private theorem state_trPower (p : ℝ) (σ : SpectralState Qubit) :
    trPower p σ.matrix = RenyiBounds.moment p σ.w := by
  rw [trPower_eq_sum_eigenvalues _ σ.matrix_positive]
  exact (state_moment_eq_spectral σ p).symm

private theorem state_entropy_order (ρ σ : SpectralState Qubit) {p : ℝ} (hp : 0 < p)
    (hp' : p ≠ 1) (hd : ρ.matrix.det.re ≤ σ.matrix.det.re) :
    RenyiBounds.entropy p ρ.w ≤ RenyiBounds.entropy p σ.w := by
  have h := (RenyiBounds.matrix_entropy_le_iff_det_le ρ.matrix_positive σ.matrix_positive
    ρ.matrix_trace σ.matrix_trace hp hp').mpr hd
  change RenyiBounds.fromMoment p (RenyiBounds.moment p ρ.w) ≤
    RenyiBounds.fromMoment p (RenyiBounds.moment p σ.w)
  rw [state_moment_eq_spectral ρ, state_moment_eq_spectral σ]
  exact h

private theorem moment_order_below {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ρ σ : SpectralState Qubit) (hd : ρ.matrix.det.re ≤ σ.matrix.det.re) :
    RenyiBounds.moment p ρ.w ≤ RenyiBounds.moment p σ.w := by
  have he := state_entropy_order ρ σ hp hp'.ne hd
  unfold RenyiBounds.entropy RenyiBounds.fromMoment at he
  have hlog := (div_le_div_iff_of_pos_right (show 0 < Real.log 2 from Real.log_pos (by norm_num))).mp he
  have hlog' := (div_le_div_iff_of_pos_right (sub_pos.mpr hp')).mp hlog
  exact (Real.log_le_log_iff (RenyiBounds.moment_pos ρ.nonneg ρ.total)
    (RenyiBounds.moment_pos σ.nonneg σ.total)).mp hlog'

private theorem moment_order_above {p : ℝ} (hp : 1 < p)
    (ρ σ : SpectralState Qubit) (hd : ρ.matrix.det.re ≤ σ.matrix.det.re) :
    RenyiBounds.moment p σ.w ≤ RenyiBounds.moment p ρ.w := by
  have he := state_entropy_order ρ σ (zero_lt_one.trans hp) hp.ne' hd
  unfold RenyiBounds.entropy RenyiBounds.fromMoment at he
  have hlog := (div_le_div_iff_of_pos_right (show 0 < Real.log 2 from Real.log_pos (by norm_num))).mp he
  have hlog' := (div_le_div_right_of_neg (sub_neg.mpr hp)).mp hlog
  exact (Real.log_le_log_iff (RenyiBounds.moment_pos σ.nonneg σ.total)
    (RenyiBounds.moment_pos ρ.nonneg ρ.total)).mp hlog'

/-- For a realized output with determinant at most that of the scalar Gram,
the Gram's moment is above the channel minimum below order one. -/
theorem first_channel_trPower_lower {I : Basis} (C : Channel I Qubit)
    (ρ : SpectralState I) (σ : SpectralState Qubit) (hout : C.apply ρ.matrix = σ.matrix)
    (D : Mat) (htrace : (D*Dᴴ).trace = 1) (hdet : σ.matrix.det.re ≤ (D*Dᴴ).det.re)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) : minMoment p C ≤ trPower p (D*Dᴴ) := by
  obtain ⟨τ,hτ⟩ := SpectralState.exists_of_density (I := Qubit) _ (posSemidef_self_mul_conjTranspose D) htrace
  rw [← hτ, state_trPower]
  apply le_trans _ (moment_order_below hp hp' σ τ (by simpa [hτ] using hdet))
  apply csInf_le (s := {m | AttainsMoment p C m})
  · refine ⟨1, ?_⟩
    rintro m ⟨_,ω,_,rfl⟩
    exact ω.one_le_moment hp'.le
  · exact ⟨ρ,σ,hout,rfl⟩

/-- Above order one the same determinant certificate gives an upper bound by
the maximal output power sum. -/
theorem first_channel_trPower_upper {I : Basis} (C : Channel I Qubit)
    (ρ : SpectralState I) (σ : SpectralState Qubit) (hout : C.apply ρ.matrix = σ.matrix)
    (D : Mat) (htrace : (D*Dᴴ).trace = 1) (hdet : σ.matrix.det.re ≤ (D*Dᴴ).det.re)
    {p : ℝ} (hp : 1 < p) : trPower p (D*Dᴴ) ≤ maxMoment p C := by
  obtain ⟨τ,hτ⟩ := SpectralState.exists_of_density (I := Qubit) _ (posSemidef_self_mul_conjTranspose D) htrace
  rw [← hτ, state_trPower]
  apply (moment_order_above hp σ τ (by simpa [hτ] using hdet)).trans
  apply le_csSup (s := {m | AttainsMoment p C m})
  · refine ⟨1, ?_⟩
    rintro m ⟨_,ω,_,rfl⟩
    rw [← ω.total]
    exact Finset.sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (ω.nonneg i)
      ((Finset.single_le_sum (f := ω.w) (fun j _ => ω.nonneg j) (Finset.mem_univ i)).trans_eq ω.total) hp.le
  · exact ⟨ρ,σ,hout,rfl⟩

theorem two_outputs_trPower_lower {I : Basis} (C : Channel I Qubit)
    (ρ₀ ρ₁ : SpectralState I) (σ₀ σ₁ : SpectralState Qubit)
    (h₀ : C.apply ρ₀.matrix = σ₀.matrix) (h₁ : C.apply ρ₁.matrix = σ₁.matrix)
    (D : Mat) (htrace : (D*Dᴴ).trace = 1)
    (hd : min σ₀.matrix.det.re σ₁.matrix.det.re ≤ (D*Dᴴ).det.re)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) : minMoment p C ≤ trPower p (D*Dᴴ) := by
  rcases min_le_iff.mp hd with h | h
  · exact first_channel_trPower_lower C ρ₀ σ₀ h₀ D htrace h hp hp'
  · exact first_channel_trPower_lower C ρ₁ σ₁ h₁ D htrace h hp hp'

theorem two_outputs_trPower_upper {I : Basis} (C : Channel I Qubit)
    (ρ₀ ρ₁ : SpectralState I) (σ₀ σ₁ : SpectralState Qubit)
    (h₀ : C.apply ρ₀.matrix = σ₀.matrix) (h₁ : C.apply ρ₁.matrix = σ₁.matrix)
    (D : Mat) (htrace : (D*Dᴴ).trace = 1)
    (hd : min σ₀.matrix.det.re σ₁.matrix.det.re ≤ (D*Dᴴ).det.re)
    {p : ℝ} (hp : 1 < p) : trPower p (D*Dᴴ) ≤ maxMoment p C := by
  rcases min_le_iff.mp hd with h | h
  · exact first_channel_trPower_upper C ρ₀ σ₀ h₀ D htrace h hp
  · exact first_channel_trPower_upper C ρ₁ σ₁ h₁ D htrace h hp

theorem gram_det_re (T : Mat) : (T*Tᴴ).det.re = ‖T.det‖^2 := by
  rw [det_mul, det_conjTranspose]
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]

private theorem gram_realized {I : Basis} (C : Channel I Qubit) (ρ : SpectralState I)
    (T : Mat) (h : C.apply ρ.matrix = T*Tᴴ) :
    ∃ σ : SpectralState Qubit, C.apply ρ.matrix = σ.matrix ∧ σ.matrix.det.re = ‖T.det‖^2 := by
  obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I := Qubit) (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  exact ⟨σ, hσ.symm, by rw [hσ, h, gram_det_re]⟩

/-- A normalized scalar Gram is compared against the smaller determinant
of two square factors of channel outputs. The scalar Gram itself need not
be an output of the channel. -/
theorem coefficientPair_trPower_lower {I : Basis} (C : Channel I Qubit)
    (ρ₀ ρ₁ : SpectralState I) (T S : Mat)
    (h₀ : C.apply ρ₀.matrix = T*Tᴴ) (h₁ : C.apply ρ₁.matrix = S*Sᴴ)
    (D : Mat) (htrace : (D*Dᴴ).trace = 1)
    (hd : min (‖T.det‖^2) (‖S.det‖^2) ≤ (D*Dᴴ).det.re)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) : minMoment p C ≤ trPower p (D*Dᴴ) := by
  obtain ⟨σ₀, hσ₀, d₀⟩ := gram_realized C ρ₀ T h₀
  obtain ⟨σ₁, hσ₁, d₁⟩ := gram_realized C ρ₁ S h₁
  exact two_outputs_trPower_lower C ρ₀ ρ₁ σ₀ σ₁ hσ₀ hσ₁ D htrace (by rwa [d₀, d₁]) hp hp'

theorem coefficientPair_trPower_upper {I : Basis} (C : Channel I Qubit)
    (ρ₀ ρ₁ : SpectralState I) (T S : Mat)
    (h₀ : C.apply ρ₀.matrix = T*Tᴴ) (h₁ : C.apply ρ₁.matrix = S*Sᴴ)
    (D : Mat) (htrace : (D*Dᴴ).trace = 1)
    (hd : min (‖T.det‖^2) (‖S.det‖^2) ≤ (D*Dᴴ).det.re)
    {p : ℝ} (hp : 1 < p) : trPower p (D*Dᴴ) ≤ maxMoment p C := by
  obtain ⟨σ₀, hσ₀, d₀⟩ := gram_realized C ρ₀ T h₀
  obtain ⟨σ₁, hσ₁, d₁⟩ := gram_realized C ρ₁ S h₁
  exact two_outputs_trPower_upper C ρ₀ ρ₁ σ₀ σ₁ hσ₀ hσ₁ D htrace (by rwa [d₀, d₁]) hp

/-- The scalar triangle identities allow callers to use the branch masses
and the product of the two exterior norms directly. -/
theorem triangle_gram_invariants (x y z : ℝ) :
    let D := Renyi.ScalarTriangle.triangle x y z
    (D*Dᴴ).trace = ((x^2+y^2+z^2 : ℝ) : ℂ) ∧ (D*Dᴴ).det.re = (x*z)^2 := by
  dsimp only
  constructor
  · rw [Matrix.trace_mul_comm]
    simp [Renyi.ScalarTriangle.triangle, trace_fin_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, pow_two]
  · rw [det_mul, det_conjTranspose]
    simp [Renyi.ScalarTriangle.triangle, det_fin_two_of, Complex.mul_re, pow_two]

end Renyi.GeneralQubit
