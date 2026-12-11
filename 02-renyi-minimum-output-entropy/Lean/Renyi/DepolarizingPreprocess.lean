import Renyi.ClassicalInput
import Renyi.DepolarizingMinimum

/-! Preprocessing a depolarizing channel preserves its attained minimum when
the preprocessing channel can produce a pure state. -/
noncomputable section
namespace Renyi.DepolarizingPreprocess
open Matrix RenyiChannels Renyi.HalfOrder Renyi.ClassicalInput
open scoped Matrix ComplexOrder Kronecker

private theorem interchange {I O P : Basis} (C : Channel O P) (F : Channel I O)
    (X : Matrix (I.ι × I.ι) (I.ι × I.ι) ℂ) :
    ((C.comp F).tensor (C.comp F)).apply X = ((C.tensor C).comp (F.tensor F)).apply X := by
  rw [matrix_blocks (I:=I) (J:=I) X,apply_sum,apply_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [apply_sum,apply_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Channel.tensor_apply,Channel.comp_apply,Channel.comp_apply,Channel.comp_apply,
    Channel.tensor_apply,Channel.tensor_apply]

private theorem pure_depolarized {l p : ℝ} (hl : -1 ≤ l) (hl' : l ≤ 1)
    (C : Channel Qubit Qubit) (hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C.apply X =
      (l : ℂ) • X + ((((1-l)/2 : ℝ) : ℂ)*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (τ : SpectralState Qubit) (hτ : τ.IsPure) :
    ∃ σ : SpectralState Qubit, C.apply τ.matrix = σ.matrix ∧
      RenyiBounds.moment p σ.w = ((1+l)/2)^p + ((1-l)/2)^p := by
  let b := (1-l)/2
  have hb : 0 ≤ b := by dsimp [b]; linarith
  obtain ⟨j,hj⟩ := hτ
  have hw (i : Fin 2) : 0 ≤ l*τ.w i + b := by
    rw [hj i]
    by_cases hi : i=j
    · simp [hi]; dsimp [b]; linarith
    · simpa [hi] using hb
  let σ : SpectralState Qubit := ⟨τ.U,τ.unitary,fun i => l*τ.w i+b,
    hw,by
      have h := τ.total
      simp only [Fin.sum_univ_two] at h ⊢
      dsimp only [b]
      linear_combination l*h⟩
  refine ⟨σ,?_,?_⟩
  · have diag : diagonal (fun i => (σ.w i : ℂ)) =
        (l : ℂ) • diagonal (fun i => (τ.w i : ℂ)) + (b : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      by_cases hi : i=j
      · subst j; simp [σ, Matrix.smul_apply]
      · simp [σ,hi]
    rw [hc,τ.matrix_trace,mul_one]
    change _ = τ.U * diagonal (fun i => (σ.w i : ℂ)) * τ.Uᴴ
    rw [diag]
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_one,mul_eq_one_comm.mp τ.unitary]
    rfl
  · have hlb : l+b=(1+l)/2 := by dsimp [b]; ring
    fin_cases j <;> simp [σ,RenyiBounds.moment,Fin.sum_univ_two,hj,hlb,b,add_comm]

/-- A depolarizing channel preceded by any finite channel attaining a
pure output has additive two-copy minimum output Rényi entropy. -/
theorem square_after_pure_attaining_preprocessing {I : Basis} {l p : ℝ} (hp : 0<p) (hp' : p < 1)
    (hl : -1 ≤ l) (hl' : l ≤ 1) (C : Channel Qubit Qubit) (F : Channel I Qubit)
    (hf : ∃ (ρ : SpectralState I) (τ : SpectralState Qubit), F.apply ρ.matrix=τ.matrix ∧ τ.IsPure)
    (hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C.apply X =
      (l : ℂ) • X + ((((1-l)/2 : ℝ) : ℂ)*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    minEntropy p ((C.comp F).tensor (C.comp F)) = minEntropy p (C.comp F) + minEntropy p (C.comp F) := by
  have hmin := (DepolarizingChannel.minimum_moments C hp hp' hl hl' hc).1
  have hsq := DepolarizingChannel.square_additivity C hp hp' hl hl' hc
  obtain ⟨ρ,τ,hτ,ht⟩ := hf
  obtain ⟨σ,hσ,hm⟩ := pure_depolarized (p:=p) hl hl' C hc τ ht
  have hf' : (C.comp F).apply ρ.matrix=σ.matrix := by rw [Channel.comp_apply,hτ,hσ]
  have hmon := moment_ge_min hp' (C.comp F) ρ σ hf'
  change minMoment p C = ((1+l)/2)^p + ((1-l)/2)^p at hmin
  rw [hm,←hmin] at hmon
  have he : minEntropy p (C.comp F) = minEntropy p C := by
    apply le_antisymm _ (minEntropy_preprocessing hp' C F)
    rw [minEntropy_eq_log_minMoment hp',minEntropy_eq_log_minMoment hp' C]
    exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le (minMoment_ge_one hp' _)) hmon)
      (mul_nonneg (sub_nonneg.mpr hp'.le) (Real.log_nonneg (by norm_num)))
  apply le_antisymm (minEntropy_tensor_le hp' _ _)
  rw [he,←hsq,minEntropy_congr p (C:=(C.comp F).tensor (C.comp F)) (D:=(C.tensor C).comp (F.tensor F)) (interchange C F)]
  exact minEntropy_preprocessing hp' (C.tensor C) (F.tensor F)

/-- In particular this applies to the explicitly constructed Kraus channel. -/
theorem channel_square_after_preprocessing {I : Basis} {l p : ℝ} (hp : 0<p) (hp' : p<1)
    (hl : 0≤l) (hl' : l≤1) (F : Channel I Qubit)
    (hf : ∃ (ρ : SpectralState I) (τ : SpectralState Qubit), F.apply ρ.matrix=τ.matrix ∧ τ.IsPure) :
    let D := DepolarizingChannel.channel l hl hl'
    minEntropy p ((D.comp F).tensor (D.comp F)) = minEntropy p (D.comp F) + minEntropy p (D.comp F) :=
  square_after_pure_attaining_preprocessing hp hp' (by linarith) hl' _ F hf
    (DepolarizingChannel.channel_apply l hl hl')

end Renyi.DepolarizingPreprocess
