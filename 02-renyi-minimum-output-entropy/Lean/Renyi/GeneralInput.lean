import Renyi.HalfInput
import Renyi.InfinityEndpoint

/-! Optimization over all joint densities from the Gram inequalities on Schmidt
coordinates, on either side of order one. -/

namespace Renyi.GeneralInput
open Matrix RenyiChannels Renyi.PureOutput Renyi.HalfOrder Renyi.HalfInput RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder BigOperators
noncomputable section

/-- The matrix inequality needed on normalized Schmidt data at an order below one. -/
def SchmidtLower {O J B : Basis} (p : ℝ) (C : Channel Qubit O) (D : Channel J B) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ),
    Y * Yᴴ = diagonal (fun i => (w i : ℂ)) → (∀ i, 0 ≤ w i) → (∑ i,w i) = 1 →
    minMoment p C * minMoment p D ≤ trPower p (schmidtGram C D U Y)

/-- The matrix inequality needed on normalized Schmidt data at an order above one. -/
def SchmidtUpper {O J B : Basis} (p : ℝ) (C : Channel Qubit O) (D : Channel J B) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ),
    Y * Yᴴ = diagonal (fun i => (w i : ℂ)) → (∀ i, 0 ≤ w i) → (∑ i,w i) = 1 →
    trPower p (schmidtGram C D U Y) ≤ maxMoment p C * maxMoment p D

theorem state_moment_eq_trPower {O : Basis} (p : ℝ) (σ : SpectralState O) :
    RenyiBounds.moment p σ.w = trPower p σ.matrix := by
  rw [trPower_eq_sum_eigenvalues _ σ.matrix_positive]
  exact state_moment_eq_spectral σ p

private theorem moment_nonempty {I O : Basis} (p : ℝ) (C : Channel I O) :
    {x | AttainsMoment p C x}.Nonempty := by
  classical
  let j : I.ι := Classical.choice I.nonempty
  let ρ : SpectralState I := {
    U := 1
    unitary := by simp
    w := fun i => if i = j then 1 else 0
    nonneg := by intro i; split <;> norm_num
    total := by simp }
  obtain ⟨σ,he⟩ := SpectralState.exists_of_density (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  exact ⟨_,ρ,σ,he.symm,rfl⟩

private theorem positive_of_attained {I O : Basis} {p a : ℝ} {C : Channel I O}
    (ha : AttainsMoment p C a) : 0 < a := by
  obtain ⟨_,σ,_,rfl⟩ := ha
  exact RenyiBounds.moment_pos σ.nonneg σ.total

private theorem upper_bdd {I O : Basis} {p : ℝ} (hp : 1 ≤ p) (C : Channel I O) :
    BddAbove {x | AttainsMoment p C x} := by
  refine ⟨1,?_⟩
  rintro x ⟨_,σ,_,rfl⟩
  rw [← σ.total]
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (σ.nonneg i)
    ((Finset.single_le_sum (f := σ.w) (fun j _ => σ.nonneg j) (Finset.mem_univ i)).trans_eq σ.total) hp

/-- A genuine tensor-product input attains the product of the two factor moments. -/
theorem attainable_product {I O J B : Basis} {p a b : ℝ} {C : Channel I O} {D : Channel J B}
    (ha : AttainsMoment p C a) (hb : AttainsMoment p D b) : AttainsMoment p (C.tensor D) (a*b) := by
  obtain ⟨ρ,σ,he,rfl⟩ := ha
  obtain ⟨τ,ω,hf,rfl⟩ := hb
  refine ⟨ρ.tensor τ,σ.tensor ω,?_,?_⟩
  · rw [SpectralState.tensor_matrix,Channel.tensor_apply,he,hf,SpectralState.tensor_matrix]
  · exact RenyiBounds.moment_prod p σ.nonneg ω.nonneg

/-- The physical product-input lower bound on the maximum output moment. -/
theorem maxMoment_tensor_ge_product {I O J B : Basis} {p : ℝ} (hp : 1 < p)
    (C : Channel I O) (D : Channel J B) :
    maxMoment p C * maxMoment p D ≤ maxMoment p (C.tensor D) := by
  apply (le_div_iff₀ (maxMoment_pos hp D)).mp
  apply csSup_le (moment_nonempty p C)
  intro a ha
  apply (le_div_iff₀ (maxMoment_pos hp D)).mpr
  apply (le_div_iff₀' (positive_of_attained ha)).mp
  apply csSup_le (moment_nonempty p D)
  intro b hb
  apply (le_div_iff₀' (positive_of_attained ha)).mpr
  exact le_csSup (upper_bdd hp.le _) (attainable_product ha hb)

/-- The physical product-input upper bound on the minimum output moment. -/
theorem minMoment_tensor_le_product {I O J B : Basis} {p : ℝ} (hp : p < 1)
    (C : Channel I O) (D : Channel J B) :
    minMoment p (C.tensor D) ≤ minMoment p C * minMoment p D := by
  have h := minEntropy_tensor_le hp C D
  have hC := lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp C)
  have hD := lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp D)
  have hT := lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp (C.tensor D))
  rw [minEntropy_eq_log_minMoment hp _,minEntropy_eq_log_minMoment hp C,minEntropy_eq_log_minMoment hp D,
    ← add_div,← Real.log_mul hC.ne' hD.ne'] at h
  exact (Real.log_le_log_iff hT (mul_pos hC hD)).mp
    ((div_le_div_iff_of_pos_right (mul_pos (sub_pos.mpr hp) (Real.log_pos (by norm_num)))).mp h)

/-- Concavity lifts the lower Schmidt bound to the minimum over all densities. -/
theorem minMoment_eq_of_schmidt_lower {O J B : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel Qubit O) (D : Channel J B) (lower : SchmidtLower p C D) :
    minMoment p (C.tensor D) = minMoment p C * minMoment p D := by
  apply le_antisymm (minMoment_tensor_le_product hp' C D)
  apply le_csInf (moment_nonempty p _)
  rintro s ⟨ρ,σ,hout,rfl⟩
  apply moment_lower_of_pure hp.le hp'.le (C.tensor D) _ ρ σ hout
  intro ξ τ hξ he
  obtain ⟨U,Y,w,hY,hw,hs,hG⟩ := pure_input_schmidt_gram C D ξ hξ
  rw [state_moment_eq_trPower,← he,hG]
  exact lower U Y w hY hw hs

/-- Every constant bounding the power sum on all normalized Schmidt Grams
also bounds the joint maximum over arbitrary mixed inputs. -/
theorem maxMoment_le_of_schmidt_bound {O J B : Basis} {p : ℝ} (hp : 1 < p)
    (C : Channel Qubit O) (D : Channel J B) (K : ℝ)
    (h : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) J.ι ℂ) (w : Fin 2 → ℝ),
      Y * Yᴴ = diagonal (fun i => (w i : ℂ)) → (∀ i, 0 ≤ w i) → (∑ i,w i) = 1 →
      trPower p (schmidtGram C D U Y) ≤ K) :
    maxMoment p (C.tensor D) ≤ K := by
  apply csSup_le (moment_nonempty p _)
  rintro s ⟨ρ,σ,hout,rfl⟩
  apply moment_upper_of_pure hp.le (C.tensor D) _ ρ σ hout
  intro ξ τ hξ he
  obtain ⟨U,Y,w,hY,hw,hs,hG⟩ := pure_input_schmidt_gram C D ξ hξ
  rw [state_moment_eq_trPower,← he,hG]
  exact h U Y w hY hw hs

/-- Convexity lifts the upper Schmidt bound to the maximum over all densities. -/
theorem maxMoment_eq_of_schmidt_upper {O J B : Basis} {p : ℝ} (hp : 1 < p)
    (C : Channel Qubit O) (D : Channel J B) (upper : SchmidtUpper p C D) :
    maxMoment p (C.tensor D) = maxMoment p C * maxMoment p D :=
  le_antisymm (maxMoment_le_of_schmidt_bound hp C D _ upper) (maxMoment_tensor_ge_product hp C D)

theorem additive_of_schmidt_lower {O J B : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel Qubit O) (D : Channel J B) (lower : SchmidtLower p C D) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D :=
  (tensor_additive_iff_moment_multiplicative hp' C D).mpr
    (minMoment_eq_of_schmidt_lower hp hp' C D lower)

theorem additive_of_schmidt_upper {O J B : Basis} {p : ℝ} (hp : 1 < p)
    (C : Channel Qubit O) (D : Channel J B) (upper : SchmidtUpper p C D) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  have hm := maxMoment_eq_of_schmidt_upper hp C D upper
  rw [minEntropy_eq_log_maxMoment hp _,minEntropy_eq_log_maxMoment hp C,minEntropy_eq_log_maxMoment hp D,
    hm,Real.log_mul (maxMoment_pos hp C).ne' (maxMoment_pos hp D).ne',add_div]

/-- The upper Gram bounds along the single sequence of integer orders suffice
for additivity of the order-infinity minimum. -/
theorem infinity_additive_of_schmidt_upper {O J B : Basis} (C : Channel Qubit O) (D : Channel J B)
    (upper : ∀ n : ℕ, SchmidtUpper ((n : ℝ)+2) C D) :
    InfinityEndpoint.minimum (C.tensor D) = InfinityEndpoint.minimum C + InfinityEndpoint.minimum D := by
  apply InfinityEndpoint.additive_at_infinity_of_integer_orders
  intro n
  exact additive_of_schmidt_upper (by linarith [Nat.cast_nonneg (α := ℝ) n]) C D (upper n)

end
end Renyi.GeneralInput
