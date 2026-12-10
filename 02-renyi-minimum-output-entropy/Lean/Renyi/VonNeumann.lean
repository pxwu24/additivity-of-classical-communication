import QubitAdditivity.RotationInvariant
import QubitAdditivity.TC4Result

/-!
# Strong additivity of minimum output von Neumann entropy

Entropy is measured in bits. The lower bound uses the qubit normal form's
finite-ensemble entropy bound before it is specialized to Holevo information.
The opposite inequality follows by evaluating on products of input states.
-/

noncomputable section

open QubitAdditivity
open scoped MatrixMap BigOperators

namespace Renyi.VonNeumann

variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Entropy in bits of the actual output density matrix. -/
def outputVonNeumannBits (Φ : CPTPMap A B) (ρ : MState A) : ℝ :=
  Sᵥₙ (Φ ρ) / Real.log 2

/-- The infimum over all input density matrices. -/
def minimumOutputVonNeumannBits (Φ : CPTPMap A B) : ℝ :=
  sInf (Set.range (outputVonNeumannBits Φ))

private theorem minimum_le_output (Φ : CPTPMap A B) (ρ : MState A) :
    minimumOutputVonNeumannBits Φ ≤ outputVonNeumannBits Φ ρ := by
  apply csInf_le _ (Set.mem_range_self ρ)
  refine ⟨0, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact div_nonneg (Sᵥₙ_nonneg _) (Real.log_nonneg (by norm_num))

private theorem le_minimum [Nonempty A] (Φ : CPTPMap A B) (v : ℝ)
    (h : ∀ ρ, v ≤ outputVonNeumannBits Φ ρ) : v ≤ minimumOutputVonNeumannBits Φ := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨ρ, rfl⟩
  exact h ρ

/-- The defining infimum is attained on the compact set of input states. -/
theorem exists_minimumOutputVonNeumannBits [Nonempty A] (Φ : CPTPMap A B) :
    ∃ ρ : MState A, outputVonNeumannBits Φ ρ = minimumOutputVonNeumannBits Φ := by
  have hΦ : Continuous (fun ρ : MState A => Φ ρ) := map_continuous Φ.toPTPMap
  have hc : Continuous (outputVonNeumannBits Φ) :=
    (Sᵥₙ_continuous.comp hΦ).div_const _
  obtain ⟨ρ, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  exact ⟨ρ, le_antisymm (le_minimum Φ _ (fun σ => isMinOn_iff.mp hmin σ (Set.mem_univ σ)))
    (minimum_le_output Φ ρ)⟩

private theorem minimum_le_ensemble {ι : Type*} [Fintype ι]
    (Φ : CPTPMap A B) (E : MEnsemble A ι) :
    minimumOutputVonNeumannBits Φ ≤ avgOutputEntropy Φ E / Real.log 2 := by
  calc
    minimumOutputVonNeumannBits Φ
        = ∑ i, (E.distr i : ℝ) * minimumOutputVonNeumannBits Φ := by
          rw [← Finset.sum_mul, ProbDistribution.normalized, one_mul]
    _ ≤ ∑ i, (E.distr i : ℝ) * outputVonNeumannBits Φ (E.states i) := by
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (minimum_le_output _ _) Prob.zero_le_coe
    _ = avgOutputEntropy Φ E / Real.log 2 := by
          unfold avgOutputEntropy outputVonNeumannBits
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm

/-- The actual ensemble lower bound implies additivity of the minimum output entropy. -/
theorem minimumOutputVonNeumannBits_add_of_pureInputBound [Nonempty A] [Nonempty C]
    (Φ : CPTPMap A B) (Ω : CPTPMap C D) (h : PureInputBound Φ Ω) :
    minimumOutputVonNeumannBits (Φ ⊗ᶜᵖ Ω) =
      minimumOutputVonNeumannBits Φ + minimumOutputVonNeumannBits Ω := by
  apply le_antisymm
  · obtain ⟨ρ, hρ⟩ := exists_minimumOutputVonNeumannBits Φ
    obtain ⟨σ, hσ⟩ := exists_minimumOutputVonNeumannBits Ω
    calc
      _ ≤ outputVonNeumannBits (Φ ⊗ᶜᵖ Ω) (ρ ⊗ᴹ σ) := minimum_le_output _ _
      _ = outputVonNeumannBits Φ ρ + outputVonNeumannBits Ω σ := by
        simp only [outputVonNeumannBits, CPTPMap.prod_apply_prod, entropy_prod, add_div]
      _ = _ := by rw [hρ, hσ]
  · apply le_minimum
    intro ρ
    obtain ⟨_, _, E, F, _, _, hs⟩ := mixedInputBound_of_pure Φ Ω h ρ
    calc
      _ ≤ avgOutputEntropy Φ E / Real.log 2 + avgOutputEntropy Ω F / Real.log 2 :=
        add_le_add (minimum_le_ensemble Φ E) (minimum_le_ensemble Ω F)
      _ ≤ outputVonNeumannBits (Φ ⊗ᶜᵖ Ω) ρ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hs (Real.log_nonneg (by norm_num))

private theorem minimum_output_unitary (Φ : CPTPMap A B) (U : Matrix.unitaryGroup B ℂ) :
    minimumOutputVonNeumannBits (CPTPMap.ofUnitary U ∘ₘ Φ) =
      minimumOutputVonNeumannBits Φ := by
  unfold minimumOutputVonNeumannBits
  congr 1
  exact congrArg Set.range (funext fun ρ => by
    simp only [outputVonNeumannBits, CPTPMap.compose_eq, RotationInvariant.entropy_output_unitary])

/-- The order-one result for every qubit-to-qubit CPTP map and every finite-dimensional
partner with nonempty input. No multiplicativity or entropy inequality is assumed. -/
theorem qubit_minimumOutputVonNeumannBits_stronglyAdditive
    {d e : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype e] [DecidableEq e]
    (Φ : CPTPMap (Fin 2) (Fin 2)) (Ω : CPTPMap d e) :
    minimumOutputVonNeumannBits (Φ ⊗ᶜᵖ Ω) =
      minimumOutputVonNeumannBits Φ + minimumOutputVonNeumannBits Ω := by
  obtain ⟨U, N, h, hN⟩ := NormalChannel.exists_normal_channel Φ
  have hadd := minimumOutputVonNeumannBits_add_of_pureInputBound
    (N.toCPTP h) Ω (N.pureInputBound h Ω)
  rwa [hN, RotationInvariant.prod_output_unitary, minimum_output_unitary,
    minimum_output_unitary] at hadd

end Renyi.VonNeumann
