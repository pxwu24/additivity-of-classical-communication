import Renyi.ChannelConsequences
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform convergence to order infinity after minimization over density inputs. -/
noncomputable section
namespace Renyi.InfinityEndpoint
open RenyiChannels Filter
open scoped Topology BigOperators

private def maxIndex {O : Basis} (σ : SpectralState O) : O.ι :=
  (Finset.univ.exists_max_image σ.w Finset.univ_nonempty).choose

private lemma le_maxIndex {O : Basis} (σ : SpectralState O) (i : O.ι) :
    σ.w i ≤ σ.w (maxIndex σ) :=
  (Finset.univ.exists_max_image σ.w Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- Negative base-two logarithm of the largest output eigenvalue. -/
def stateEntropy {O : Basis} (σ : SpectralState O) : ℝ :=
  -Real.log (σ.w (maxIndex σ)) / Real.log 2

private lemma state_nonneg {O : Basis} (σ : SpectralState O) : 0 ≤ stateEntropy σ := by
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply neg_nonneg.mpr
  apply Real.log_nonpos (σ.nonneg _)
  exact (Finset.single_le_sum (f := σ.w) (fun i _ => σ.nonneg i) (Finset.mem_univ _)).trans_eq σ.total

private lemma gap {O : Basis} (σ : SpectralState O) {p : ℝ} (hp : 1 < p) :
    0 ≤ RenyiBounds.entropy p σ.w - stateEntropy σ ∧
    RenyiBounds.entropy p σ.w - stateEntropy σ ≤
      Real.log (Fintype.card O.ι : ℝ) / (p-1) / Real.log 2 :=
  RenyiBounds.infinity_gap hp σ.w σ.nonneg σ.total _ (le_maxIndex σ)

def AttainsInfinity {I O : Basis} (C : Channel I O) (s : ℝ) : Prop :=
  ∃ (ρ : SpectralState I) (σ : SpectralState O), C.apply ρ.matrix = σ.matrix ∧ stateEntropy σ = s

def minimum {I O : Basis} (C : Channel I O) : ℝ := sInf {s | AttainsInfinity C s}

private lemma exists_pair {I O : Basis} (C : Channel I O) :
    ∃ (ρ : SpectralState I) (σ : SpectralState O), C.apply ρ.matrix = σ.matrix := by
  classical
  let i : I.ι := Classical.choice I.nonempty
  let ρ : SpectralState I := {
    U := 1
    unitary := by simp
    w := fun j => if j = i then 1 else 0
    nonneg := fun j => by split <;> norm_num
    total := by simp }
  obtain ⟨σ, hs⟩ := SpectralState.exists_of_density (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  exact ⟨ρ,σ,hs.symm⟩

/-- The dimension-only gap survives optimization, even without selecting an optimizer. -/
theorem minimum_gap {I O : Basis} (C : Channel I O) {p : ℝ} (hp : 1 < p) :
    0 ≤ minEntropy p C - minimum C ∧
    minEntropy p C - minimum C ≤ Real.log (Fintype.card O.ι : ℝ) / (p-1) / Real.log 2 := by
  let K := Real.log (Fintype.card O.ι : ℝ) / (p-1) / Real.log 2
  obtain ⟨ρ,σ,h⟩ := exists_pair C
  have hn : ({s | AttainsInfinity C s}).Nonempty := ⟨_,ρ,σ,h,rfl⟩
  have hn' : ({s | Attains p C s}).Nonempty := ⟨_,ρ,σ,h,rfl⟩
  have hb : BddBelow {s | AttainsInfinity C s} := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,ω,_,rfl⟩
    exact state_nonneg ω
  have hb' : BddBelow {s | Attains p C s} := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,ω,_,rfl⟩
    exact (state_nonneg ω).trans (sub_nonneg.mp (gap ω hp).1)
  constructor
  · apply sub_nonneg.mpr
    apply le_csInf hn'
    rintro _ ⟨τ,ω,heq,rfl⟩
    exact (csInf_le hb (show AttainsInfinity C (stateEntropy ω) from ⟨τ,ω,heq,rfl⟩)).trans
      (sub_nonneg.mp (gap ω hp).1)
  · change minEntropy p C - minimum C ≤ K
    suffices H : minEntropy p C - K ≤ minimum C by linarith
    apply le_csInf hn
    rintro _ ⟨τ,ω,heq,rfl⟩
    have h₁ : minEntropy p C ≤ RenyiBounds.entropy p ω.w :=
      csInf_le hb' (show Attains p C _ from ⟨τ,ω,heq,rfl⟩)
    have h₂ : RenyiBounds.entropy p ω.w - stateEntropy ω ≤ K := (gap ω hp).2
    linarith

/-- Convergence of the actual channel minimum along integer orders n+2. -/
theorem tendsto_minEntropy {I O : Basis} (C : Channel I O) :
    Tendsto (fun n : ℕ => minEntropy ((n : ℝ)+2) C) atTop (𝓝 (minimum C)) := by
  let L := Real.log (Fintype.card O.ι : ℝ)
  have hlim : Tendsto (fun n : ℕ => (L / ((n : ℝ)+1)) / Real.log 2) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat L).comp (tendsto_add_atTop_nat 1)
    simpa using h.div_const (Real.log 2)
  have hh := squeeze_zero (fun n : ℕ => (minimum_gap C (p := (n : ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1)
    (fun n : ℕ => (minimum_gap C (p := (n : ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2) (by
      simpa only [show ∀ n : ℕ, (n : ℝ)+2-1=(n : ℝ)+1 by intro n; ring] using hlim)
  simpa using hh.add_const (minimum C)

/-- Additivity at the unbounded sequence n+2 gives additivity at infinity. -/
theorem additive_at_infinity_of_integer_orders {I O J P : Basis} (C : Channel I O) (D : Channel J P)
    (h : ∀ n : ℕ, minEntropy ((n : ℝ)+2) (C.tensor D) =
       minEntropy ((n : ℝ)+2) C + minEntropy ((n : ℝ)+2) D) :
    minimum (C.tensor D) = minimum C + minimum D := by
  apply tendsto_nhds_unique (tendsto_minEntropy (C.tensor D))
  exact ((tendsto_minEntropy C).add (tendsto_minEntropy D)).congr (fun n => (h n).symm)

end Renyi.InfinityEndpoint
