import Renyi.PureOutput
import Renyi.OneLimit
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The one-sided limit of the minimum output Rényi entropy at order one,
and the partner lower bound and pure-output additivity for arbitrary channels. -/
noncomputable section
namespace Renyi.PureOutputOne
open Matrix RenyiChannels Filter
open scoped Topology BigOperators

/-- The von Neumann entropy in bits from a state's spectral decomposition. -/
def entropy {O : Basis} (σ : SpectralState O) : ℝ :=
  (∑ i, Real.negMulLog (σ.w i)) / Real.log 2

def AttainsOne {I O : Basis} (C : Channel I O) (s : ℝ) : Prop :=
  ∃ (ρ : SpectralState I) (σ : SpectralState O), C.apply ρ.matrix = σ.matrix ∧ entropy σ = s

/-- The order-one minimum over all density inputs. -/
def minimum {I O : Basis} (C : Channel I O) : ℝ := sInf {s | AttainsOne C s}

private theorem attains_nonempty {I O : Basis} (C : Channel I O) : {s | AttainsOne C s}.Nonempty := by
  classical
  let ρ : SpectralState I := {
    U := 1
    unitary := by simp
    w := fun i => if i = Classical.choice I.nonempty then 1 else 0
    nonneg := fun _ => by split <;> norm_num
    total := by simp }
  obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I := O) (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  exact ⟨_,ρ,σ,hσ.symm,rfl⟩

private theorem attains_bdd {I O : Basis} (C : Channel I O) : BddBelow {s | AttainsOne C s} := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,σ,_,rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (σ.nonneg i)
    ((Finset.single_le_sum (fun j _ => σ.nonneg j) (Finset.mem_univ i)).trans_eq σ.total))
    (Real.log_nonneg (by norm_num))

/-- One-sided form for comparison arguments known only below order one. -/
theorem state_tendsto_one {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Tendsto (fun p => RenyiBounds.entropy p w) (𝓝[<] (1:ℝ))
      (𝓝 ((∑ i, Real.negMulLog (w i))/Real.log 2)) :=
  OneLimit.entropy_tendsto_one w hw hs

/-- A finite probability distribution's Rényi entropy dominates its Shannon
entropy at every positive order below one, even with zero weights. -/
theorem entropy_le_renyi {O : Basis} (σ : SpectralState O) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    entropy σ ≤ RenyiBounds.entropy p σ.w := by
  let X := fun i => (p-1)*Real.log (σ.w i)
  have h := convexOn_exp.map_sum_le (w := σ.w) (p := X) (fun i _ => σ.nonneg i) σ.total
    (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have hx : ∑ i, σ.w i * X i = (1-p) * ∑ i, Real.negMulLog (σ.w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [X, Real.negMulLog]; ring
  have hy (i : O.ι) : σ.w i * Real.exp (X i) = σ.w i ^ p := by
    by_cases hz : σ.w i = 0
    · simp [hz,Real.zero_rpow hp.ne']
    · have hi : 0 < σ.w i := lt_of_le_of_ne (σ.nonneg i) (Ne.symm hz)
      rw [show X i = Real.log (σ.w i)*(p-1) from mul_comm _ _, ← Real.rpow_def_of_pos hi,
        mul_comm, ← Real.rpow_add_one hz]
      simp
  rw [hx] at h
  simp only [hy] at h
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hlog
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact (le_div_iff₀ (sub_pos.mpr hp')).mpr (by simpa only [RenyiBounds.moment,mul_comm (1-p)] using hlog)

theorem minimum_le_renyi {I O : Basis} (C : Channel I O) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    minimum C ≤ minEntropy p C := by
  obtain ⟨_,ρ,σ,h,_⟩ := attains_nonempty C
  apply le_csInf (s := {s | Attains p C s}) (show _ from ⟨_,ρ,σ,h,rfl⟩)
  rintro _ ⟨τ,ω,hω,rfl⟩
  exact (csInf_le (attains_bdd C) (show AttainsOne C _ from ⟨τ,ω,hω,rfl⟩)).trans
    (entropy_le_renyi ω hp hp')

private theorem orders : ∀ᶠ p in 𝓝[<] (1:ℝ), 0 < p ∧ p < 1 :=
  ((eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

private theorem tendsto_minimum_of_state {I O : Basis} (C : Channel I O)
    (hs : ∀ σ : SpectralState O, Tendsto (fun p => RenyiBounds.entropy p σ.w) (𝓝[<] (1:ℝ)) (𝓝 (entropy σ))) :
    Tendsto (fun p => minEntropy p C) (𝓝[<] (1:ℝ)) (𝓝 (minimum C)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [orders] with p hp
    exact ha.trans_le (minimum_le_renyi C hp.1 hp.2)
  · intro b hb
    obtain ⟨_,⟨ρ,σ,hσ,rfl⟩,h⟩ := exists_lt_of_csInf_lt (attains_nonempty C) hb
    filter_upwards [orders,(tendsto_order.mp (hs σ)).2 b h] with p hp h'
    have hbdd : BddBelow {s | Attains p C s} := by
      refine ⟨0,?_⟩
      rintro _ ⟨_,ω,_,rfl⟩
      exact ω.entropy_nonneg hp.2
    exact (csInf_le hbdd (show Attains p C _ from ⟨ρ,σ,hσ,rfl⟩)).trans_lt h'

/-- Convergence of the actual minimum over all inputs from orders below one. -/
theorem tendsto_minimum {I O : Basis} (C : Channel I O) :
    Tendsto (fun p => minEntropy p C) (𝓝[<] (1:ℝ)) (𝓝 (minimum C)) :=
  tendsto_minimum_of_state C fun σ => state_tendsto_one σ.w σ.nonneg σ.total

/-- Tensoring with an arbitrary channel cannot drive the output von Neumann
entropy below the minimum for the partner alone. -/
theorem minimum_tensor_ge_partner {I O J B : Basis} (C : Channel I O) (D : Channel J B) :
    minimum D ≤ minimum (C.tensor D) := by
  apply le_of_tendsto_of_tendsto (tendsto_minimum D) (tendsto_minimum (C.tensor D))
  filter_upwards [orders] with p hp
  exact PureOutput.minEntropy_tensor_ge_partner C D hp.1 hp.2

/-- Unrestricted pure-output strong additivity at von Neumann order. -/
theorem pure_output_strong_additivity {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (pureOutput : ∃ (ρ : SpectralState I) (σ : SpectralState O), C.apply ρ.matrix = σ.matrix ∧ σ.IsPure) :
    minimum (C.tensor D) = minimum C + minimum D := by
  apply tendsto_nhds_unique (tendsto_minimum (C.tensor D))
  apply ((tendsto_minimum C).add (tendsto_minimum D)).congr'
  filter_upwards [orders] with p hp
  exact (PureOutput.pure_output_strong_additivity C D pureOutput hp.1 hp.2).symm

end Renyi.PureOutputOne
