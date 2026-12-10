import Renyi.ClassicalInput

/-! Resolving a rank-one Kraus representation of a measure-and-prepare
channel produces its measurement outcomes on any joint input. The frame
Gram is the actual single-channel output on the input marginal. -/
noncomputable section
namespace Renyi.MeasurePrepare
open Matrix RenyiChannels Renyi.GeneralInput RenyiAntinorm Renyi.ClassicalInput
open scoped Matrix Kronecker ComplexOrder BigOperators

def RankOneKraus {I O : Basis} (C : Channel I O) : Prop :=
  ∃ (u : C.env.ι → O.ι → ℂ) (v : C.env.ι → I.ι → ℂ),
    ∀ i, C.K i = vecMulVec (u i) (star (v i))

private def leg {i b : Type*} [DecidableEq b] (v : i → ℂ) :
    Matrix (i × b) b ℂ := fun ab k => v ab.1 * (1 : Matrix b b ℂ) ab.2 k

private theorem sandwich {i j b c : Type*} [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c]
    (u : i → ℂ) (v : j → ℂ) (M : Matrix b c ℂ) :
    leg u * M * (leg v)ᴴ = vecMulVec u (star v) ⊗ₖ M := by
  classical
  ext ⟨a,k⟩ ⟨z,l⟩
  simp [leg,Matrix.mul_apply,Matrix.one_apply,Matrix.conjTranspose_apply,ite_mul,
    Matrix.vecMulVec_apply,Pi.star_apply,apply_ite]
  ring

theorem tensor_rankOne_sum {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (u : C.env.ι → O.ι → ℂ) (v : C.env.ι → I.ι → ℂ)
    (h : ∀ i, C.K i = vecMulVec (u i) (star (v i)))
    (X : Matrix (I.ι × J.ι) (I.ι × J.ι) ℂ) :
    (C.tensor D).apply X = ∑ i, vecMulVec (u i) (star (u i)) ⊗ₖ
      D.apply ((leg (v i))ᴴ * X * leg (v i)) := by
  unfold Channel.apply Channel.tensor
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sandwich]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [h i,←sandwich]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

private theorem partial_sum {i j k : Type*} [Fintype k] [Fintype j]
    (H : k → Matrix (i×j) (i×j) ℂ) : (∑ n, H n).traceRight = ∑ n, (H n).traceRight := by
  ext a b
  simp only [Matrix.traceRight,Matrix.of_apply,Matrix.sum_apply]
  exact Finset.sum_comm

private theorem partial_prod {i j : Type*} [Fintype j] (Y : Matrix i i ℂ) (Z : Matrix j j ℂ) :
    (Y ⊗ₖ Z).traceRight = Z.trace • Y := by
  ext a b
  simp [Matrix.traceRight,Matrix.trace,←Finset.mul_sum,mul_comm]

/-- Tracing out a trace-preserving partner commutes with the channel. -/
theorem tensor_marginal {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (X : Matrix (I.ι × J.ι) (I.ι × J.ι) ℂ) :
    ((C.tensor D).apply X).traceRight = C.apply X.traceRight := by
  rw [matrix_blocks (I:=I) (J:=J) X]
  rw [apply_sum (C.tensor D),partial_sum,partial_sum,apply_sum C]
  apply Finset.sum_congr rfl
  intro i _
  rw [apply_sum (C.tensor D),partial_sum,partial_sum,apply_sum C]
  apply Finset.sum_congr rfl
  intro j _
  rw [Channel.tensor_apply,partial_prod,partial_prod,D.preserves_trace]
  simp only [Channel.apply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

/-- Normalized conditional outputs for every measurement outcome, with
arbitrary normalized fillers on the branches of probability zero. -/
theorem frame_decomposition {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (hc : RankOneKraus C) (ρ : SpectralState (I.prod J)) :
    ∃ (V : Matrix O.ι C.env.ι ℂ) (τ : C.env.ι → SpectralState J)
      (ω : C.env.ι → SpectralState B),
      (∀ i, D.apply (τ i).matrix = (ω i).matrix) ∧
      (C.tensor D).apply ρ.matrix = ∑ i, vecMulVec (fun a => V a i)
        (star (fun a => V a i)) ⊗ₖ (ω i).matrix ∧
      V * Vᴴ = C.apply ρ.matrix.traceRight := by
  obtain ⟨u,v,h⟩ := hc
  let Z (i : C.env.ι) := (leg (v i))ᴴ * ρ.matrix * leg (v i)
  have hz (i : C.env.ι) : (Z i).PosSemidef := ρ.matrix_positive.conjTranspose_mul_mul_same _
  choose t τ ht hz' using fun i => scaled_state (Z i) (hz i)
  have H (i : C.env.ι) := SpectralState.exists_of_density (I:=B) (D.apply (τ i).matrix)
    (D.preserves_positive (τ i).matrix_positive) ((D.preserves_trace _).trans (τ i).matrix_trace)
  choose ω hω using H
  let V : Matrix O.ι C.env.ι ℂ := fun a i => ((Real.sqrt (t i) : ℝ) : ℂ) * u i a
  have col (i : C.env.ι) : vecMulVec (fun a => V a i) (star (fun a => V a i)) =
      t i • vecMulVec (u i) (star (u i)) := by
    ext x y
    have t' : (Real.sqrt (t i) : ℂ) * (Real.sqrt (t i) : ℂ) = (t i : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (ht i)
    simp only [V,vecMulVec_apply,Pi.star_apply,star_mul',Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_apply,Complex.real_smul]
    linear_combination (u i x * (starRingEnd ℂ) (u i y)) * t'
  have eq : (C.tensor D).apply ρ.matrix = ∑ i, vecMulVec (fun a => V a i)
        (star (fun a => V a i)) ⊗ₖ (ω i).matrix := by
    rw [tensor_rankOne_sum C D u v h]
    apply Finset.sum_congr rfl
    intro i _
    change _ ⊗ₖ D.apply (Z i) = _
    rw [hz',hω,col]
    simp only [Channel.apply,Matrix.mul_smul,Matrix.smul_mul,←Finset.smul_sum,
      Matrix.smul_kronecker,Matrix.kronecker_smul]
  refine ⟨V,τ,ω,fun i => (hω i).symm,eq,?_⟩
  rw [←tensor_marginal C D,eq,partial_sum]
  simp_rw [partial_prod,SpectralState.matrix_trace,one_smul]
  ext a b
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,vecMulVec_apply]

/-- A reverse frame moment bound on the conditional partner outputs yields
strong additivity. No pure-output hypothesis appears. -/
theorem strongly_additive_of_frame {I O J B : Basis} {p : ℝ} (hp : p < 1)
    (C : Channel I O) (hc : RankOneKraus C) (D : Channel J B)
    (lower : ∀ (V : Matrix O.ι C.env.ι ℂ) (ω : C.env.ι → SpectralState B),
      (∀ i, minMoment p D ≤ trPower p (ω i).matrix) →
      minMoment p D * trPower p (V*Vᴴ) ≤
        trPower p (∑ i, vecMulVec (fun a => V a i) (star (fun a => V a i)) ⊗ₖ (ω i).matrix)) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  apply (tensor_additive_iff_moment_multiplicative hp C D).mpr
  apply le_antisymm (minMoment_tensor_le_product hp C D)
  apply le_csInf (moments_nonempty p (C.tensor D))
  rintro m ⟨ρ,η,he,rfl⟩
  obtain ⟨V,τ,ω,hω,hf,hg⟩ := frame_decomposition C D hc ρ
  have partner (i : C.env.ι) : minMoment p D ≤ trPower p (ω i).matrix := by
    rw [←state_moment_eq_trPower]
    exact moment_ge_min hp D (τ i) (ω i) (hω i)
  obtain ⟨ξ,hξ⟩ := SpectralState.exists_of_density (I:=I) ρ.matrix.traceRight
    ρ.matrix_positive.traceRight (ρ.matrix.traceRight_trace.trans ρ.matrix_trace)
  obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I:=O) (C.apply ξ.matrix)
    (C.preserves_positive ξ.matrix_positive) ((C.preserves_trace _).trans ξ.matrix_trace)
  have hC := moment_ge_min hp C ξ σ hσ.symm
  rw [state_moment_eq_trPower,hσ,hξ,← hg] at hC
  rw [state_moment_eq_trPower,← he,hf,mul_comm]
  exact (mul_le_mul_of_nonneg_left hC (zero_le_one.trans (minMoment_ge_one hp D))).trans
    (lower V ω partner)

/-- Existence of a rank-one representation is invariant under choice of
the Kraus family used to encode the channel. -/
def AdmitsRankOneKraus {I O : Basis} (C : Channel I O) : Prop :=
  ∃ C' : Channel I O, RankOneKraus C' ∧ ∀ X, C.apply X = C'.apply X

theorem tensor_apply_congr {I O J B : Basis} {C C' : Channel I O} (D : Channel J B)
    (h : ∀ X, C.apply X = C'.apply X) (X : Matrix (I.ι × J.ι) (I.ι × J.ι) ℂ) :
    (C.tensor D).apply X = (C'.tensor D).apply X := by
  rw [matrix_blocks (I:=I) (J:=J) X,apply_sum (C.tensor D),apply_sum (C'.tensor D)]
  apply Finset.sum_congr rfl
  intro i _
  rw [apply_sum (C.tensor D),apply_sum (C'.tensor D)]
  simp_rw [Channel.tensor_apply,h]

end Renyi.MeasurePrepare
