import Renyi.GeneralInput
import Renyi.RestrictedPartners

/-! A classical-input quantum channel in the given basis measures that basis
and prepares one state for each outcome. The prepared states can all be mixed.
The tensor-channel output is separable, and each term is a product of actual
one-copy outputs. Concavity of the power sum gives strong additivity for
arbitrary finite-dimensional partners throughout the interval below one. -/
noncomputable section
namespace Renyi.ClassicalInput
open Matrix RenyiChannels Renyi.PureOutput Renyi.GeneralInput
open scoped Matrix Kronecker ComplexOrder BigOperators

/-- Vanishing of the image of each off-diagonal matrix unit characterizes
channels that first measure the selected orthonormal input basis. -/
def IgnoresCoherences {I O : Basis} (C : Channel I O) : Prop :=
  ∀ i j : I.ι, i ≠ j → C.apply (Matrix.single i j 1) = 0

private def basisState (I : Basis) (i : I.ι) : SpectralState I where
  U := 1
  unitary := by simp
  w := fun j => if j=i then 1 else 0
  nonneg := fun j => by split <;> norm_num
  total := by simp

private theorem basisState_matrix (I : Basis) (i : I.ι) :
    (basisState I i).matrix = single i i 1 := by
  ext j k
  by_cases h : j=k
  · subst k
    by_cases hj : j=i <;> simp [SpectralState.matrix,basisState,hj,Ne.symm]
  · by_cases hj : i=j <;> by_cases hk : i=k <;>
      simp_all [SpectralState.matrix,basisState]

def block {I J : Basis} (X : Matrix (I.ι × J.ι) (I.ι × J.ι) ℂ)
    (i j : I.ι) : Matrix J.ι J.ι ℂ := X.submatrix (fun a => (i,a)) (fun b => (j,b))

theorem matrix_blocks {I J : Basis} (X : Matrix (I.ι × J.ι) (I.ι × J.ι) ℂ) :
    X = ∑ i : I.ι, ∑ j : I.ι, (single i j 1) ⊗ₖ (block (I:=I) (J:=J) X i j) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [Matrix.sum_apply,Matrix.single_apply,block,ite_and,ite_mul]

theorem apply_sum {I O : Basis} (C : Channel I O) {κ : Type*} [Fintype κ]
    (X : κ → Matrix I.ι I.ι ℂ) : C.apply (∑ i,X i) = ∑ i, C.apply (X i) := by
  simp only [Channel.apply,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

theorem tensor_apply_diagonal_blocks {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (hc : IgnoresCoherences C) (X : Matrix (I.ι × J.ι) (I.ι × J.ι) ℂ) :
    (C.tensor D).apply X = ∑ i : I.ι, C.apply (single i i 1) ⊗ₖ
      D.apply (X.submatrix (fun a => (i,a)) (fun a => (i,a))) := by
  conv_lhs => rw [matrix_blocks (I:=I) (J:=J) X]
  rw [apply_sum (C.tensor D) (fun i => ∑ j : I.ι, (single i j 1) ⊗ₖ block (I:=I) (J:=J) X i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [apply_sum (C.tensor D) (fun j => (single i j 1) ⊗ₖ block (I:=I) (J:=J) X i j)]
  simp_rw [Channel.tensor_apply C D]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ hji
  rw [hc i j hji.symm]
  simp

theorem scaled_state {I : Basis} (X : Matrix I.ι I.ι ℂ) (hX : X.PosSemidef) :
    ∃ (t : ℝ) (ρ : SpectralState I), 0 ≤ t ∧ X = t • ρ.matrix := by
  let t := X.trace.re
  have ht : 0 ≤ t := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have hr : X.trace = (t : ℂ) := Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hX.trace_nonneg)
  rcases eq_or_lt_of_le ht with hz | ht'
  · have hm : X=0 := hX.trace_eq_zero_iff.mp (by rw [hr, ←hz, Complex.ofReal_zero])
    exact ⟨0,basisState I (Classical.choice I.nonempty),le_rfl, by rw [hm,zero_smul]⟩
  obtain ⟨ρ,hρ⟩ := SpectralState.exists_of_density (I:=I) (t⁻¹ • X)
    (hX.smul (inv_nonneg.mpr ht)) (by
      rw [Matrix.trace_smul,hr,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀]
      exact_mod_cast ht'.ne')
  exact ⟨t,ρ,ht,by rw [hρ,smul_smul,mul_inv_cancel₀ ht'.ne',one_smul]⟩

/-- The factor states in the convex decomposition are genuine channel outputs,
also for zero-probability branches. -/
theorem tensor_output_mixture {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (hc : IgnoresCoherences C) (ρ : SpectralState (I.prod J)) :
    ∃ (t : I.ι → ℝ) (τ : I.ι → SpectralState J) (σ : I.ι → SpectralState O)
      (ω : I.ι → SpectralState B),
      (∀ i, 0 ≤ t i) ∧ (∑ i,t i)=1 ∧
      (∀ i, C.apply (single i i 1) = (σ i).matrix) ∧
      (∀ i, D.apply (τ i).matrix = (ω i).matrix) ∧
      (C.tensor D).apply ρ.matrix = ∑ i, t i • ((σ i).tensor (ω i)).matrix := by
  let X := ρ.matrix
  have ex (i : I.ι) := scaled_state (I:=J) _ (ρ.matrix_positive.submatrix (fun a => (i,a)))
  choose t τ ht hm using ex
  have outC (i : I.ι) := SpectralState.exists_of_density (I:=O) _ (C.preserves_positive (basisState I i).matrix_positive)
    ((C.preserves_trace _).trans (basisState I i).matrix_trace)
  have outD (i : I.ι) := SpectralState.exists_of_density (I:=B) _ (D.preserves_positive (τ i).matrix_positive)
    ((D.preserves_trace _).trans (τ i).matrix_trace)
  choose σ hσ using outC
  choose ω hω using outD
  have hC (i : I.ι) : C.apply (single i i 1) = (σ i).matrix := by rw [hσ i,basisState_matrix]
  have mix : (C.tensor D).apply ρ.matrix = ∑ i, t i • ((σ i).tensor (ω i)).matrix := by
    rw [tensor_apply_diagonal_blocks C D hc]
    apply Finset.sum_congr rfl
    intro i _
    rw [hm i,hC i,SpectralState.tensor_matrix,hω i]
    simp only [Channel.apply,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,Matrix.kronecker_smul]
  have htrace := congrArg Matrix.trace mix
  rw [(C.tensor D).preserves_trace,ρ.matrix_trace,Matrix.trace_sum] at htrace
  simp_rw [Matrix.trace_smul, SpectralState.matrix_trace ((σ _).tensor (ω _))] at htrace
  have hsum : ∑ i,t i=1 := by
    simpa [Complex.real_smul,Complex.re_sum] using congrArg Complex.re htrace.symm
  exact ⟨t,τ,σ,ω,ht,hsum,hC,fun i => (hω i).symm,mix⟩

theorem moments_nonempty {I O : Basis} (p : ℝ) (C : Channel I O) :
    {m | AttainsMoment p C m}.Nonempty := by
  let ρ := basisState I (Classical.choice I.nonempty)
  obtain ⟨σ,hs⟩ := SpectralState.exists_of_density (I:=O) (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  exact ⟨_,ρ,σ,hs.symm,rfl⟩

theorem moment_ge_min {I O : Basis} {p : ℝ} (hp : p < 1) (C : Channel I O)
    (ρ : SpectralState I) (σ : SpectralState O) (he : C.apply ρ.matrix = σ.matrix) :
    minMoment p C ≤ RenyiBounds.moment p σ.w := by
  apply csInf_le (s := {m | AttainsMoment p C m})
  · refine ⟨1,?_⟩
    rintro v ⟨_,γ,_,rfl⟩
    exact γ.one_le_moment hp.le
  · exact ⟨ρ,σ,he,rfl⟩

theorem strongly_additive {I O J B : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel I O) (hc : IgnoresCoherences C) (D : Channel J B) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  apply (tensor_additive_iff_moment_multiplicative hp' C D).mpr
  apply le_antisymm (minMoment_tensor_le_product hp' C D)
  apply le_csInf (moments_nonempty p (C.tensor D))
  rintro s ⟨ρ,η,he,rfl⟩
  obtain ⟨t,τ,σ,ω,ht,htsum,hσ,hω,hm⟩ := tensor_output_mixture C D hc ρ
  have jensen := moment_mixture hp.le hp'.le η (fun i => (σ i).tensor (ω i))
    t ht htsum (he.symm.trans hm)
  refine le_trans ?_ jensen
  calc
    _ = ∑ i, t i*(minMoment p C*minMoment p D) := by rw [← Finset.sum_mul,htsum,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      apply mul_le_mul_of_nonneg_left _ (ht i)
      rw [show RenyiBounds.moment p ((σ i).tensor (ω i)).w =
          RenyiBounds.moment p (σ i).w * RenyiBounds.moment p (ω i).w from
        RenyiBounds.moment_prod p (σ i).nonneg (ω i).nonneg]
      exact mul_le_mul (moment_ge_min hp' C (basisState I i) (σ i)
        (by rw [basisState_matrix,hσ i])) (moment_ge_min hp' D (τ i) (ω i) (hω i))
        (zero_le_one.trans (minMoment_ge_one hp' D)) (zero_le_one.trans ((σ i).one_le_moment hp'.le))

end Renyi.ClassicalInput
