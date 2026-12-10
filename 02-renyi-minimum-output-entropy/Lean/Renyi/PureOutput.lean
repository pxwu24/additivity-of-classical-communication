import Renyi.ChannelConsequences
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-! Complementary marginals of a rectangular coefficient matrix and the two
measurements used for the pure-output argument in Section 2. -/
namespace Renyi.PureOutput
open scoped ComplexOrder BigOperators Matrix
open Matrix

/-- All zero-preserving spectral sums agree on both sides of a pure state's
coefficient matrix, even when the two subsystem dimensions differ. -/
theorem complementary_spectral_sum {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (W : Matrix m n ℂ)
    (f : ℝ → ℝ) (h0 : f 0 = 0) :
    ∑ i, f ((posSemidef_self_mul_conjTranspose W).isHermitian.eigenvalues i) =
    ∑ j, f ((posSemidef_conjTranspose_mul_self W).isHermitian.eigenvalues j) := by
  classical
  let H := (posSemidef_self_mul_conjTranspose W).isHermitian
  let K := (posSemidef_conjTranspose_mul_self W).isHermitian
  have h := congrArg Polynomial.roots (charpoly_mul_comm' W Wᴴ)
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (charpoly_monic _).ne_zero), Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (charpoly_monic _).ne_zero), Polynomial.roots_X_pow, Polynomial.roots_X_pow,
    H.roots_charpoly_eq_eigenvalues, K.roots_charpoly_eq_eigenvalues] at h
  have hh := congrArg (fun s : Multiset ℂ => (s.map (fun t => f t.re)).sum) h
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, Complex.zero_re,
    h0, Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero,
    zero_add, Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re] at hh
  exact hh

/-- In particular the traces of the positive powers in the manuscript agree. -/
theorem complementary_moment {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (W : Matrix m n ℂ)
    {p : ℝ} (hp : p ≠ 0) :
    ∑ i, ((posSemidef_self_mul_conjTranspose W).isHermitian.eigenvalues i)^p =
    ∑ j, ((posSemidef_conjTranspose_mul_self W).isHermitian.eigenvalues j)^p :=
  complementary_spectral_sum W (fun t => t^p) (Real.zero_rpow hp)

/-- Resolving the output of the first channel gives an actual decomposition of
the partner environment state, with one summand for each output coordinate. -/
theorem split_rows_gram {o b e : Type*} [Fintype o] [Fintype b] [Fintype e]
    (W : Matrix (o × b) e ℂ) :
    Wᴴ * W = ∑ a : o, (W.submatrix (fun i => (a,i)) id)ᴴ *
        W.submatrix (fun i => (a,i)) id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]

open RenyiChannels
open scoped Kronecker

/-- The amplitudes after fixing the first-channel environment and output.
These are arbitrary (possibly zero or non-unit) partner input vectors. -/
def branchInput {I O J : Basis} (A : Channel I O) (ψ : I.ι × J.ι → ℂ)
    (e : A.env.ι) (a : O.ι) (j : J.ι) : ℂ := ∑ i, A.K e a i * ψ (i,j)

def coefficient {J B : Basis} (D : Channel J B) (v : J.ι → ℂ) :
    Matrix B.ι D.env.ι ℂ := fun b k => (D.K k *ᵥ v) b

def firstBranch {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (ψ : I.ι × J.ι → ℂ) (e : C.env.ι) : Matrix (O.ι × B.ι) D.env.ι ℂ :=
  fun ab k => coefficient D (branchInput C ψ e ab.1) ab.2 k

/-- Measuring the first environment decomposes the actual tensor-channel
output into positive, unnormalized branch Gram matrices. -/
theorem tensor_pure_branch_sum {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (ψ : I.ι × J.ι → ℂ) :
    (C.tensor D).apply (Matrix.vecMulVec ψ (star ψ)) =
      ∑ e, (firstBranch C D ψ e) * (firstBranch C D ψ e)ᴴ := by
  classical
  have vec (e : C.env.ι) (k : D.env.ι) (ab : O.ι × B.ι) :
      ((C.K e ⊗ₖ D.K k) *ᵥ ψ) ab = firstBranch C D ψ e ab k := by
    unfold firstBranch coefficient branchInput
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  ext ab cd
  simp only [Channel.apply, Channel.tensor, Matrix.sum_apply,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  change (∑ c : C.env.ι × D.env.ι, ((C.K c.1 ⊗ₖ D.K c.2) *ᵥ ψ) ab *
      (star ψ ᵥ* (C.K c.1 ⊗ₖ D.K c.2)ᴴ) cd) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k _
  rw [vec]
  congr 1
  rw [← vec]
  simp [vecMul, mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

/-- The second measurement is a decomposition of the *other* Gram matrix.
Each summand is a partner-channel environment output at its own branch input. -/
theorem partner_environment_branch_sum {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (ψ : I.ι × J.ι → ℂ) (e : C.env.ι) :
    (firstBranch C D ψ e)ᴴ * firstBranch C D ψ e =
      ∑ a : O.ι, (coefficient D (branchInput C ψ e a))ᴴ *
        coefficient D (branchInput C ψ e a) :=
  split_rows_gram (firstBranch C D ψ e)

theorem partner_output_gram {J B : Basis} (D : Channel J B) (v : J.ι → ℂ) :
    D.apply (Matrix.vecMulVec v (star v)) = coefficient D v * (coefficient D v)ᴴ := by
  ext i j
  simp only [Channel.apply, Matrix.sum_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, coefficient]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp [vecMul, mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

private theorem state_roots {I : Basis} (ρ : SpectralState I) :
    ρ.matrix.charpoly.roots =
      Finset.univ.val.map (fun i => (ρ.w i : ℂ)) := by
  have h : ρ.matrix.charpoly = (diagonal (fun i => (ρ.w i : ℂ))).charpoly := by
    unfold SpectralState.matrix
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, ρ.unitary, Matrix.one_mul]
  rw [h, charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

theorem state_moment_eq_spectral {I : Basis} (ρ : SpectralState I) (p : ℝ) :
    RenyiBounds.moment p ρ.w =
      ∑ i, (ρ.matrix_positive.isHermitian.eigenvalues i) ^ p := by
  have h := (state_roots ρ).symm.trans ρ.matrix_positive.isHermitian.roots_charpoly_eq_eigenvalues
  have hh := congrArg (fun s : Multiset ℂ => (s.map (fun t => t.re ^ p)).sum) h
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at hh
  exact hh

theorem state_moment_complement {I O : Basis} (W : Matrix I.ι O.ι ℂ) (ρ : SpectralState I)
    (σ : SpectralState O) {p : ℝ} (hp : p ≠ 0)
    (hρ : ρ.matrix = W * Wᴴ) (hσ : σ.matrix = Wᴴ * W) :
    RenyiBounds.moment p ρ.w = RenyiBounds.moment p σ.w := by
  rw [state_moment_eq_spectral, state_moment_eq_spectral]
  generalize_proofs h k
  simpa only [hρ,hσ] using complementary_moment W hp

/-- A positive operator proportional to a state whose moment is above the
given floor. The zero operator is included without any entropy constraint. -/
def SpectralBound {I : Basis} (f : ℝ → ℝ) (p k : ℝ) (X : Matrix I.ι I.ι ℂ) : Prop :=
  ∃ (t : ℝ) (ρ : SpectralState I), 0 ≤ t ∧ X = t • ρ.matrix ∧
    (t = 0 ∨ k ≤ f (RenyiBounds.moment p ρ.w))

abbrev Above {I : Basis} (p k : ℝ) := @SpectralBound I id p k

private def ConcaveMoment (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ {I : Basis} {κ : Type} [Fintype κ] (ρ : SpectralState I) (σ : κ → SpectralState I)
    (a : κ → ℝ), (∀ i, 0 ≤ a i) → ∑ i, a i = 1 → ρ.matrix = ∑ i, a i • (σ i).matrix →
      ∑ i, a i * f (RenyiBounds.moment p (σ i).w) ≤ f (RenyiBounds.moment p ρ.w)

private noncomputable def defaultState (I : Basis) : SpectralState I where
  U := 1
  unitary := by simp
  w := fun i => if i = Classical.choice I.nonempty then 1 else 0
  nonneg := by intro i; split <;> norm_num
  total := by simp

private theorem bound_zero (I : Basis) (f : ℝ → ℝ) (p k : ℝ) : SpectralBound (I := I) f p k 0 :=
  ⟨0, defaultState I, le_rfl, (zero_smul ℝ _).symm, Or.inl rfl⟩

/-- The moment concavity used in Proposition 2.3, in homogeneous form so that
unnormalized measurement outcomes and zero probabilities are permitted. -/
private theorem bound_sum {I : Basis} {κ : Type} [Fintype κ] {p k : ℝ} {f : ℝ → ℝ} (hc : ConcaveMoment f p)
    (X : κ → Matrix I.ι I.ι ℂ) (hX : ∀ i, SpectralBound (I := I) f p k (X i)) :
    SpectralBound (I := I) f p k (∑ i, X i) := by
  classical
  choose t ρ hpos hmat hfloor using hX
  let T := ∑ i, t i
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => hpos i)
  rcases eq_or_lt_of_le hT with hz | ht
  · have hz' (i : κ) : t i = 0 := le_antisymm
      ((Finset.single_le_sum (f := t) (fun j _ => hpos j) (Finset.mem_univ i)).trans hz.ge)
      (hpos i)
    simpa [hmat, hz'] using bound_zero I f p k
  let a := fun i => t i / T
  have ha (i : κ) : 0 ≤ a i := div_nonneg (hpos i) ht.le
  have hs : ∑ i, a i = 1 := by simp only [a, ← Finset.sum_div]; exact div_self ht.ne'
  let R := ∑ i, a i • (ρ i).matrix
  have hR : R.PosSemidef := posSemidef_sum _ (fun i _ => (ρ i).matrix_positive.smul (ha i))
  have htr : R.trace = 1 := by
    simp only [R, Matrix.trace_sum, Matrix.trace_smul, SpectralState.matrix_trace,
      Complex.real_smul, mul_one, ← Complex.ofReal_sum, hs, Complex.ofReal_one]
  obtain ⟨σ, hσ⟩ := SpectralState.exists_of_density R hR htr
  refine ⟨T, σ, ht.le, ?_, Or.inr ?_⟩
  · rw [hσ, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hmat j, smul_smul]
    congr 1
    dsimp [a]
    field_simp
  · calc
      k = ∑ i, a i * k := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ i, a i * f (RenyiBounds.moment p (ρ i).w) := by
        apply Finset.sum_le_sum
        intro i _
        rcases hfloor i with h | h
        · simp [a, h]
        · exact mul_le_mul_of_nonneg_left h (ha i)
      _ ≤ _ := hc σ ρ a ha hs hσ

private theorem gram_scale {I O : Basis} (W : Matrix I.ι O.ι ℂ) (a : ℝ) :
    (a • W) * (a • W)ᴴ = (a*a) • (W * Wᴴ) := by
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Changing to the complementary marginal preserves the floor, including
when the branch has zero mass. -/
private theorem bound_complement {f : ℝ → ℝ} {I O : Basis} (W : Matrix I.ι O.ι ℂ) {p k : ℝ} (hp : p ≠ 0)
    (h : SpectralBound (I := I) f p k (W * Wᴴ)) : SpectralBound (I := O) f p k (Wᴴ * W) := by
  obtain ⟨t, ρ, ht, hρ, hl⟩ := h
  rcases eq_or_lt_of_le ht with hz | ht'
  · subst t
    rw [zero_smul] at hρ
    have hW : W = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hρ, trace_zero])
    simpa [hW] using bound_zero O f p k
  let a := (Real.sqrt t)⁻¹
  let V := a • W
  have ha : a*a*t = 1 := by
    dsimp [a]
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt ht, inv_mul_cancel₀ ht'.ne']
  have hV : V*Vᴴ = ρ.matrix := by
    rw [gram_scale, hρ, smul_smul, ha, one_smul]
  have hV' : Vᴴ*V = (a*a) • (Wᴴ*W) := by
    dsimp [V]
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I := O) (Vᴴ*V)
    (posSemidef_conjTranspose_mul_self V) (by rw [trace_mul_comm, hV, ρ.matrix_trace])
  refine ⟨t, σ, ht, ?_, Or.inr ?_⟩
  · rw [hσ, hV', smul_smul, mul_comm t, ha, one_smul]
  · rw [← state_moment_complement V ρ σ hp hV.symm hσ]
    exact hl.resolve_left ht'.ne'

/-- Transport a partner-output floor through both measurements. No
restriction is placed on the partner's input, output or environment dimensions. -/
private theorem tensor_pure_bound {f : ℝ → ℝ} {I O J B : Basis} {p k : ℝ} (hp : p ≠ 0) (hc : ConcaveMoment f p)
    (C : Channel I O) (D : Channel J B) (ψ : I.ι × J.ι → ℂ)
    (hD : ∀ v, SpectralBound (I := B) f p k (D.apply (vecMulVec v (star v)))) :
    SpectralBound (I := O.prod B) f p k ((C.tensor D).apply (vecMulVec ψ (star ψ))) := by
  rw [tensor_pure_branch_sum]
  apply bound_sum hc
  intro e
  let Z := firstBranch C D ψ e
  have he : SpectralBound (I := D.env) f p k (Zᴴ*Z) := by
    rw [partner_environment_branch_sum]
    apply bound_sum hc
    intro a
    apply bound_complement (I := B) (O := D.env) _ hp
    rw [← partner_output_gram]
    exact hD _
  simpa only [Matrix.conjTranspose_conjTranspose] using
    bound_complement (I := D.env) (O := O.prod B) Zᴴ hp (by simpa using he)

theorem tensor_pure_above {I O J B : Basis} {p k : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (C : Channel I O) (D : Channel J B) (ψ : I.ι × J.ι → ℂ)
    (hD : ∀ v, Above (I := B) p k (D.apply (vecMulVec v (star v)))) :
    Above (I := O.prod B) p k ((C.tensor D).apply (vecMulVec ψ (star ψ))) :=
  tensor_pure_bound hp.ne' (fun _ _ a ha hs hm => moment_mixture hp.le hp' _ _ a ha hs hm)
    C D ψ hD

private theorem psd_state_scale {I : Basis} (X : Matrix I.ι I.ι ℂ) (hX : X.PosSemidef) :
    ∃ (t : ℝ) (ρ : SpectralState I), 0 ≤ t ∧ X = t • ρ.matrix := by
  let t := X.trace.re
  have ht : 0 ≤ t := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have hr : X.trace = (t : ℂ) := Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hX.trace_nonneg)
  rcases eq_or_lt_of_le ht with hz | ht'
  · have hmat : X = 0 := hX.trace_eq_zero_iff.mp (by rw [hr, ← hz, Complex.ofReal_zero])
    exact ⟨0, defaultState I, le_rfl, by rw [hmat, zero_smul]⟩
  obtain ⟨ρ, hρ⟩ := SpectralState.exists_of_density (I := I) (t⁻¹ • X)
    (hX.smul (inv_nonneg.mpr ht)) (by
      rw [Matrix.trace_smul, hr, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
      exact_mod_cast ht'.ne')
  exact ⟨t, ρ, ht, by rw [hρ, smul_smul, mul_inv_cancel₀ ht'.ne', one_smul]⟩

private theorem lower_minMoment {I O : Basis} (D : Channel I O) {p : ℝ} (hp : p < 1)
    (ρ : SpectralState I) (σ : SpectralState O) (h : D.apply ρ.matrix = σ.matrix) :
    minMoment p D ≤ RenyiBounds.moment p σ.w := by
  apply csInf_le (s := {m | AttainsMoment p D m})
  · refine ⟨1, ?_⟩
    rintro m ⟨_, σ', _, rfl⟩
    exact σ'.one_le_moment hp.le
  · exact ⟨ρ,σ,h,rfl⟩

private theorem partner_bound_of_normalized {I O : Basis} (D : Channel I O)
    {p k : ℝ} {f : ℝ → ℝ}
    (h : ∀ (ρ : SpectralState I) (σ : SpectralState O),
      D.apply ρ.matrix = σ.matrix → k ≤ f (RenyiBounds.moment p σ.w)) (v : I.ι → ℂ) :
    SpectralBound (I := O) f p k (D.apply (vecMulVec v (star v))) := by
  obtain ⟨t,ρ,ht,hρ⟩ := psd_state_scale (I := I) _ (posSemidef_vecMulVec_self_star v)
  obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I := O) (D.apply ρ.matrix)
    (D.preserves_positive ρ.matrix_positive) ((D.preserves_trace _).trans ρ.matrix_trace)
  refine ⟨t,σ,ht,?_, Or.inr (h ρ σ hσ.symm)⟩
  rw [hρ,hσ]
  simp only [Channel.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem partner_above {I O : Basis} (D : Channel I O) {p : ℝ} (hp : p < 1) (v : I.ι → ℂ) :
    Above (I := O) p (minMoment p D) (D.apply (vecMulVec v (star v))) :=
  partner_bound_of_normalized D (lower_minMoment D hp) v

private theorem pure_as_vector {I : Basis} (ρ : SpectralState I) (h : ρ.IsPure) :
    ∃ v : I.ι → ℂ, ρ.matrix = vecMulVec v (star v) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨fun j => ρ.U j i, ?_⟩
  ext j k
  rw [SpectralState.matrix, Matrix.mul_apply]
  simp [Matrix.mul_diagonal, hi, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    apply_ite Complex.ofReal]

private theorem bound_normalized {f : ℝ → ℝ} {I : Basis} (ρ : SpectralState I) {p k : ℝ}
    (h : SpectralBound (I := I) f p k ρ.matrix) : k ≤ f (RenyiBounds.moment p ρ.w) := by
  obtain ⟨t,σ,_,hm,hl⟩ := h
  have ht := congrArg (fun X : Matrix I.ι I.ι ℂ => X.trace.re) hm
  simp [Matrix.trace_smul, Complex.real_smul, SpectralState.matrix_trace] at ht
  have h1 : t = 1 := by linarith
  subst t
  rw [one_smul] at hm
  have he : RenyiBounds.moment p ρ.w = RenyiBounds.moment p σ.w := by
    rw [state_moment_eq_spectral, state_moment_eq_spectral]
    generalize_proofs h k
    simp only [hm]
  rw [he]
  exact hl.resolve_left one_ne_zero

/-- Proposition 2.3, unrestricted partner: the joint minimum power sum cannot
fall below the partner's minimum for any positive order below one. -/
theorem minMoment_tensor_ge_partner {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    minMoment p D ≤ minMoment p (C.tensor D) := by
  have pureLower (ρ : SpectralState (I.prod J)) (σ : SpectralState (O.prod B))
      (hρ : ρ.IsPure) (hout : (C.tensor D).apply ρ.matrix = σ.matrix) :
      minMoment p D ≤ RenyiBounds.moment p σ.w := by
    obtain ⟨ψ,hψ⟩ := pure_as_vector ρ hρ
    apply bound_normalized (f := id) σ
    rw [← hout, hψ]
    exact tensor_pure_above hp hp'.le C D ψ (partner_above D hp')
  apply le_csInf
  · let ρ := defaultState (I.prod J)
    obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I := O.prod B) ((C.tensor D).apply ρ.matrix)
      ((C.tensor D).preserves_positive ρ.matrix_positive)
      (((C.tensor D).preserves_trace _).trans ρ.matrix_trace)
    exact ⟨_,ρ,σ,hσ.symm,rfl⟩
  · rintro m ⟨ρ,σ,hout,rfl⟩
    exact moment_lower_of_pure hp.le hp'.le (C.tensor D) pureLower ρ σ hout

theorem minEntropy_tensor_ge_partner {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    minEntropy p D ≤ minEntropy p (C.tensor D) := by
  rw [minEntropy_eq_log_minMoment hp' D, minEntropy_eq_log_minMoment hp' (C.tensor D)]
  apply div_le_div_of_nonneg_right (Real.log_le_log
    (lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp' D))
    (minMoment_tensor_ge_partner C D hp hp'))
  exact mul_nonneg (sub_nonneg.mpr hp'.le) (Real.log_nonneg (by norm_num))

/-- If the first channel has a rank-one output, it is strongly additive at
every finite positive order below one, with unrestricted partner dimensions. -/
theorem pure_output_strong_additivity {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (pureOutput : ∃ (ρ : SpectralState I) (σ : SpectralState O),
      C.apply ρ.matrix = σ.matrix ∧ σ.IsPure) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  obtain ⟨ρ,σ,hout,i,hi⟩ := pureOutput
  have hmass : RenyiBounds.moment p σ.w = 1 := by
    simp [RenyiBounds.moment, hi, apply_ite (fun x : ℝ => x^p), Real.zero_rpow hp.ne']
  have hone : minMoment p C = 1 := by
    apply le_antisymm _ (minMoment_ge_one hp' C)
    exact (lower_minMoment C hp' ρ σ hout).trans_eq hmass
  have hzero : minEntropy p C = 0 := by rw [minEntropy_eq_log_minMoment hp' C, hone]; simp
  apply le_antisymm (minEntropy_tensor_le hp' C D)
  rw [hzero, zero_add]
  exact minEntropy_tensor_ge_partner C D hp hp'

private theorem bounded_moments {I O : Basis} (C : Channel I O) {p : ℝ} (hp : 1 < p) :
    BddAbove {m | AttainsMoment p C m} := by
  refine ⟨1, ?_⟩
  rintro m ⟨ρ,σ,_,rfl⟩
  rw [← σ.total]
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (σ.nonneg i)
    ((Finset.single_le_sum (f := σ.w) (fun j _ => σ.nonneg j) (Finset.mem_univ i)).trans_eq σ.total) hp.le

private theorem finite_moments_nonempty {I O : Basis} (C : Channel I O) (p : ℝ) :
    {m | AttainsMoment p C m}.Nonempty := by
  let ρ := defaultState I
  obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I := O) (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  exact ⟨_,ρ,σ,hσ.symm,rfl⟩

/-- Convexity above one transports an upper bound for the output moment. -/
theorem maxMoment_tensor_le_partner {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    {p : ℝ} (hp : 1 < p) :
    maxMoment p (C.tensor D) ≤ maxMoment p D := by
  let f := fun x : ℝ => -x
  have hc : ConcaveMoment f p := by
    intro I κ _ ρ σ a ha hs hm
    simpa only [f, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using
      (show -(∑ i, a i * RenyiBounds.moment p (σ i).w) ≤ -(RenyiBounds.moment p ρ.w) from
        neg_le_neg (moment_mixture_upper hp.le ρ σ a ha hs hm))
  have hD (v : J.ι → ℂ) : SpectralBound (I := B) f p (-maxMoment p D)
      (D.apply (vecMulVec v (star v))) :=
    partner_bound_of_normalized D (fun ρ σ hv =>
      neg_le_neg (le_csSup (bounded_moments D hp) (show AttainsMoment p D _ from ⟨ρ,σ,hv,rfl⟩))) v
  have pureUpper (ρ : SpectralState (I.prod J)) (σ : SpectralState (O.prod B))
      (hρ : ρ.IsPure) (hout : (C.tensor D).apply ρ.matrix = σ.matrix) :
      RenyiBounds.moment p σ.w ≤ maxMoment p D := by
    obtain ⟨ψ,hψ⟩ := pure_as_vector ρ hρ
    have hb := tensor_pure_bound (show p ≠ 0 by linarith) hc C D ψ hD
    rw [← hψ, hout] at hb
    exact neg_le_neg_iff.mp (bound_normalized (f := f) σ hb)
  apply csSup_le (finite_moments_nonempty _ _)
  rintro m ⟨ρ,σ,hout,rfl⟩
  exact moment_upper_of_pure hp.le (C.tensor D) pureUpper ρ σ hout

theorem minEntropy_tensor_ge_partner_above_one {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    {p : ℝ} (hp : 1 < p) : minEntropy p D ≤ minEntropy p (C.tensor D) := by
  rw [minEntropy_eq_log_maxMoment hp D, minEntropy_eq_log_maxMoment hp (C.tensor D)]
  apply div_le_div_of_nonpos_of_le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp.le) (Real.log_nonneg (by norm_num)))
  exact Real.log_le_log (maxMoment_pos hp _) (maxMoment_tensor_le_partner C D hp)

theorem pure_output_strong_additivity_above_one {I O J B : Basis} (C : Channel I O) (D : Channel J B)
    (pureOutput : ∃ (ρ : SpectralState I) (σ : SpectralState O),
      C.apply ρ.matrix = σ.matrix ∧ σ.IsPure) {p : ℝ} (hp : 1 < p) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  obtain ⟨ρ,σ,hout,i,hi⟩ := pureOutput
  have hσ : RenyiBounds.moment p σ.w = 1 := by
    simp [RenyiBounds.moment, hi, apply_ite (fun x : ℝ => x^p), Real.zero_rpow (show p ≠ 0 by linarith)]
  have hC : maxMoment p C = 1 := by
    have h : AttainsMoment p C 1 := ⟨ρ,σ,hout,hσ⟩
    refine le_antisymm (csSup_le ⟨_,h⟩ ?_) (le_csSup (bounded_moments C hp) h)
    rintro m ⟨ξ,τ,_,rfl⟩
    rw [← τ.total]
    exact Finset.sum_le_sum fun j _ => Real.rpow_le_self_of_le_one (τ.nonneg j)
      ((Finset.single_le_sum (f := τ.w) (fun j _ => τ.nonneg j) (Finset.mem_univ j)).trans_eq τ.total) hp.le
  have hT : maxMoment p (C.tensor D) = maxMoment p D := by
    apply le_antisymm (maxMoment_tensor_le_partner C D hp)
    apply csSup_le (finite_moments_nonempty D p)
    rintro m ⟨ξ,τ,hξ,rfl⟩
    apply le_csSup (bounded_moments _ hp)
    refine ⟨ρ.tensor ξ, σ.tensor τ, ?_, ?_⟩
    · rw [SpectralState.tensor_matrix, Channel.tensor_apply, hout, hξ, SpectralState.tensor_matrix]
    · change RenyiBounds.moment p (fun ij : O.ι × B.ι => σ.w ij.1 * τ.w ij.2) = _
      rw [RenyiBounds.moment_prod p σ.nonneg τ.nonneg, hσ, one_mul]
  rw [minEntropy_eq_log_maxMoment hp (C.tensor D), minEntropy_eq_log_maxMoment hp C,
    minEntropy_eq_log_maxMoment hp D, hT, hC, Real.log_one, zero_div, zero_add]

end Renyi.PureOutput
