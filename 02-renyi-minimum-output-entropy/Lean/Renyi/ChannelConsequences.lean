import Renyi.EntropyBounds
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-!
# Finite Kraus channels and the channel-level implications

States are parametrized by a unitary eigenbasis and a probability list, so zero
eigenvalues are allowed. A channel carries actual complex Kraus matrices and the
trace-preservation identity. Tensor products and sequential composition are
constructed from those matrices.

The tensor-power result is conditional on additivity against channels of bounded
output dimension. It does not assume or prove the unrestricted block inequality.
-/
namespace RenyiChannels
open scoped BigOperators Kronecker Matrix ComplexOrder
open Matrix

/-- A fixed finite nonempty coordinate set. -/
structure Basis where
  ι : Type
  [finite : Fintype ι]
  [eqDec : DecidableEq ι]
  [nonempty : Nonempty ι]

attribute [instance] Basis.finite Basis.eqDec Basis.nonempty

abbrev Basis.prod (I J : Basis) : Basis where
  ι := I.ι × J.ι

def Basis.dim (I : Basis) := Fintype.card I.ι

theorem Basis.dim_prod (I J : Basis) : (I.prod J).dim = I.dim * J.dim := by
  exact Fintype.card_prod _ _

/-- An operator-sum representation of a finite-dimensional quantum channel. -/
structure Channel (I O : Basis) where
  env : Basis
  K : env.ι → Matrix O.ι I.ι ℂ
  complete : ∑ k, (K k)ᴴ * K k = 1

noncomputable def Channel.apply {I O : Basis} (C : Channel I O)
    (ρ : Matrix I.ι I.ι ℂ) : Matrix O.ι O.ι ℂ := ∑ k, C.K k * ρ * (C.K k)ᴴ

private theorem pair_sum {i j m n m' n' : Type} [Fintype i] [Fintype j]
    (A : i → Matrix m n ℂ) (B : j → Matrix m' n' ℂ) :
    (∑ t : i × j, A t.1 ⊗ₖ B t.2) = (∑ k, A k) ⊗ₖ (∑ l, B l) := by
  ext ⟨r,s⟩ ⟨c,d⟩
  simp [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def Channel.tensor {I O J P : Basis} (C : Channel I O) (D : Channel J P) :
    Channel (I.prod J) (O.prod P) where
  env := C.env.prod D.env
  K := fun k => C.K k.1 ⊗ₖ D.K k.2
  complete := by
    change (∑ k : C.env.ι × D.env.ι, (C.K k.1 ⊗ₖ D.K k.2)ᴴ * (C.K k.1 ⊗ₖ D.K k.2)) = 1
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [pair_sum (fun i => (C.K i)ᴴ * C.K i) (fun j => (D.K j)ᴴ * D.K j),
      C.complete, D.complete, Matrix.one_kronecker_one]

theorem Channel.tensor_apply {I O J P : Basis} (C : Channel I O) (D : Channel J P)
    (ρ : Matrix I.ι I.ι ℂ) (σ : Matrix J.ι J.ι ℂ) :
    (C.tensor D).apply (ρ ⊗ₖ σ) = (C.apply ρ) ⊗ₖ (D.apply σ) := by
  change (∑ k : C.env.ι × D.env.ι, (C.K k.1 ⊗ₖ D.K k.2) * (ρ ⊗ₖ σ) *
    (C.K k.1 ⊗ₖ D.K k.2)ᴴ) = _
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  exact pair_sum (fun i => C.K i * ρ * (C.K i)ᴴ) (fun j => D.K j * σ * (D.K j)ᴴ)

/-- Sequential composition, with one Kraus operator per ordered pair. -/
noncomputable def Channel.comp {I O P : Basis} (D : Channel O P) (C : Channel I O) :
    Channel I P where
  env := C.env.prod D.env
  K := fun k => D.K k.2 * C.K k.1
  complete := by
    change (∑ k : C.env.ι × D.env.ι, (D.K k.2 * C.K k.1)ᴴ * (D.K k.2 * C.K k.1)) = 1
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i, (C.K i)ᴴ * (∑ j, (D.K j)ᴴ * D.K j) * C.K i := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by rw [D.complete]; simpa using C.complete

theorem Channel.comp_apply {I O P : Basis} (D : Channel O P) (C : Channel I O)
    (ρ : Matrix I.ι I.ι ℂ) : (D.comp C).apply ρ = D.apply (C.apply ρ) := by
  change (∑ k : C.env.ι × D.env.ι,
    (D.K k.2 * C.K k.1) * ρ * (D.K k.2 * C.K k.1)ᴴ) = _
  simp only [Fintype.sum_prod_type, Channel.apply, Matrix.conjTranspose_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  exact Finset.sum_comm

theorem Channel.preserves_trace {I O : Basis} (C : Channel I O) (ρ : Matrix I.ι I.ι ℂ) :
    (C.apply ρ).trace = ρ.trace := by
  unfold Channel.apply
  simp only [Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_cycle (C.K _) ρ _]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, C.complete, Matrix.one_mul]

theorem Channel.preserves_positive {I O : Basis} (C : Channel I O)
    {ρ : Matrix I.ι I.ι ℂ} (h : ρ.PosSemidef) : (C.apply ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => h.mul_mul_conjTranspose_same (C.K i)

/-- A density matrix with a chosen spectral decomposition. -/
structure SpectralState (I : Basis) where
  U : Matrix I.ι I.ι ℂ
  unitary : Uᴴ * U = 1
  w : I.ι → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

noncomputable def SpectralState.matrix {I : Basis} (ρ : SpectralState I) :
    Matrix I.ι I.ι ℂ := ρ.U * Matrix.diagonal (fun i => (ρ.w i : ℂ)) * ρ.Uᴴ

/-- Every positive semidefinite, trace-one matrix has a witness, including
states with a nontrivial kernel. -/
theorem SpectralState.exists_of_density {I : Basis} (A : Matrix I.ι I.ι ℂ)
    (hA : A.PosSemidef) (ht : A.trace = 1) : ∃ ρ : SpectralState I, ρ.matrix = A := by
  let U := hA.isHermitian.eigenvectorUnitary
  have hs := hA.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht
  have hs' : ∑ i, hA.isHermitian.eigenvalues i = 1 := by
    simpa using congrArg Complex.re hs
  let ρ : SpectralState I :=
    ⟨(U : Matrix I.ι I.ι ℂ), Unitary.coe_star_mul_self U,
      hA.isHermitian.eigenvalues, hA.eigenvalues_nonneg, hs'⟩
  exact ⟨ρ, hA.isHermitian.spectral_theorem.symm⟩

theorem SpectralState.matrix_trace {I : Basis} (ρ : SpectralState I) : ρ.matrix.trace = 1 := by
  rw [SpectralState.matrix, Matrix.trace_mul_cycle, ρ.unitary, Matrix.one_mul,
    Matrix.trace_diagonal, ← Complex.ofReal_sum, ρ.total, Complex.ofReal_one]

theorem SpectralState.matrix_positive {I : Basis} (ρ : SpectralState I) : ρ.matrix.PosSemidef :=
  (Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (ρ.nonneg i))).mul_mul_conjTranspose_same ρ.U

noncomputable def SpectralState.tensor {I J : Basis} (ρ : SpectralState I) (σ : SpectralState J) :
    SpectralState (I.prod J) where
  U := ρ.U ⊗ₖ σ.U
  unitary := by rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ρ.unitary, σ.unitary, Matrix.one_kronecker_one]
  w := fun ij => ρ.w ij.1 * σ.w ij.2
  nonneg := fun ij => mul_nonneg (ρ.nonneg _) (σ.nonneg _)
  total := by
    change (∑ ij : I.ι × J.ι, ρ.w ij.1 * σ.w ij.2) = 1
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, σ.total, ρ.total]

theorem SpectralState.tensor_matrix {I J : Basis} (ρ : SpectralState I) (σ : SpectralState J) :
    (ρ.tensor σ).matrix = ρ.matrix ⊗ₖ σ.matrix := by
  simp only [SpectralState.matrix, SpectralState.tensor, Matrix.mul_kronecker_mul,
    Matrix.diagonal_kronecker_diagonal, Matrix.conjTranspose_kronecker, Complex.ofReal_mul]

/-- An entropy value realized by a normalized input and the spectrum of its output. -/
def Attains {I O : Basis} (p : ℝ) (C : Channel I O) (s : ℝ) : Prop :=
  ∃ (ρ : SpectralState I) (σ : SpectralState O),
    C.apply ρ.matrix = σ.matrix ∧ RenyiBounds.entropy p σ.w = s

/-- Optimization over all input states, including entangled joint inputs. -/
noncomputable def minEntropy {I O : Basis} (p : ℝ) (C : Channel I O) : ℝ :=
  sInf {s | Attains p C s}

theorem attains_tensor {I O J P : Basis} {p a b : ℝ} {C : Channel I O} {D : Channel J P}
    (hC : Attains p C a) (hD : Attains p D b) : Attains p (C.tensor D) (a+b) := by
  obtain ⟨ρ, σ, h, rfl⟩ := hC
  obtain ⟨τ, ω, h', rfl⟩ := hD
  refine ⟨ρ.tensor τ, σ.tensor ω, ?_, ?_⟩
  · rw [SpectralState.tensor_matrix, Channel.tensor_apply, h, h', SpectralState.tensor_matrix]
  · exact RenyiBounds.entropy_prod p σ.nonneg ω.nonneg σ.total ω.total

private theorem output_exists {I O : Basis} (p : ℝ) (C : Channel I O) :
    ∃ s, Attains p C s := by
  classical
  let i : I.ι := Classical.choice I.nonempty
  let ρ : SpectralState I := {
    U := 1
    unitary := by simp
    w := fun j => if j = i then 1 else 0
    nonneg := fun j => by split <;> norm_num
    total := by simp }
  obtain ⟨σ, hσ⟩ := SpectralState.exists_of_density (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  exact ⟨RenyiBounds.entropy p σ.w, ρ, σ, hσ.symm, rfl⟩

theorem SpectralState.one_le_moment {O : Basis} (σ : SpectralState O) {p : ℝ} (hp : p ≤ 1) :
    1 ≤ RenyiBounds.moment p σ.w := by
  rw [← σ.total]
  exact Finset.sum_le_sum fun i _ => Real.self_le_rpow_of_le_one (σ.nonneg i)
    ((Finset.single_le_sum (f := σ.w) (fun j _ => σ.nonneg j) (Finset.mem_univ i)).trans_eq σ.total) hp

theorem SpectralState.entropy_nonneg {O : Basis} (σ : SpectralState O) {p : ℝ} (hp : p < 1) :
    0 ≤ RenyiBounds.entropy p σ.w := by
  exact div_nonneg (div_nonneg (Real.log_nonneg (σ.one_le_moment hp.le))
    (sub_nonneg.mpr hp.le)) (Real.log_nonneg (by norm_num))

private theorem values_bdd {I O : Basis} {p : ℝ} (hp : p < 1) (C : Channel I O) :
    BddBelow {s | Attains p C s} := by
  refine ⟨0, ?_⟩
  rintro s ⟨ρ, σ, _, rfl⟩
  exact σ.entropy_nonneg hp

/-- The attainable output entropies depend only on the channel's action,
independently of its choice of Kraus representation. -/
theorem minEntropy_congr {I O : Basis} (p : ℝ) {C D : Channel I O}
    (h : ∀ X, C.apply X = D.apply X) : minEntropy p C = minEntropy p D := by
  unfold minEntropy
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, Attains, h]

theorem attains_after_preprocessing {I O P : Basis} {p s : ℝ}
    (D : Channel O P) (C : Channel I O) (h : Attains p (D.comp C) s) :
    Attains p D s := by
  obtain ⟨ρ, σ, h, hs⟩ := h
  obtain ⟨τ, hτ⟩ := SpectralState.exists_of_density (C.apply ρ.matrix)
    (C.preserves_positive ρ.matrix_positive) ((C.preserves_trace _).trans ρ.matrix_trace)
  exact ⟨τ, σ, by rw [hτ, ← Channel.comp_apply, h], hs⟩

theorem minEntropy_preprocessing {I O P : Basis} {p : ℝ} (hp : p < 1)
    (D : Channel O P) (C : Channel I O) : minEntropy p D ≤ minEntropy p (D.comp C) :=
  le_csInf (output_exists p _) fun _ hs => csInf_le (values_bdd hp D) (attains_after_preprocessing D C hs)

/-- Product inputs give the unconditional upper bound at orders below one.
Passing through two infima avoids an assumption that minimizers exist. -/
theorem minEntropy_tensor_le {I O J P : Basis} {p : ℝ} (hp : p < 1)
    (C : Channel I O) (D : Channel J P) :
    minEntropy p (C.tensor D) ≤ minEntropy p C + minEntropy p D := by
  have hab (a b : ℝ) (ha : Attains p C a) (hb : Attains p D b) :
      minEntropy p (C.tensor D) ≤ a+b :=
    csInf_le (values_bdd hp _) (attains_tensor ha hb)
  have hD (a : ℝ) (ha : Attains p C a) :
      minEntropy p (C.tensor D) - a ≤ minEntropy p D := by
    apply le_csInf (output_exists p D)
    intro b hb
    linarith [hab a b ha hb]
  have hC : minEntropy p (C.tensor D) - minEntropy p D ≤ minEntropy p C := by
    apply le_csInf (output_exists p C)
    intro a ha
    linarith [hD a ha]
  linarith

/-- Exactly the remaining obligation in the triangular reduction: prove a lower
bound for each actual joint output. -/
theorem tensor_additive_iff {I O J P : Basis} {p : ℝ} (hp : p < 1)
    (C : Channel I O) (D : Channel J P) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D ↔
      ∀ s, Attains p (C.tensor D) s → minEntropy p C + minEntropy p D ≤ s := by
  constructor
  · intro h s hs
    rw [← h]
    exact csInf_le (values_bdd hp _) hs
  · intro lower
    exact le_antisymm (minEntropy_tensor_le hp C D) (le_csInf (output_exists p _) lower)

/-- The minimum output power sum in the regime below one. -/
def AttainsMoment {I O : Basis} (p : ℝ) (C : Channel I O) (m : ℝ) : Prop :=
  ∃ (ρ : SpectralState I) (σ : SpectralState O),
    C.apply ρ.matrix = σ.matrix ∧ RenyiBounds.moment p σ.w = m

noncomputable def minMoment {I O : Basis} (p : ℝ) (C : Channel I O) : ℝ :=
  sInf {m | AttainsMoment p C m}

private theorem moment_exists {I O : Basis} (p : ℝ) (C : Channel I O) :
    ∃ m, AttainsMoment p C m := by
  obtain ⟨s, ρ, σ, h, _⟩ := output_exists p C
  exact ⟨_, ρ, σ, h, rfl⟩

private theorem all_moments_ge_one {I O : Basis} {p : ℝ} (hp : p < 1)
    (C : Channel I O) {m : ℝ} (h : AttainsMoment p C m) : 1 ≤ m := by
  obtain ⟨ρ, σ, _, rfl⟩ := h
  exact σ.one_le_moment hp.le

theorem minMoment_ge_one {I O : Basis} {p : ℝ} (hp : p < 1) (C : Channel I O) :
    1 ≤ minMoment p C := le_csInf (moment_exists p C) (fun _ => all_moments_ge_one hp C)

theorem minEntropy_eq_log_minMoment {I O : Basis} {p : ℝ} (hp : p < 1) (C : Channel I O) :
    minEntropy p C = Real.log (minMoment p C) / ((1-p)*Real.log 2) := by
  let k := (1-p)*Real.log 2
  have hk : 0 < k := mul_pos (sub_pos.mpr hp) (Real.log_pos (by norm_num))
  have hτ : 0 < minMoment p C := lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp C)
  have hb : BddBelow {m | AttainsMoment p C m} := ⟨1, fun _ => all_moments_ge_one hp C⟩
  have convertEntropy (σ : SpectralState O) :
      RenyiBounds.entropy p σ.w = Real.log (RenyiBounds.moment p σ.w) / k := by
    exact div_div _ _ _
  have hlow : Real.log (minMoment p C) / k ≤ minEntropy p C := by
    apply le_csInf (output_exists p C)
    rintro s ⟨ρ, σ, h, rfl⟩
    rw [convertEntropy]
    exact div_le_div_of_nonneg_right (Real.log_le_log hτ
      (csInf_le hb (show AttainsMoment p C _ from ⟨ρ, σ, h, rfl⟩))) hk.le
  have hhigh : Real.exp (minEntropy p C * k) ≤ minMoment p C := by
    apply le_csInf (moment_exists p C)
    rintro m ⟨ρ, σ, h, rfl⟩
    have hbound := csInf_le (values_bdd hp C) (show Attains p C _ from ⟨ρ, σ, h, rfl⟩)
    have hlog := (le_div_iff₀ hk).mp (hbound.trans_eq (convertEntropy σ))
    exact (Real.exp_le_exp.mpr hlog).trans_eq
      (Real.exp_log (RenyiBounds.moment_pos σ.nonneg σ.total))
  have h := Real.log_le_log (Real.exp_pos _) hhigh
  rw [Real.log_exp] at h
  exact le_antisymm ((le_div_iff₀ hk).mpr h) hlow

/-- For actual Kraus channels at orders below one, strong/pairwise entropy
additivity is equivalent pointwise to multiplicativity of their minimum power
sums. Both minima are defined by infima over all states. -/
theorem tensor_additive_iff_moment_multiplicative {I O J P : Basis} {p : ℝ} (hp : p < 1)
    (C : Channel I O) (D : Channel J P) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D ↔
      minMoment p (C.tensor D) = minMoment p C * minMoment p D := by
  have pos {X Y : Basis} (E : Channel X Y) : 0 < minMoment p E :=
    lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp E)
  have hk : 0 < (1-p)*Real.log 2 := mul_pos (sub_pos.mpr hp) (Real.log_pos (by norm_num))
  rw [minEntropy_eq_log_minMoment hp (C.tensor D), minEntropy_eq_log_minMoment hp C,
    minEntropy_eq_log_minMoment hp D, ← add_div, ← Real.log_mul (pos C).ne' (pos D).ne',
    div_left_inj' hk.ne']
  exact ⟨fun h => Real.log_injOn_pos (Set.mem_Ioi.mpr (pos _))
    (Set.mem_Ioi.mpr (mul_pos (pos C) (pos D))) h, congrArg Real.log⟩

/-- Above one the same optimization uses the maximum output power sum. -/
noncomputable def maxMoment {I O : Basis} (p : ℝ) (C : Channel I O) : ℝ :=
  sSup {m | AttainsMoment p C m}

private theorem moment_sup_bdd {I O : Basis} {p : ℝ} (hp : 1 < p) (C : Channel I O) :
    BddAbove {m | AttainsMoment p C m} := by
  refine ⟨1, ?_⟩
  rintro m ⟨ρ, σ, _, rfl⟩
  rw [← σ.total]
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_self_of_le_one (σ.nonneg i)
    ((Finset.single_le_sum (f := σ.w) (fun j _ => σ.nonneg j) (Finset.mem_univ i)).trans_eq σ.total) hp.le

theorem maxMoment_pos {I O : Basis} {p : ℝ} (hp : 1 < p) (C : Channel I O) :
    0 < maxMoment p C := by
  obtain ⟨m, hm⟩ := moment_exists p C
  have hsup := le_csSup (moment_sup_bdd hp C) hm
  obtain ⟨ρ, σ, _, rfl⟩ := hm
  exact (RenyiBounds.moment_pos σ.nonneg σ.total).trans_le hsup

theorem minEntropy_eq_log_maxMoment {I O : Basis} {p : ℝ} (hp : 1 < p) (C : Channel I O) :
    minEntropy p C = Real.log (maxMoment p C) / ((1-p)*Real.log 2) := by
  let k := (1-p)*Real.log 2
  have hk : k < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hp) (Real.log_pos (by norm_num))
  have convertEntropy (σ : SpectralState O) :
      RenyiBounds.entropy p σ.w = Real.log (RenyiBounds.moment p σ.w) / k := div_div _ _ _
  have hlowPoint (s : ℝ) (hs : Attains p C s) : Real.log (maxMoment p C) / k ≤ s := by
    obtain ⟨ρ, σ, h, rfl⟩ := hs
    rw [convertEntropy]
    exact div_le_div_of_nonpos_of_le hk.le (Real.log_le_log (RenyiBounds.moment_pos σ.nonneg σ.total)
      (le_csSup (moment_sup_bdd hp C) (show AttainsMoment p C _ from ⟨ρ, σ, h, rfl⟩)))
  have hb : BddBelow {s | Attains p C s} := ⟨_, hlowPoint⟩
  have hhigh : maxMoment p C ≤ Real.exp (minEntropy p C * k) := by
    apply csSup_le (moment_exists p C)
    rintro m ⟨ρ, σ, h, rfl⟩
    have hbound := csInf_le hb (show Attains p C _ from ⟨ρ, σ, h, rfl⟩)
    have hlog := (le_div_iff_of_neg hk).mp (hbound.trans_eq (convertEntropy σ))
    exact (Real.exp_log (RenyiBounds.moment_pos σ.nonneg σ.total)).symm.trans_le
      (Real.exp_le_exp.mpr hlog)
  have h := Real.log_le_log (maxMoment_pos hp C) hhigh
  rw [Real.log_exp] at h
  exact le_antisymm ((le_div_iff_of_neg hk).mpr h) (le_csInf (output_exists p C) hlowPoint)

/-- The maximal output Schatten p-norm, expressed through its power sum. -/
noncomputable def maxOutputNorm {I O : Basis} (p : ℝ) (C : Channel I O) : ℝ :=
  (maxMoment p C) ^ p⁻¹

theorem tensor_additive_iff_maxOutputNorm_multiplicative {I O J P : Basis} {p : ℝ} (hp : 1 < p)
    (C : Channel I O) (D : Channel J P) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D ↔
      maxOutputNorm p (C.tensor D) = maxOutputNorm p C * maxOutputNorm p D := by
  have ppos := zero_lt_one.trans hp
  have hC := maxMoment_pos hp C
  have hD := maxMoment_pos hp D
  have hT := maxMoment_pos hp (C.tensor D)
  have hk : (1-p)*Real.log 2 < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hp) (Real.log_pos (by norm_num))
  rw [minEntropy_eq_log_maxMoment hp (C.tensor D), minEntropy_eq_log_maxMoment hp C,
    minEntropy_eq_log_maxMoment hp D, ← add_div, ← Real.log_mul hC.ne' hD.ne',
    div_left_inj' hk.ne]
  unfold maxOutputNorm
  rw [← Real.mul_rpow hC.le hD.le]
  constructor
  · intro h
    exact congrArg (fun x : ℝ => x ^ p⁻¹)
      (Real.log_injOn_pos (Set.mem_Ioi.mpr hT) (Set.mem_Ioi.mpr (mul_pos hC hD)) h)
  · intro h
    have hr := congrArg (fun x : ℝ => x ^ p) h
    simp only [Real.rpow_inv_rpow hT.le ppos.ne', Real.rpow_inv_rpow (mul_nonneg hC.le hD.le) ppos.ne'] at hr
    exact congrArg Real.log hr

/-- The index counts copies beyond the first, so the zero case is exactly one
copy. Output dimension is part of the recursively constructed channel. -/
def Basis.copies (O : Basis) : ℕ → Basis
  | 0 => O
  | n+1 => O.prod (O.copies n)

noncomputable def Channel.copies {I O : Basis} (C : Channel I O) :
    (n : ℕ) → Channel (I.copies n) (O.copies n)
  | 0 => C
  | n+1 => C.tensor (C.copies n)

theorem Basis.dim_copies (O : Basis) (n : ℕ) : (O.copies n).dim = O.dim ^ (n+1) := by
  induction n with
  | zero => simp [Basis.copies]
  | succ n ih => simpa only [Basis.copies, Basis.dim_prod, ih] using (pow_succ' O.dim (n+1)).symm

/-- Corollary 5.9's induction, conditional on Proposition 5.8's channel estimate
for every partner of output dimension at most 2^(N+1). All powers through
N+2 copies are covered in positive indexing. -/
theorem minEntropy_tensor_powers {I O : Basis} (p : ℝ) (C : Channel I O)
    (hO : O.dim = 2) (N : ℕ)
    (boundedPair : ∀ (J P : Basis) (D : Channel J P), P.dim ≤ 2^(N+1) →
      minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D)
    (k : ℕ) (hk : k ≤ N+1) :
    minEntropy p (C.copies k) = ((k+1 : ℕ) : ℝ) * minEntropy p C := by
  induction k with
  | zero =>
    simp only [Channel.copies, Nat.zero_add, Nat.cast_one, one_mul]
    rfl
  | succ k ih =>
    have hkn : k ≤ N := Nat.le_of_succ_le_succ hk
    have hdim : (O.copies k).dim ≤ 2^(N+1) := by
      rw [Basis.dim_copies, hO]
      exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hkn)
    change minEntropy p (C.tensor (C.copies k)) = _
    rw [boundedPair _ _ _ hdim, ih (Nat.le_trans hkn (Nat.le_succ _))]
    push_cast
    ring

private theorem row_sum_norm {O : Basis} {V : Matrix O.ι O.ι ℂ} (h : V * Vᴴ = 1) (i : O.ι) :
    ∑ j, ‖V i j‖^2 = 1 := by
  have H := congrArg (fun A : Matrix O.ι O.ι ℂ => (A i i).re) h
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at H
  exact H

private theorem col_sum_norm {O : Basis} {V : Matrix O.ι O.ι ℂ} (h : Vᴴ * V = 1) (j : O.ι) :
    ∑ i, ‖V i j‖^2 = 1 := by
  have H := congrArg (fun A : Matrix O.ι O.ι ℂ => (A j j).re) h
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow] at H
  exact H

private theorem diag_decomp {O : Basis} (V : Matrix O.ι O.ι ℂ) (w : O.ι → ℝ) (i : O.ι) :
    ((V * diagonal (fun j => (w j : ℂ)) * Vᴴ) i i).re = ∑ j, ‖V i j‖ ^ 2 * w j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm]
  simp [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

private theorem eigendiag {O : Basis} (ρ : SpectralState O) :
    ρ.Uᴴ * ρ.matrix * ρ.U = diagonal (fun j => (ρ.w j : ℂ)) := by
  rw [SpectralState.matrix, Matrix.mul_assoc _ _ ρ.U, Matrix.mul_assoc _ _ ρ.U, ρ.unitary,
    Matrix.mul_one, ← Matrix.mul_assoc, ρ.unitary, Matrix.one_mul]

private theorem change_eigenbasis {O : Basis} (ρ σ : SpectralState O) :
    ρ.Uᴴ * σ.matrix * ρ.U =
    (ρ.Uᴴ * σ.U) * diagonal (fun j => (σ.w j : ℂ)) * (ρ.Uᴴ * σ.U)ᴴ := by
  simp [SpectralState.matrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Finite spectral Jensen for any concave real function on the positive ray. -/
theorem spectral_jensen {O : Basis} {κ : Type} [Fintype κ] {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (ρ : SpectralState O) (σ : κ → SpectralState O) (a : κ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (hm : ρ.matrix = ∑ i, a i • (σ i).matrix) :
    ∑ i, a i * ∑ j, f ((σ i).w j) ≤ ∑ k, f (ρ.w k) := by
  classical
  let V (i : κ) := ρ.Uᴴ * (σ i).U
  have hu (i : κ) : (V i)ᴴ * V i = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc ρ.U, mul_eq_one_comm.mp ρ.unitary, Matrix.one_mul, (σ i).unitary]
  have hrow (i : κ) (k : O.ι) : ∑ j, ‖V i k j‖^2 = 1 :=
    row_sum_norm (mul_eq_one_comm.mp (hu i)) k
  have hcol (i : κ) (j : O.ι) : ∑ k, ‖V i k j‖^2 = 1 := col_sum_norm (hu i) j
  have diagEq (k : O.ι) : ρ.w k = ∑ i, a i * ∑ j, ‖V i k j‖^2 * (σ i).w j := by
    have h := eigendiag ρ
    rw [hm, Matrix.mul_sum, Matrix.sum_mul] at h
    have h' := congrArg (fun A : Matrix O.ι O.ι ℂ => (A k k).re) h.symm
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, Complex.ofReal_re, Complex.re_sum, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h'
    simpa only [change_eigenbasis, diag_decomp, V] using h'
  have bound (k : O.ι) :
      ∑ i, a i * ∑ j, ‖V i k j‖^2 * f ((σ i).w j) ≤ f (ρ.w k) := by
    let b (ij : κ × O.ι) := a ij.1 * ‖V ij.1 k ij.2‖^2
    have sb : ∑ ij, b ij = 1 := by
      simp [b, Fintype.sum_prod_type, ← Finset.mul_sum, hrow, hs]
    have hj := hf.le_map_sum
      (fun ij (_ : ij ∈ Finset.univ) => show 0 ≤ b ij from mul_nonneg (ha _) (sq_nonneg _))
      sb (fun (ij : κ × O.ι) (_ : ij ∈ Finset.univ) => (σ ij.1).nonneg ij.2)
    rw [diagEq]
    simpa only [b, Fintype.sum_prod_type, smul_eq_mul, mul_assoc, ← Finset.mul_sum] using hj
  calc
    _ = ∑ k, ∑ i, a i * ∑ j, ‖V i k j‖^2 * f ((σ i).w j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hcol, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => bound k


/-- Trace-power concavity for finite probabilistic mixtures, with each matrix
and its probability list related by an actual unitary diagonalization. -/
theorem moment_mixture {O : Basis} {κ : Type} [Fintype κ] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ρ : SpectralState O) (σ : κ → SpectralState O) (a : κ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (hm : ρ.matrix = ∑ i, a i • (σ i).matrix) :
    ∑ i, a i * RenyiBounds.moment p (σ i).w ≤ RenyiBounds.moment p ρ.w := spectral_jensen (Real.concaveOn_rpow hp hp') ρ σ a ha hs hm

/-- Trace-power convexity for finite probabilistic mixtures, with each matrix
and its probability list related by an actual unitary diagonalization. -/
theorem moment_mixture_upper {O : Basis} {κ : Type} [Fintype κ] {p : ℝ} (hp : 1 ≤ p)
    (ρ : SpectralState O) (σ : κ → SpectralState O) (a : κ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) (hm : ρ.matrix = ∑ i, a i • (σ i).matrix) :
    RenyiBounds.moment p ρ.w ≤ ∑ i, a i * RenyiBounds.moment p (σ i).w := by
  have h := spectral_jensen (convexOn_rpow hp).neg ρ σ a ha hs hm
  simpa only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff, RenyiBounds.moment] using h

/-- A normalized pure density matrix has one eigenvalue one and the rest zero. -/
def SpectralState.IsPure {I : Basis} (ρ : SpectralState I) : Prop :=
  ∃ i, ∀ j, ρ.w j = if j = i then 1 else 0

noncomputable def SpectralState.atom {I : Basis} (ρ : SpectralState I) (i : I.ι) : SpectralState I where
  U := ρ.U
  unitary := ρ.unitary
  w := fun j => if j = i then 1 else 0
  nonneg := fun j => by split <;> norm_num
  total := by simp

theorem SpectralState.atom_pure {I : Basis} (ρ : SpectralState I) (i : I.ι) : (ρ.atom i).IsPure :=
  ⟨i, fun _ => rfl⟩

theorem SpectralState.matrix_eq_atom_sum {I : Basis} (ρ : SpectralState I) :
    ρ.matrix = ∑ i, ρ.w i • (ρ.atom i).matrix := by
  have hd : diagonal (fun i => (ρ.w i : ℂ)) =
      ∑ i, ρ.w i • diagonal (fun j => (if j = i then 1 else 0 : ℂ)) := by
    ext j k
    by_cases hj : j = k
    · subst k
      simp [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    · simp [hj, Matrix.sum_apply, Matrix.smul_apply]
  unfold SpectralState.matrix
  rw [hd, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [SpectralState.atom, apply_ite Complex.ofReal]

theorem Channel.apply_mixture {I O : Basis} {κ : Type} [Fintype κ]
    (C : Channel I O) (a : κ → ℝ) (X : κ → Matrix I.ι I.ι ℂ) :
    C.apply (∑ i, a i • X i) = ∑ i, a i • C.apply (X i) := by
  simp only [Channel.apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum]
  exact Finset.sum_comm

/-- A lower bound for the power sum on pure-input outputs extends to every
density matrix through its spectral decomposition. -/
theorem moment_lower_of_pure {I O : Basis} {p l : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (C : Channel I O) (pureLower : ∀ (ρ : SpectralState I) (σ : SpectralState O),
      ρ.IsPure → C.apply ρ.matrix = σ.matrix → l ≤ RenyiBounds.moment p σ.w)
    (ρ : SpectralState I) (σ : SpectralState O) (h : C.apply ρ.matrix = σ.matrix) :
    l ≤ RenyiBounds.moment p σ.w := by
  classical
  have ex (i : I.ι) : ∃ τ : SpectralState O, τ.matrix = C.apply (ρ.atom i).matrix :=
    SpectralState.exists_of_density _ (C.preserves_positive (ρ.atom i).matrix_positive)
      ((C.preserves_trace _).trans (ρ.atom i).matrix_trace)
  choose τ hτ using ex
  have hm : σ.matrix = ∑ i, ρ.w i • (τ i).matrix := by
    rw [← h, ρ.matrix_eq_atom_sum, C.apply_mixture]
    simp only [hτ]
  calc
    l = ∑ i, ρ.w i * l := by rw [← Finset.sum_mul, ρ.total, one_mul]
    _ ≤ ∑ i, ρ.w i * RenyiBounds.moment p (τ i).w := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pureLower (ρ.atom i) (τ i) (ρ.atom_pure _) (hτ i).symm) (ρ.nonneg i)
    _ ≤ _ := moment_mixture hp hp' σ τ ρ.w ρ.nonneg ρ.total hm

/-- An upper bound for the power sum on pure-input outputs extends to every
density matrix through its spectral decomposition. -/
theorem moment_upper_of_pure {I O : Basis} {p l : ℝ} (hp : 1 ≤ p)
    (C : Channel I O) (pureUpper : ∀ (ρ : SpectralState I) (σ : SpectralState O),
      ρ.IsPure → C.apply ρ.matrix = σ.matrix → RenyiBounds.moment p σ.w ≤ l)
    (ρ : SpectralState I) (σ : SpectralState O) (h : C.apply ρ.matrix = σ.matrix) :
    RenyiBounds.moment p σ.w ≤ l := by
  classical
  have ex (i : I.ι) : ∃ τ : SpectralState O, τ.matrix = C.apply (ρ.atom i).matrix :=
    SpectralState.exists_of_density _ (C.preserves_positive (ρ.atom i).matrix_positive)
      ((C.preserves_trace _).trans (ρ.atom i).matrix_trace)
  choose τ hτ using ex
  have hm : σ.matrix = ∑ i, ρ.w i • (τ i).matrix := by
    rw [← h, ρ.matrix_eq_atom_sum, C.apply_mixture]
    simp only [hτ]
  calc
    _ ≤ ∑ i, ρ.w i * RenyiBounds.moment p (τ i).w := moment_mixture_upper hp σ τ ρ.w ρ.nonneg ρ.total hm
    _ ≤ ∑ i, ρ.w i * l := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pureUpper (ρ.atom i) (τ i) (ρ.atom_pure _) (hτ i).symm) (ρ.nonneg i)
    _ = l := by rw [← Finset.sum_mul, ρ.total, one_mul]

/-- The last implication of the triangular reduction. The unformalized
input must supply two genuine branches for every pure joint input, the matrix
identity for their equally weighted mixture, and a power-sum bound for each
branch. Finite-mixture concavity and optimization are discharged here. -/
theorem tensor_additive_of_two_branches {I O J P : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel I O) (D : Channel J P)
    (split : ∀ (ρ : SpectralState (I.prod J)), ρ.IsPure →
      ∃ ω : Bool → SpectralState (O.prod P),
        (C.tensor D).apply ρ.matrix = ∑ i : Bool, (1/2 : ℝ) • (ω i).matrix ∧
        ∀ i, minMoment p C * minMoment p D ≤ RenyiBounds.moment p (ω i).w) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  apply (tensor_additive_iff hp' C D).mpr
  rintro s ⟨ρ, σ, h, rfl⟩
  have pureLower (ξ : SpectralState (I.prod J)) (τ : SpectralState (O.prod P)) (hξ : ξ.IsPure)
      (he : (C.tensor D).apply ξ.matrix = τ.matrix) :
      minMoment p C * minMoment p D ≤ RenyiBounds.moment p τ.w := by
    obtain ⟨ω, hm, hω⟩ := split ξ hξ
    let a (_ : Bool) : ℝ := 1/2
    have hsum : ∑ i : Bool, a i = 1 := by norm_num [a, Fintype.sum_bool]
    calc
      _ = ∑ i : Bool, a i * (minMoment p C * minMoment p D) := by
        rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i, a i * RenyiBounds.moment p (ω i).w :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hω i) (by norm_num [a])
      _ ≤ _ := moment_mixture hp.le hp'.le τ ω a (fun _ => by norm_num [a]) hsum (he.symm.trans hm)
  have hx := moment_lower_of_pure hp.le hp'.le (C.tensor D) pureLower ρ σ h
  rw [minEntropy_eq_log_minMoment hp' C, minEntropy_eq_log_minMoment hp' D, ← add_div,
    ← Real.log_mul (lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp' C)).ne'
      (lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp' D)).ne']
  change _ ≤ Real.log (RenyiBounds.moment p σ.w) / (1-p) / Real.log 2
  rw [div_div]
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (mul_pos (lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp' C))
      (lt_of_lt_of_le zero_lt_one (minMoment_ge_one hp' D))) hx)
    (mul_nonneg (sub_nonneg.mpr hp'.le) (Real.log_nonneg (by norm_num)))

end RenyiChannels

