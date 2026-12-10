import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Spectral Rényi entropy with base-two logarithms. A spectrum is indexed by a
finite type; zero eigenvalues are allowed. Orders zero, one and infinity use
separate definitions in the paper. -/
namespace RenyiBounds
open scoped BigOperators ComplexOrder

/-- Power sum of a finite list of eigenvalues. -/
noncomputable def moment {ι : Type*} [Fintype ι] (p : ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, w i ^ p

/-- Base-two Rényi entropy at a finite order different from one. -/
noncomputable def fromMoment (p t : ℝ) : ℝ := (Real.log t / (1-p)) / Real.log 2

noncomputable def entropy {ι : Type*} [Fintype ι] (p : ℝ) (w : ι → ℝ) : ℝ :=
  fromMoment p (moment p w)

theorem moment_pos {ι : Type*} [Fintype ι] {p : ℝ} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : 0 < moment p w := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! hn
    have hz : ∀ i, w i = 0 := fun i => le_antisymm (hn i) (hw i)
    simp [hz] at hs
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi p)
    (Finset.single_le_sum (f := fun j => w j ^ p)
      (fun j _ => Real.rpow_nonneg (hw j) _) (Finset.mem_univ i))

theorem moment_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    {w : ι → ℝ} {v : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) :
    moment p (fun ij : ι × κ => w ij.1 * v ij.2) = moment p w * moment p v := by
  classical
  simp only [moment, Fintype.sum_prod_type, Real.mul_rpow (hw _) (hv _)]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- The product-input entropy identity used in the unconditional additivity bound. -/
theorem entropy_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    {w : ι → ℝ} {v : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (sw : ∑ i, w i = 1) (sv : ∑ j, v j = 1) :
    entropy p (fun ij : ι × κ => w ij.1 * v ij.2) = entropy p w + entropy p v := by
  simp only [entropy, fromMoment, moment_prod p hw hv,
    Real.log_mul (moment_pos (p := p) hw sw).ne' (moment_pos (p := p) hv sv).ne']
  ring

private theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Any positive multiplicative lower bound on the moment gives the corresponding
additive lower bound on the entropy for orders below one. -/
theorem entropy_ge_of_moment_ge_mul {p t a b : ℝ} (hp : p < 1)
    (ha : 0 < a) (hb : 0 < b) (hm : a*b ≤ t) :
    fromMoment p a + fromMoment p b ≤ fromMoment p t := by
  have ht := Real.log_le_log (mul_pos ha hb) hm
  rw [Real.log_mul ha.ne' hb.ne'] at ht
  unfold fromMoment
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht (by linarith)) logTwo_pos.le

/-- The dimension-only endpoint bound in Section 4. The maximum eigenvalue can
be provided by any index realizing it. -/
theorem infinity_gap {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (j : ι) (hj : ∀ i, w i ≤ w j) :
    let sInf := -Real.log (w j) / Real.log 2
    0 ≤ entropy p w - sInf ∧
      entropy p w - sInf ≤ (Real.log (Fintype.card ι : ℝ) / (p-1)) / Real.log 2 := by
  classical
  dsimp only
  have hm : 0 < w j := by
    by_contra! h
    have hz : ∀ i, w i = 0 := fun i => le_antisymm ((hj i).trans h) (hw i)
    simp [hz] at hs
  have hD : 0 < (Fintype.card ι : ℝ) := by
    have : Nonempty ι := ⟨j⟩
    exact_mod_cast Fintype.card_pos
  have hDim : 1 ≤ (Fintype.card ι : ℝ) * w j := by
    calc
      1 = ∑ i, w i := hs.symm
      _ ≤ ∑ _i : ι, w j := Finset.sum_le_sum fun i _ => hj i
      _ = _ := by simp
  have hdimlog := Real.log_le_log zero_lt_one hDim
  rw [Real.log_one, Real.log_mul hD.ne' hm.ne'] at hdimlog
  have hmoment : moment p w ≤ (w j) ^ (p-1) := by
    calc
      moment p w ≤ ∑ i, (w j)^(p-1) * w i := by
        apply Finset.sum_le_sum
        intro i _
        calc
          w i ^ p = w i ^ (p-1) * w i := by
            simpa using Real.rpow_add_one' (hw i) (y := p-1) (by linarith)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hw i) (hj i) (by linarith)) (hw i)
      _ = _ := by rw [← Finset.mul_sum, hs, mul_one]
  have hlower : w j ^ p ≤ moment p w :=
    Finset.single_le_sum (f := fun i => w i ^ p)
      (fun i _ => Real.rpow_nonneg (hw i) _) (Finset.mem_univ j)
  have h1 := Real.log_le_log (moment_pos (p := p) hw hs) hmoment
  have h2 := Real.log_le_log (Real.rpow_pos_of_pos hm p) hlower
  rw [Real.log_rpow hm] at h1 h2
  have hden : 0 < p-1 := by linarith
  have hneg : 1-p = -(p-1) := by ring
  have hmdiv : Real.log (moment p w) / (p-1) ≤ Real.log (w j) :=
    (div_le_iff₀ hden).2 (by linarith)
  have hgap : entropy p w - (-Real.log (w j) / Real.log 2) =
      (-(Real.log (moment p w) / (p-1)) + Real.log (w j)) / Real.log 2 := by
    unfold entropy fromMoment
    rw [hneg, div_neg]
    ring
  rw [hgap]
  refine ⟨div_nonneg (by linarith) logTwo_pos.le, div_le_div_of_nonneg_right ?_ logTwo_pos.le⟩
  apply (le_div_iff₀ hden).2
  rw [add_mul, neg_mul, div_mul_cancel₀ _ hden.ne']
  nlinarith

/-- Binary spectral power sum, parametrized by the smaller eigenvalue. -/
noncomputable def binaryMass (p x : ℝ) := x ^ p + (1-x) ^ p

private theorem binary_deriv {p x : ℝ} (hx : 0 < x) (hx' : x < 1/2) :
    HasDerivAt (binaryMass p)
      (p * (x ^ (p-1) - (1-x) ^ (p-1))) x := by
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).add
    (((hasDerivAt_id x).const_sub 1).rpow_const (p := p) (Or.inl (by dsimp; linarith)))
  convert hd using 1
  · rfl
  · dsimp
    ring

/-- For the smaller eigenvalue, determinant order recovers eigenvalue order. -/
theorem small_eigenvalue_lt_of_det_lt {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (_hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (h : x*(1-x) < y*(1-y)) : x < y := by
  by_contra! h'
  have hs : 0 ≤ 1-x-y := by linarith only [hx.2, _hy.2]
  nlinarith [mul_nonneg (sub_nonneg.mpr h') hs]

/-- Lemma 2.1 on binary spectra for all finite positive orders except one. -/
theorem entropy_strictly_increases_with_qubit_det {p x y : ℝ} (hp : 0 < p) (hne : p ≠ 1)
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (hdet : x*(1-x) < y*(1-y)) :
    fromMoment p (binaryMass p x) < fromMoment p (binaryMass p y) := by
  have hxy := small_eigenvalue_lt_of_det_lt hx hy hdet
  have hcont : ContinuousOn (binaryMass p) (Set.Icc 0 (1/2)) := by
    unfold binaryMass
    exact ((Real.continuous_rpow_const hp.le).add
      ((Real.continuous_rpow_const hp.le).comp (continuous_const.sub continuous_id))).continuousOn
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) : 0 < binaryMass p t :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg ht.1 _)
      (Real.rpow_pos_of_pos (by linarith [ht.2]) _)
  rcases lt_or_gt_of_ne hne with hl | hg
  · have hm : StrictMonoOn (binaryMass p) (Set.Icc (0:ℝ) (1/2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
      intro t ht
      rw [interior_Icc] at ht
      rw [(binary_deriv (p := p) ht.1 ht.2).deriv]
      exact mul_pos hp (sub_pos.mpr (Real.rpow_lt_rpow_of_neg ht.1 (by linarith [ht.2]) (by linarith)))
    exact div_lt_div_of_pos_right (div_lt_div_of_pos_right
      (Real.log_lt_log (hpos _ hx) (hm hx hy hxy)) (by linarith)) logTwo_pos
  · have hm : StrictAntiOn (binaryMass p) (Set.Icc (0:ℝ) (1/2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
      intro t ht
      rw [interior_Icc] at ht
      rw [(binary_deriv (p := p) ht.1 ht.2).deriv]
      exact mul_neg_of_pos_of_neg hp (sub_neg.mpr (Real.rpow_lt_rpow ht.1.le (by linarith [ht.2]) (by linarith)))
    exact div_lt_div_of_pos_right (div_lt_div_of_neg_of_lt (by linarith)
      (Real.log_lt_log (hpos _ hy) (hm hx hy hxy))) logTwo_pos

/-- At order one the entropy is the sum of the two continuous Shannon terms. -/
noncomputable def binaryShannon (x : ℝ) :=
  (Real.negMulLog x + Real.negMulLog (1-x)) / Real.log 2

theorem shannon_strictly_increases_with_qubit_det {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (hdet : x*(1-x) < y*(1-y)) : binaryShannon x < binaryShannon y := by
  apply div_lt_div_of_pos_right _ logTwo_pos
  have hm : StrictMonoOn (fun t : ℝ => Real.negMulLog t + Real.negMulLog (1-t))
      (Set.Icc 0 (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((Real.continuous_negMulLog.add
        (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousOn)
    intro t ht
    rw [interior_Icc] at ht
    have hlt : t < 1-t := by linarith [ht.2]
    have hd := (Real.hasDerivAt_negMulLog ht.1.ne').add
      ((Real.hasDerivAt_negMulLog (lt_trans ht.1 hlt).ne').comp t ((hasDerivAt_id t).const_sub 1))
    have hd' : HasDerivAt (fun u : ℝ => Real.negMulLog u + Real.negMulLog (1-u))
        (Real.log (1-t) - Real.log t) t := by
      convert hd using 1
      · rfl
      · ring
    change 0 < deriv (fun u : ℝ => Real.negMulLog u + Real.negMulLog (1-u)) t
    rw [hd'.deriv]
    exact sub_pos.mpr (Real.log_lt_log ht.1 hlt)
  exact hm hx hy (small_eigenvalue_lt_of_det_lt hx hy hdet)

/-- At order infinity the largest eigenvalue equals one minus the smaller one. -/
theorem minEntropy_strictly_increases_with_qubit_det {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (hdet : x*(1-x) < y*(1-y)) :
    -Real.log (1-x) / Real.log 2 < -Real.log (1-y) / Real.log 2 := by
  apply div_lt_div_of_pos_right _ logTwo_pos
  exact neg_lt_neg (Real.log_lt_log (by linarith [hy.2])
    (sub_lt_sub_left (small_eigenvalue_lt_of_det_lt hx hy hdet) 1))

/-- The binary rank is one exactly when the smaller eigenvalue vanishes. -/
noncomputable def binaryRank (x : ℝ) : ℕ := if x = 0 then 1 else 2

theorem rank_nondecreasing_with_qubit_det {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (hdet : x*(1-x) ≤ y*(1-y)) : binaryRank x ≤ binaryRank y := by
  by_cases h : y = 0
  · subst y
    have hx0 : x = 0 := by
      by_contra hh
      have hp := mul_pos (lt_of_le_of_ne hx.1 (Ne.symm hh)) (show 0 < 1-x by linarith [hx.2])
      simp at hdet
      linarith
    simp [hx0]
  · by_cases hx0 : x = 0 <;> simp [binaryRank, h, hx0]

/-- Spectral reduction of an actual complex qubit density matrix. Mathlib's
eigenvalues need not use the increasing order, so both orderings are handled. -/
theorem qubit_spectral_pair {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (htr : A.trace = 1) :
    ∃ x ∈ Set.Icc (0:ℝ) (1/2), A.det.re = x*(1-x) ∧
      max (hA.isHermitian.eigenvalues 0) (hA.isHermitian.eigenvalues 1) = 1-x ∧
      ∀ f : ℝ → ℝ, (∑ i, f (hA.isHermitian.eigenvalues i)) = f x + f (1-x) := by
  let e := hA.isHermitian.eigenvalues
  have he (i : Fin 2) : 0 ≤ e i := hA.eigenvalues_nonneg i
  have ht := hA.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, Fin.sum_univ_two] at ht
  have hsum : e 0 + e 1 = 1 := by simpa [e] using congrArg Complex.re ht.symm
  have hd := hA.isHermitian.det_eq_prod_eigenvalues
  rw [Fin.prod_univ_two] at hd
  have hprod : A.det.re = e 0 * e 1 := by
    simpa [e, Complex.mul_re] using congrArg Complex.re hd
  rcases le_total (e 0) (e 1) with h | h
  · have hr : e 1 = 1 - e 0 := by linarith
    refine ⟨e 0, ⟨he 0, by linarith⟩, ?_, ?_, ?_⟩
    · rw [← hr, hprod]
    · exact (max_eq_right h).trans hr
    · intro f
      change (∑ i, f (e i)) = f (e 0) + f (1-e 0)
      rw [Fin.sum_univ_two, ← hr]
  · have hr : e 0 = 1 - e 1 := by linarith
    refine ⟨e 1, ⟨he 1, by linarith⟩, ?_, ?_, ?_⟩
    · rw [← hr, hprod, mul_comm]
    · exact (max_eq_left h).trans hr
    · intro f
      change (∑ i, f (e i)) = f (e 1) + f (1-e 1)
      rw [Fin.sum_univ_two, ← hr, add_comm]

theorem qubit_spectral_profile {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (htr : A.trace = 1) :
    ∃ x ∈ Set.Icc (0:ℝ) (1/2), A.det.re = x*(1-x) ∧
      ∀ p : ℝ, moment p hA.isHermitian.eigenvalues = binaryMass p x := by
  obtain ⟨x, hx, hd, _, h⟩ := qubit_spectral_pair hA htr
  exact ⟨x, hx, hd, fun p => h (fun t => t ^ p)⟩

/-- The determinant orders the von Neumann and min-entropies of complex
qubit density matrices. The von Neumann entropy is expressed as a sum over
the eigenvalues, including the continuous value zero at a zero eigenvalue. -/
theorem matrix_endpoint_entropies_lt_of_det_lt {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (trA : A.trace = 1)
    (trB : B.trace = 1) (hd : A.det.re < B.det.re) :
    (∑ i, Real.negMulLog (hA.isHermitian.eigenvalues i)) / Real.log 2 <
      (∑ i, Real.negMulLog (hB.isHermitian.eigenvalues i)) / Real.log 2 ∧
    -Real.log (max (hA.isHermitian.eigenvalues 0) (hA.isHermitian.eigenvalues 1)) / Real.log 2 <
      -Real.log (max (hB.isHermitian.eigenvalues 0) (hB.isHermitian.eigenvalues 1)) / Real.log 2 := by
  obtain ⟨x, hx, dx, mx, sx⟩ := qubit_spectral_pair hA trA
  obtain ⟨y, hy, dy, my, sy⟩ := qubit_spectral_pair hB trB
  rw [dx, dy] at hd
  rw [sx Real.negMulLog, sy Real.negMulLog, mx, my]
  exact ⟨shannon_strictly_increases_with_qubit_det hx hy hd,
    minEntropy_strictly_increases_with_qubit_det hx hy hd⟩

/-- Lemma 2.1 on positive semidefinite trace-one complex matrices, for finite
positive orders different from one. -/
theorem matrix_entropy_lt_of_det_lt {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (trA : A.trace = 1)
    (trB : B.trace = 1) {p : ℝ} (hp : 0 < p) (hne : p ≠ 1)
    (hd : A.det.re < B.det.re) :
    entropy p hA.isHermitian.eigenvalues < entropy p hB.isHermitian.eigenvalues := by
  obtain ⟨x, hx, dx, sx⟩ := qubit_spectral_profile hA trA
  obtain ⟨y, hy, dy, sy⟩ := qubit_spectral_profile hB trB
  rw [dx, dy] at hd
  unfold entropy
  rw [sx, sy]
  exact entropy_strictly_increases_with_qubit_det hp hne hx hy hd

/-- Equality and order of finite positive-order entropies are completely
controlled by the determinant on the qubit state space. -/
theorem matrix_entropy_le_iff_det_le {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (trA : A.trace = 1)
    (trB : B.trace = 1) {p : ℝ} (hp : 0 < p) (hne : p ≠ 1) :
    entropy p hA.isHermitian.eigenvalues ≤ entropy p hB.isHermitian.eigenvalues ↔
      A.det.re ≤ B.det.re := by
  constructor
  · intro h
    exact le_of_not_gt fun hd => (not_lt_of_ge h)
      (matrix_entropy_lt_of_det_lt hB hA trB trA hp hne hd)
  · intro h
    rcases lt_or_eq_of_le h with hd | hd
    · exact (matrix_entropy_lt_of_det_lt hA hB trA trB hp hne hd).le
    obtain ⟨x, hx, dx, sx⟩ := qubit_spectral_profile hA trA
    obtain ⟨y, hy, dy, sy⟩ := qubit_spectral_profile hB trB
    rw [dx, dy] at hd
    have hxy : x = y := by
      by_contra hne'
      have hz : (x-y)*(1-x-y) = 0 := by nlinarith only [hd]
      have hs := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne')
      exact hne' (by linarith [hx.2, hy.2])
    unfold entropy
    rw [sx, sy, hxy]

/-- Every minimizing input for the determinant also minimizes the Rényi
entropy, and conversely, for any family of qubit outputs. -/
theorem minimizing_qubit_input_iff {ι : Type*} (out : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hpos : ∀ i, (out i).PosSemidef) (htr : ∀ i, (out i).trace = 1)
    (i : ι) {p : ℝ} (hp : 0 < p) (hne : p ≠ 1) :
    (∀ j, entropy p (hpos i).isHermitian.eigenvalues ≤ entropy p (hpos j).isHermitian.eigenvalues) ↔
    (∀ j, (out i).det.re ≤ (out j).det.re) := by
  exact forall_congr' fun j => matrix_entropy_le_iff_det_le (hpos i) (hpos j) (htr i) (htr j) hp hne

end RenyiBounds
