import Renyi.PureOutput
import Renyi.PositiveAntinorm
import Renyi.ScalarTriangle
import Renyi.TraceCompression

/-! The half-order endpoint: rectangular coefficients, trace-norm compression,
and the quantitative branch estimate in the triangular channel reduction. -/

namespace Renyi.HalfOrder
open Matrix RenyiChannels RenyiAntinorm Renyi.PureOutput Renyi.ScalarTriangle
open scoped Matrix MatrixOrder ComplexOrder BigOperators Norms.L2Operator

/-- The canonical rectangular trace norm is the left-Gram half moment, even if
the input and output coordinate sets have different cardinalities. -/
theorem traceNorm_eq_left_gram {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) :
    B.traceNorm = trPower (1/2) (B * Bᴴ) := by
  have h : B.traceNorm = trPower (1/2) (Bᴴ * B) := by
    unfold Matrix.traceNorm trPower
    rw [CFC.sqrt_eq_rpow]
    rfl
  rw [h, trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self B),
    trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose B)]
  exact (complementary_moment B (by norm_num : (1/2 : ℝ) ≠ 0)).symm

theorem traceNorm_eq_sum_sqrt_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) :
    B.traceNorm = ∑ i, Real.sqrt ((posSemidef_self_mul_conjTranspose B).isHermitian.eigenvalues i) := by
  simp only [traceNorm_eq_left_gram, trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose B),
    Real.sqrt_eq_rpow]

/-- The Hilbert–Schmidt norm expressed using the left Gram matrix. -/
noncomputable def coefficientSize {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℂ) : ℝ :=
  Real.sqrt (B * Bᴴ).trace.re

theorem state_half_moment {O : Basis} (σ : SpectralState O) :
    RenyiBounds.moment (1/2) σ.w = trPower (1/2) σ.matrix := by
  rw [trPower_eq_sum_eigenvalues _ σ.matrix_positive]
  exact state_moment_eq_spectral σ _

/-- For every unnormalized partner input vector v, its Kraus coefficient
matrix has trace norm at least its Hilbert–Schmidt norm times τ₁/₂(D). -/
theorem coefficient_traceNorm_lower {J P : Basis} (D : Channel J P) (v : J.ι → ℂ) :
    minMoment (1/2) D * coefficientSize (coefficient D v) ≤ (coefficient D v).traceNorm := by
  obtain ⟨t, σ, ht, hσ, hk⟩ := partner_above D (by norm_num : (1/2 : ℝ) < 1) v
  rw [partner_output_gram] at hσ
  rw [traceNorm_eq_left_gram, coefficientSize, hσ, Matrix.trace_smul, σ.matrix_trace,
    trPower_smul (by norm_num) ht σ.matrix_positive, ← state_half_moment,
    Complex.real_smul, mul_one, Complex.ofReal_re, ← Real.sqrt_eq_rpow, mul_comm]
  rcases hk with rfl | h
  · simp
  · exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

private theorem traceNorm_scalar (T : Mat) : T.traceNorm = schatten 1 T := by
  unfold Matrix.traceNorm schatten gramSpec
  rw [CFC.sqrt_eq_rpow]
  change trPower (1/2) (Tᴴ * T) = _
  simp only [trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self T),
    div_one, Real.rpow_one]

/-- The compressed trace norm of a nonnegative scalar triangle. -/
theorem traceNorm_scalar_triangle {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (triangle x y z).traceNorm = Real.sqrt ((x+z)^2+y^2) :=
  (traceNorm_scalar _).trans (schatten_one_triangle hx hz)

noncomputable def coefficientTriangle {J P : Basis} (D : Channel J P) (u v w : J.ι → ℂ) :
    Matrix (P.ι ⊕ P.ι) (D.env.ι ⊕ D.env.ι) ℂ :=
  fromBlocks (coefficient D u) 0 (coefficient D v) (coefficient D w)

/-- Reverse rectangular compression with the channel coefficient bounds
already inserted in all three positions. No branch or additivity assumption. -/
theorem coefficient_triangle_lower {J P : Basis} (D : Channel J P) (u v w : J.ι → ℂ) :
    minMoment (1/2) D * Real.sqrt
      ((coefficientSize (coefficient D u) + coefficientSize (coefficient D w))^2 +
        (coefficientSize (coefficient D v))^2) ≤ (coefficientTriangle D u v w).traceNorm := by
  let k := minMoment (1/2) D
  let x := coefficientSize (coefficient D u)
  let y := coefficientSize (coefficient D v)
  let z := coefficientSize (coefficient D w)
  have hk : 0 ≤ k := zero_le_one.trans (minMoment_ge_one (by norm_num) D)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have mono := schatten_triangle_mono (by norm_num : (0:ℝ)<1) (mul_nonneg hk hx)
    (mul_nonneg hk hy) (mul_nonneg hk hz) (coefficient_traceNorm_lower D u)
    (coefficient_traceNorm_lower D v) (coefficient_traceNorm_lower D w)
  have hc := TraceCompression.traceNorm_rectangular_triangle_compression
    (coefficient D u) (coefficient D v) (coefficient D w)
  change (triangle _ _ _).traceNorm ≤ (coefficientTriangle D u v w).traceNorm at hc
  rw [traceNorm_scalar] at hc
  have h := mono.trans hc
  rw [schatten_one_triangle (mul_nonneg hk hx) (mul_nonneg hk hz)] at h
  change k * Real.sqrt ((x+z)^2+y^2) ≤ _
  calc
    _ = Real.sqrt (k^2 * ((x+z)^2+y^2)) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk]
    _ = Real.sqrt ((k*x+k*z)^2+(k*y)^2) := by congr 1; ring
    _ ≤ _ := h


abbrev Qubit : Basis where
  ι := Fin 2

/-- Determinant of an arbitrary qubit state in its supplied spectral basis. -/
theorem qubit_state_det (σ : SpectralState Qubit) : σ.matrix.det.re = σ.w 0 * σ.w 1 := by
  have h : σ.matrix.det =
      (diagonal fun i => (σ.w i : ℂ)).det * (σ.Uᴴ * σ.U).det := by
    simp only [SpectralState.matrix, det_mul]
    ring
  rw [h, σ.unitary, det_one, mul_one, det_diagonal, Fin.prod_univ_two, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private theorem attainable_moment_lower {I : Basis} {C : Channel I Qubit}
    (ρ : SpectralState I) (σ : SpectralState Qubit) (h : C.apply ρ.matrix = σ.matrix) :
    minMoment (1/2) C ≤ RenyiBounds.moment (1/2) σ.w := by
  apply csInf_le (s := {m | AttainsMoment (1/2) C m})
  · refine ⟨1, ?_⟩
    rintro m ⟨_, ω, _, rfl⟩
    exact ω.one_le_moment (by norm_num)
  · exact ⟨ρ, σ, h, rfl⟩

/-- The normalized qubit determinant comparison at half order, stated with an
actual candidate output of the first channel. -/
theorem first_channel_bound {I : Basis} (C : Channel I Qubit)
    (ρ : SpectralState I) (σ : SpectralState Qubit) (h : C.apply ρ.matrix = σ.matrix)
    {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hmass : x^2+y^2+z^2=1)
    (hd : σ.matrix.det.re ≤ (x*z)^2) :
    minMoment (1/2) C ≤ Real.sqrt ((x+z)^2+y^2) := by
  apply (attainable_moment_lower ρ σ h).trans
  rw [qubit_state_det] at hd
  change (∑ i : Fin 2, σ.w i ^ (1/2 : ℝ)) ≤ _
  simp only [Fin.sum_univ_two, ← Real.sqrt_eq_rpow]
  have hroot : Real.sqrt (σ.w 0) * Real.sqrt (σ.w 1) ≤ x*z := by
    rw [← Real.sqrt_mul (σ.nonneg _)]
    exact (Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_sq (mul_nonneg hx hz))
  have hsum : σ.w 0 + σ.w 1 = 1 := by
    have hh := σ.total
    change (∑ i : Fin 2, σ.w i) = 1 at hh
    simpa using hh
  calc
    _ = Real.sqrt ((Real.sqrt (σ.w 0) + Real.sqrt (σ.w 1))^2) :=
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      nlinarith only [Real.sq_sqrt (σ.nonneg 0), Real.sq_sqrt (σ.nonneg 1), hroot, hsum, hmass]

/-- Normalization of the actual branch Gram matrix gives the sum of the
three squared Hilbert–Schmidt norms, without a separate energy hypothesis. -/
theorem branch_mass {O : Basis} {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (L M N : Matrix m n ℂ) (U : Matrix O.ι (m ⊕ m) ℂ) (hU : U.Isometry)
    (σ : SpectralState O) (h : σ.matrix =
      (U * fromBlocks L 0 M N) * (U * fromBlocks L 0 M N)ᴴ) :
    (coefficientSize L)^2 + (coefficientSize M)^2 + (coefficientSize N)^2 = 1 := by
  let Z := fromBlocks L 0 M N
  have hu : Uᴴ * U = 1 := hU
  have ht : (Zᴴ * Z).trace = 1 := by
    have t := σ.matrix_trace
    rw [h, Matrix.trace_mul_comm] at t
    change ((U*Z)ᴴ * (U*Z)).trace = 1 at t
    rwa [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul] at t
  have hs : (L*Lᴴ).trace + ((M*Mᴴ).trace+(N*Nᴴ).trace) = 1 := by
    rw [Matrix.trace_mul_comm] at ht
    simpa [Z, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.trace, Matrix.diag,
      Fintype.sum_sum_type, Finset.sum_add_distrib] using ht
  have nonneg (X : Matrix m n ℂ) : 0 ≤ (X*Xᴴ).trace.re :=
    (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose X).trace_nonneg).1
  simp only [coefficientSize, Real.sq_sqrt (nonneg _), add_assoc]
  simpa using congrArg Complex.re hs

/-- Concrete matrix witnesses for one branch of the splitting proposition.
The only comparison supplied relates two scalar determinants. -/
structure Branch {I J P : Basis} (C : Channel I Qubit) (D : Channel J P) where
  state : SpectralState (Qubit.prod P)
  u : J.ι → ℂ
  v : J.ι → ℂ
  w : J.ι → ℂ
  U : Matrix (Qubit.prod P).ι (P.ι ⊕ P.ι) ℂ
  isometry : U.Isometry
  gram : state.matrix = (U * coefficientTriangle D u v w) * (U * coefficientTriangle D u v w)ᴴ
  input : SpectralState I
  output : SpectralState Qubit
  output_eq : C.apply input.matrix = output.matrix
  determinant_le : output.matrix.det.re ≤
    (coefficientSize (coefficient D u) * coefficientSize (coefficient D w))^2

theorem branch_moment_lower {I J P : Basis} {C : Channel I Qubit} {D : Channel J P}
    (b : Branch C D) :
    minMoment (1/2) C * minMoment (1/2) D ≤ RenyiBounds.moment (1/2) b.state.w := by
  have hm := branch_mass (coefficient D b.u) (coefficient D b.v) (coefficient D b.w)
    b.U b.isometry b.state b.gram
  have hC := first_channel_bound C b.input b.output b.output_eq (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hm b.determinant_le
  have hD : 0 ≤ minMoment (1/2) D := zero_le_one.trans (minMoment_ge_one (by norm_num) D)
  have hbranch := (mul_le_mul_of_nonneg_left hC hD).trans (coefficient_triangle_lower D b.u b.v b.w)
  rw [mul_comm] at hbranch
  have hu : b.Uᴴ * b.U = 1 := b.isometry
  have hh : (b.U * coefficientTriangle D b.u b.v b.w).traceNorm =
      (coefficientTriangle D b.u b.v b.w).traceNorm := by
    unfold Matrix.traceNorm
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc b.Uᴴ, hu, Matrix.one_mul]
  rw [state_half_moment, b.gram, ← traceNorm_eq_left_gram, hh]
  exact hbranch

/-- If each pure joint output admits the two geometric branches of the paper's
splitting proposition, all optimization, determinant, and compression steps at
p=1/2 follow. No branch entropy bound occurs in the hypotheses. -/
theorem additive_of_geometric_branches {I J P : Basis} (C : Channel I Qubit) (D : Channel J P)
    (hsplit : ∀ (ρ : SpectralState (I.prod J)), ρ.IsPure →
      ∃ b : Bool → Branch C D, (C.tensor D).apply ρ.matrix =
        ∑ i : Bool, (1/2 : ℝ) • (b i).state.matrix) :
    minEntropy (1/2) (C.tensor D) = minEntropy (1/2) C + minEntropy (1/2) D := by
  apply tensor_additive_of_two_branches (by norm_num) (by norm_num)
  intro ρ hρ
  obtain ⟨b, hb⟩ := hsplit ρ hρ
  exact ⟨fun i => (b i).state, hb, fun i => branch_moment_lower (b i)⟩

end Renyi.HalfOrder
