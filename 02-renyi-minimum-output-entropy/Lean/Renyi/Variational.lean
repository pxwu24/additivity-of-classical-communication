import Renyi.ViolationInterior
import Renyi.GeneralCompression
import Renyi.VariationalKernel
import Renyi.ScalarWeights
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Real first variations of rectangular block triangles

The analytic input is the real directional derivative of the Schatten power sum
at the four indicated matrices. The scalar chain rule, extremum argument, and
nondegeneracy of the real trace pairing are proved. -/
noncomputable section
namespace Renyi.Variational
open Matrix Renyi.GeneralCompression Renyi.VariationalKernel
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def tracePair {m n : Type*} [Fintype m] [Fintype n] (X E : Matrix m n ℂ) : ℝ :=
  (Xᴴ * E).trace.re

/-- The specific directional derivative used at a coefficient, for q = 2p. -/
def HasMassDerivative {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (p : ℝ) (X : Matrix m n ℂ) : Prop :=
  ∀ E : Matrix m n ℂ, HasDerivAt (fun a : ℝ => gramMass p (X + a • E))
    ((2*p) * tracePair (slope X p) E) 0

def weightL (p x y z : ℝ) := ScalarWeights.slopeAt p x y z * x^(1/p-1) +
    ScalarWeights.interceptAt p x y z / x
def weightM (p x y z : ℝ) := ScalarWeights.slopeAt p x y z * y^(1/p-1)
def weightN (p x y z : ℝ) := ScalarWeights.slopeAt p x y z * z^(1/p-1) +
    ScalarWeights.interceptAt p x y z / z

private theorem tracePair_zero {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    tracePair X 0 = 0 := by simp [tracePair]

private theorem tracePair_smul {m n : Type*} [Fintype m] [Fintype n] (k : ℝ) (X E : Matrix m n ℂ) :
    tracePair (k • X) E = k * tracePair X E := by
  simp [tracePair, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]

/-- Testing all real directional trace pairings determines a complex matrix. -/
theorem tracePair_ext {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ)
    (h : ∀ E, tracePair X E = tracePair Y E) : X = Y := by
  let D := X-Y
  have hzero : (Dᴴ*D).trace.re = 0 := by
    have hh := h D
    change (Xᴴ*D).trace.re = (Yᴴ*D).trace.re at hh
    rw [show Dᴴ = Xᴴ-Yᴴ from Matrix.conjTranspose_sub X Y, Matrix.sub_mul,Matrix.trace_sub,
      Complex.sub_re,hh,sub_self]
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have ht := Complex.eq_re_of_ofReal_le (r := 0) (z := (Dᴴ*D).trace)
    (by simpa using (Matrix.posSemidef_conjTranspose_mul_self D).trace_nonneg)
  simpa only [hzero,Complex.ofReal_zero] using ht

variable {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
  [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]

omit [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u] in
private theorem tracePair_blocks (G : Matrix (r ⊕ s) (t ⊕ u) ℂ)
    (A : Matrix r t ℂ) (B : Matrix s t ℂ) (C : Matrix s u ℂ) :
    tracePair G (fromBlocks A 0 B C) =
      tracePair G.toBlocks₁₁ A + tracePair G.toBlocks₂₁ B + tracePair G.toBlocks₂₂ C := by
  unfold tracePair
  nth_rw 1 [← G.fromBlocks_toBlocks]
  simp only [fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.mul_zero,zero_add]
  have tr (P : Matrix t t ℂ) (Q : Matrix t u ℂ)
      (R : Matrix u t ℂ) (S : Matrix u u ℂ) : (fromBlocks P Q R S).trace = P.trace + S.trace := by
    simp [Matrix.trace,Matrix.diag,Fintype.sum_sum_type]
  rw [tr,Matrix.trace_add,Complex.add_re,Complex.add_re]

/-- Nonnegative residual everywhere and equality at one triangle are the
homogeneous, division-free certificate for a minimizing ratio δ. The masses
at that triangle must lie in the interior where the scalar gradient is evaluated. -/
theorem stationary_at_minimizer (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    {p δ : ℝ} (hp : 0 < p)
    (hx : 0 < gramMass p L) (hy : 0 < gramMass p M) (hz : 0 < gramMass p N)
    (dL : HasMassDerivative p L) (dM : HasMassDerivative p M) (dN : HasMassDerivative p N)
    (dT : HasMassDerivative p (fromBlocks L (0 : Matrix r u ℂ) M N))
    (hmin : ∀ (A : Matrix r t ℂ) (B : Matrix s t ℂ) (C : Matrix s u ℂ),
      δ * ScalarWeights.mass p (gramMass p A) (gramMass p B) (gramMass p C) ≤
      gramMass p (fromBlocks A (0 : Matrix r u ℂ) B C))
    (hatt : gramMass p (fromBlocks L (0 : Matrix r u ℂ) M N) =
      δ * ScalarWeights.mass p (gramMass p L) (gramMass p M) (gramMass p N)) :
    let x := gramMass p L
    let y := gramMass p M
    let z := gramMass p N
    StationaryBlocks L M N p (δ * weightL p x y z) (δ * weightM p x y z) (δ * weightN p x y z) := by
  let T := fromBlocks L (0 : Matrix r u ℂ) M N
  let G := slope T p
  let x := gramMass p L
  let y := gramMass p M
  let z := gramMass p N
  let U := weightL p x y z
  let V := weightM p x y z
  let W := weightN p x y z
  have stat (A : Matrix r t ℂ) (B : Matrix s t ℂ) (C : Matrix s u ℂ) :
      tracePair G.toBlocks₁₁ A + tracePair G.toBlocks₂₁ B + tracePair G.toBlocks₂₂ C =
      (δ*U)*tracePair (slope L p) A + (δ*V)*tracePair (slope M p) B +
        (δ*W)*tracePair (slope N p) C := by
    let H := fromBlocks A (0 : Matrix r u ℂ) B C
    let X := fun a : ℝ => gramMass p (L + a • A)
    let Y := fun a : ℝ => gramMass p (M + a • B)
    let Z := fun a : ℝ => gramMass p (N + a • C)
    let F := fun a : ℝ => gramMass p (T+a•H) - δ*ScalarWeights.mass p (X a) (Y a) (Z a)
    have hX : X 0=x := by simp [X,x]
    have hY : Y 0=y := by simp [Y,y]
    have hZ : Z 0=z := by simp [Z,z]
    have grad := ScalarWeights.mass_gradient (u := 0) (x := X) (y := Y) (z := Z) hp
      (dL A) (dM B) (dN C) (hX.symm ▸ hx) (hY.symm ▸ hy) (hZ.symm ▸ hz)
    dsimp only at grad
    rw [hX,hY,hZ] at grad
    have dF := (dT H).sub (grad.const_mul δ)
    have hexp (a : ℝ) : T + a • H = fromBlocks (L+a•A) (0 : Matrix r u ℂ) (M+a•B) (N+a•C) := by
      ext (i|i) (j|j) <;> simp [T,H]
    have hloc : IsLocalMin F 0 := by
      apply Filter.Eventually.of_forall
      intro a
      change gramMass p (T+0•H)-δ*ScalarWeights.mass p (X 0) (Y 0) (Z 0) ≤
        gramMass p (T+a•H)-δ*ScalarWeights.mass p (X a) (Y a) (Z a)
      rw [hX,hY,hZ,zero_smul,add_zero,hexp]
      rw [show gramMass p T = δ*ScalarWeights.mass p x y z from hatt,sub_self]
      exact sub_nonneg.mpr (hmin _ _ _)
    have he := hloc.hasDerivAt_eq_zero dF
    change (2*p)*tracePair G H -
      δ*(U*((2*p)*tracePair (slope L p) A) + V*((2*p)*tracePair (slope M p) B) +
        W*((2*p)*tracePair (slope N p) C)) = 0 at he
    rw [show tracePair G H = _ from tracePair_blocks G A B C] at he
    apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp.ne'))
    linarith only [he]
  change G.toBlocks₁₁ = (δ*U) • slope L p ∧ G.toBlocks₂₁ = (δ*V) • slope M p ∧
    G.toBlocks₂₂ = (δ*W) • slope N p
  refine ⟨tracePair_ext _ _ (fun E => ?_), tracePair_ext _ _ (fun E => ?_), tracePair_ext _ _ (fun E => ?_)⟩
  · simpa only [tracePair_smul,tracePair_zero,mul_zero,add_zero] using stat E 0 0
  · simpa only [tracePair_smul,tracePair_zero,mul_zero,add_zero,zero_add] using stat 0 E 0
  · simpa only [tracePair_smul,tracePair_zero,mul_zero,zero_add,add_zero] using stat 0 0 E

/-- The denominator of the triangle compression ratio at q=2p. -/
def compressedMass (p : ℝ) (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : ℝ :=
  ScalarWeights.mass p (gramMass p L) (gramMass p M) (gramMass p N)

/-- The ratio is used on its natural domain of strictly positive denominators. -/
def triangleRatio (p : ℝ) (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : ℝ :=
  gramMass p (fromBlocks L (0 : Matrix r u ℂ) M N) / compressedMass p L M N

omit [DecidableEq t] [DecidableEq u] in
theorem compressedMass_nonneg (p : ℝ) (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) :
    0 ≤ compressedMass p L M N := by
  let x := gramMass p L
  let y := gramMass p M
  let z := gramMass p N
  let T := ScalarWeights.massTrace p x y z
  let D := ScalarWeights.massDet p x z
  have hx := Real.rpow_nonneg (gramMass_nonneg p L) (1/p)
  have hy := Real.rpow_nonneg (gramMass_nonneg p M) (1/p)
  have hz := Real.rpow_nonneg (gramMass_nonneg p N) (1/p)
  have ht : 0 ≤ T := add_nonneg (add_nonneg hx hy) hz
  have hd : 0 ≤ D := mul_nonneg hx hz
  have hs : Real.sqrt (T^2-4*D) ≤ T := (Real.sqrt_le_iff).mpr ⟨ht,by linarith⟩
  change 0 ≤ ((T + Real.sqrt (T^2-4*D))/2)^p + ((T - Real.sqrt (T^2-4*D))/2)^p
  exact add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)

/-- A direct, attained minimum of the ratio among all same-shape triangles
with nonzero denominator. No normalization sphere or artificial boundary is imposed. -/
structure MinimizesRatio (p δ : ℝ) (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : Prop where
  domain : 0 < compressedMass p L M N
  attained : triangleRatio p L M N = δ
  minimum : ∀ (A : Matrix r t ℂ) (B : Matrix s t ℂ) (C : Matrix s u ℂ),
    0 < compressedMass p A B C → δ ≤ triangleRatio p A B C

omit [DecidableEq t] [DecidableEq u] in
theorem MinimizesRatio.attains_mass (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    {p δ : ℝ} (hm : MinimizesRatio p δ L M N) :
    gramMass p (fromBlocks L (0 : Matrix r u ℂ) M N) = δ * compressedMass p L M N :=
  (div_eq_iff hm.domain.ne').mp hm.attained

omit [DecidableEq t] [DecidableEq u] in
theorem MinimizesRatio.bounds_mass (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    {p δ : ℝ} (hm : MinimizesRatio p δ L M N)
    (A : Matrix r t ℂ) (B : Matrix s t ℂ) (C : Matrix s u ℂ) :
    δ * compressedMass p A B C ≤ gramMass p (fromBlocks A (0 : Matrix r u ℂ) B C) := by
  rcases (compressedMass_nonneg p A B C).eq_or_lt with hz | hp
  · rw [← hz,mul_zero]
    exact gramMass_nonneg _ _
  · exact (le_div_iff₀ hp).mp (hm.minimum A B C hp)

/-- At an interior minimum of the actual ratio the three Schatten gradients
on the free blocks are fixed by the weights of its scalar triangle. -/
theorem stationary_of_ratio_minimum (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    {p δ : ℝ} (hp : 0 < p) (hm : MinimizesRatio p δ L M N)
    (hx : 0 < gramMass p L) (hy : 0 < gramMass p M) (hz : 0 < gramMass p N)
    (dL : HasMassDerivative p L) (dM : HasMassDerivative p M) (dN : HasMassDerivative p N)
    (dT : HasMassDerivative p (fromBlocks L (0 : Matrix r u ℂ) M N)) :
    let x := gramMass p L
    let y := gramMass p M
    let z := gramMass p N
    StationaryBlocks L M N p (δ * weightL p x y z) (δ * weightM p x y z) (δ * weightN p x y z) :=
  stationary_at_minimizer L M N hp hx hy hz dL dM dN dT (hm.bounds_mass L M N) (hm.attains_mass L M N)

/-- For a genuine violating minimum the three masses are automatically positive.
Thus the only analytic input is the rectangular trace-power differential. -/
theorem stationary_of_violating_minimum (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ)
    {p δ : ℝ} (hp : 0 < p) (hp' : p < 1) (hδ : δ < 1) (hm : MinimizesRatio p δ L M N)
    (dL : HasMassDerivative p L) (dM : HasMassDerivative p M) (dN : HasMassDerivative p N)
    (dT : HasMassDerivative p (fromBlocks L (0 : Matrix r u ℂ) M N)) :
    let x := gramMass p L
    let y := gramMass p M
    let z := gramMass p N
    StationaryBlocks L M N p (δ * weightL p x y z) (δ * weightM p x y z) (δ * weightN p x y z) := by
  have hv := (hm.attains_mass L M N).trans_lt (mul_lt_of_lt_one_left hm.domain hδ)
  obtain ⟨hx,hy,hz⟩ := ViolationInterior.masses_pos_of_violation hp hp' L M N hv
  exact stationary_of_ratio_minimum L M N hp hm hx hy hz dL dM dN dT

end Renyi.Variational
