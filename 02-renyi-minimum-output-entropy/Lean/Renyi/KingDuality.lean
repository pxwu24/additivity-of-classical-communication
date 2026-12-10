import Renyi.AudenaertReduction
import Renyi.IntegerAdditivity

/-! Duality for King's positive block norm compression. The only comparison
assumed in the duality theorem is the lower estimate on positive matrices at
the conjugate exponent. The test matrix in the proof is a positive power of
the original block matrix. -/
noncomputable section
namespace Renyi.KingDuality
open Matrix HermitianMat Renyi.GeneralCompression RenyiAntinorm
open scoped Matrix ComplexOrder MatrixOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Each independent entry of the scalar compression is the Schatten norm of
the corresponding block. -/
def scalarCompression (p : ℝ) (X : Matrix (d ⊕ d) (d ⊕ d) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(schattenNorm X.toBlocks₁₁ p : ℂ), (schattenNorm X.toBlocks₁₂ p : ℂ);
     (schattenNorm X.toBlocks₂₁ p : ℂ), (schattenNorm X.toBlocks₂₂ p : ℂ)]

private theorem holder_pair {n : Type*} [Fintype n] [DecidableEq n]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hd : 1/(1:ℝ)=1/p+1/q)
    (X Y : Matrix n n ℂ) :
    (X*Y).trace.re ≤ schattenNorm X p * schattenNorm Y q := by
  have h := (Complex.re_le_norm _).trans (Matrix.abs_trace_le_traceNorm (X*Y))
  have k : (X*Y).trace.re ≤ schattenNorm (X*Y) 1 := by
    simpa only [Matrix.traceNorm_eq_sum_singularValues, schattenNorm_eq_sum_singularValues_rpow _
      (by norm_num : 0 < (1:ℝ)), Real.rpow_one, div_one] using h
  exact k.trans (schattenNorm_mul_le _ _ (by norm_num) hp hq hd)

omit [DecidableEq d] in
private theorem fromBlocks_trace (A B C D : Matrix d d ℂ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Blockwise Hölder for the trace pairing. No positivity is needed. -/
theorem trace_pair_le_compressed {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hd : 1/(1:ℝ)=1/p+1/q) (X Y : Matrix (d ⊕ d) (d ⊕ d) ℂ) :
    (X*Y).trace.re ≤ (scalarCompression p X * scalarCompression q Y).trace.re := by
  have e : (X*Y).trace.re =
      (X.toBlocks₁₁*Y.toBlocks₁₁).trace.re + (X.toBlocks₁₂*Y.toBlocks₂₁).trace.re +
      ((X.toBlocks₂₁*Y.toBlocks₁₂).trace.re + (X.toBlocks₂₂*Y.toBlocks₂₂).trace.re) := by
    conv_lhs => rw [← fromBlocks_toBlocks X, ← fromBlocks_toBlocks Y, fromBlocks_multiply,
      fromBlocks_trace, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
  rw [e]
  simpa [scalarCompression, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re] using add_le_add
      (add_le_add (holder_pair hp hq hd X.toBlocks₁₁ Y.toBlocks₁₁)
        (holder_pair hp hq hd X.toBlocks₁₂ Y.toBlocks₂₁))
      (add_le_add (holder_pair hp hq hd X.toBlocks₂₁ Y.toBlocks₁₂)
        (holder_pair hp hq hd X.toBlocks₂₂ Y.toBlocks₂₂))

/-- Trace testing against a majorant of the compressed matrix. -/
private theorem upper_of_majorant {p : ℝ} (hp : 1 < p)
    (lower : ∀ W : Matrix (d ⊕ d) (d ⊕ d) ℂ, W.PosSemidef →
      schattenNorm (scalarCompression (p/(p-1)) W) (p/(p-1)) ≤ schattenNorm W (p/(p-1)))
    (X : Matrix (d ⊕ d) (d ⊕ d) ℂ) (hX : X.PosSemidef)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (htest : ∀ W : Matrix (d ⊕ d) (d ⊕ d) ℂ,
      (scalarCompression (p/(p-1)) W * scalarCompression p X).trace.re ≤
      (scalarCompression (p/(p-1)) W * S).trace.re) :
    schattenNorm X p ≤ schattenNorm S p := by
  let H : HermitianMat (d ⊕ d) ℂ := ⟨X,hX.isHermitian⟩
  have hH : 0 ≤ H := HermitianMat.zero_le_iff.mpr hX
  let q := p/(p-1)
  let n := schattenNorm X p
  let W := (H^(p-1)).mat
  have hp' := zero_lt_one.trans hp
  have hr := sub_pos.mpr hp
  have hq : 0 < q := div_pos hp' hr
  have hmult : (p-1)*q = p := by dsimp [q]; field_simp
  have hd : 1/(1:ℝ)=1/q+1/p := by dsimp [q]; field_simp; ring
  have hW : W.PosSemidef := HermitianMat.zero_le_iff.mp (HermitianMat.rpow_nonneg hH)
  have hWn : schattenNorm W q = n^(p-1) := by
    change schattenNorm (H^(p-1)).mat q = _
    rw [schattenNorm_pow_eq H hH q (p-1) hq hr,hmult]
    rfl
  have htrace : n^p = (W*X).trace.re := by
    change schattenNorm H.mat p ^ p = _
    rw [← trace_eq_schattenNorm_rpow H hH p hp']
    change ((H^p).mat).trace.re = _
    have h := HermitianMat.mat_rpow_add (A := H) (p := p-1) (q := 1) hH (by linarith : p-1+1 ≠ 0)
    rw [sub_add_cancel,HermitianMat.rpow_one] at h
    rw [h]; rfl
  have bound : n^p ≤ n^(p-1) * schattenNorm S p := by
    rw [htrace,←hWn]
    calc
      _ ≤ _ := trace_pair_le_compressed hq hp' hd W X
      _ ≤ _ := htest W
      _ ≤ _ := holder_pair hq hp' hd (scalarCompression q W) S
      _ ≤ _ := mul_le_mul_of_nonneg_right (lower W hW) (schattenNorm_nonneg _ _)
  rcases (schattenNorm_nonneg X p).eq_or_lt with hz | ht
  · exact hz ▸ schattenNorm_nonneg _ _
  · have hfac : n^p = n^(p-1)*n := by simpa using Real.rpow_add_one ht.ne' (p-1)
    rw [hfac] at bound
    exact le_of_mul_le_mul_left bound (Real.rpow_pos_of_pos ht _)

/-- King's lower estimate at p/(p-1) implies his upper estimate at p. -/
theorem upper_of_positive_lower {p : ℝ} (hp : 1 < p)
    (lower : ∀ W : Matrix (d ⊕ d) (d ⊕ d) ℂ, W.PosSemidef →
      schattenNorm (scalarCompression (p/(p-1)) W) (p/(p-1)) ≤ schattenNorm W (p/(p-1)))
    (X : Matrix (d ⊕ d) (d ⊕ d) ℂ) (hX : X.PosSemidef) :
    schattenNorm X p ≤ schattenNorm (scalarCompression p X) p :=
  upper_of_majorant hp lower X hX _ (fun _ => le_rfl)

private theorem norm_gram {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    {p : ℝ} (hp : 0 < p) : schattenNorm (X*Xᴴ) p = (gramNorm p X)^2 := by
  let H : HermitianMat n ℂ := ⟨X*Xᴴ,(posSemidef_self_mul_conjTranspose _).1⟩
  have hH : 0 ≤ H := HermitianMat.zero_le_iff.mpr (posSemidef_self_mul_conjTranspose _)
  have he : (H^p).trace = gramMass p X := by
    rw [HermitianMat.rpow_eq_cfc,HermitianMat.trace_eq_re_trace,HermitianMat.mat_cfc]
    change (cfc (fun x : ℝ => x^p) (X*Xᴴ)).trace.re = _
    rw [← CFC.rpow_eq_cfc_real (posSemidef_self_mul_conjTranspose X).nonneg]
    rfl
  change schattenNorm H.mat p = _
  rw [schattenNorm_hermitian_pow hH hp,he,gramNorm,← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (gramMass_nonneg p X)]
  congr 1
  push_cast
  field_simp

private theorem mixed_bound {p : ℝ} (hp : 0 < p) (X Y : Matrix d d ℂ) :
    schattenNorm (X*Yᴴ) p ≤ gramNorm p X * gramNorm p Y := by
  have H := schattenNorm_mul_le X Yᴴ (r := p) (p := 2*p) (q := 2*p) hp
    (mul_pos (by norm_num) hp) (mul_pos (by norm_num) hp) (by field_simp; ring)
  rw [IntegerCompression.schattenNorm_eq_gramNorm hp, IntegerCompression.schattenNorm_eq_gramNorm hp] at H
  have hadj : gramNorm p Yᴴ = gramNorm p Y := by
    unfold gramNorm gramMass
    rw [conjTranspose_conjTranspose, trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self _),
      trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose _),
      PureOutput.complementary_moment Y hp.ne']
  exact hadj ▸ H

/-- Positive-block lower compression at the dual order implies upper
triangular compression. The proof uses only positivity of the Gram. -/
theorem triangle_of_positive_lower {p : ℝ} (hp : 1 < p)
    (lower : ∀ W : Matrix (d ⊕ d) (d ⊕ d) ℂ, W.PosSemidef →
      schattenNorm (scalarCompression (p/(p-1)) W) (p/(p-1)) ≤ schattenNorm W (p/(p-1)))
    (L M N : Matrix d d ℂ) : UpperCompressionAt p L M N := by
  let Z := fromBlocks L (0 : Matrix d d ℂ) M N
  let S := normTriangle p L M N
  let a := gramNorm p L
  let b := gramNorm p M
  let c := gramNorm p N
  have hp' := zero_lt_one.trans hp
  have hdiag : schattenNorm (M*Mᴴ+N*Nᴴ) p ≤ b^2+c^2 := by
    simpa [b,c,norm_gram _ hp'] using AudenaertReduction.psd_schatten_add
      (posSemidef_self_mul_conjTranspose M) (posSemidef_self_mul_conjTranspose N) hp
  have hb₁ : schattenNorm (L*Mᴴ) p ≤ a*b := mixed_bound hp' _ _
  have hb₂ : schattenNorm (M*Lᴴ) p ≤ a*b := by rw [mul_comm]; exact mixed_bound hp' M L
  have hZ : Z*Zᴴ = fromBlocks (L*Lᴴ) (L*Mᴴ) (M*Lᴴ) (M*Mᴴ+N*Nᴴ) := by
    simp [Z,fromBlocks_conjTranspose,fromBlocks_multiply]
  have hS : S*Sᴴ = AudenaertScalar.symm (a^2) (a*b) (b^2+c^2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      simp [S,normTriangle,ScalarTriangle.triangle,AudenaertScalar.symm,a,b,c,pow_two,mul_comm]
  have h := upper_of_majorant hp lower (Z*Zᴴ) (posSemidef_self_mul_conjTranspose Z) (S*Sᴴ) (by
    intro W
    rw [hZ,hS]
    simp only [scalarCompression,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂,AudenaertScalar.symm,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.add_re,← Complex.ofReal_mul,Complex.ofReal_re]
    rw [norm_gram _ hp']
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb₂ (schattenNorm_nonneg _ _)))
      (add_le_add (mul_le_mul_of_nonneg_left hb₁ (schattenNorm_nonneg _ _))
        (mul_le_mul_of_nonneg_left hdiag (schattenNorm_nonneg _ _))))
  rw [norm_gram _ hp',norm_gram _ hp'] at h
  exact (sq_le_sq₀ (gramNorm_nonneg _ _) (gramNorm_nonneg _ _)).mp h

open RenyiChannels Renyi.HalfOrder

/-- For real entropy orders at least two, a proof of King's lower comparison
at the conjugate order in (1,2] suffices for all partners. -/
theorem qubit_additive_of_positive_lower {J P : Basis} {p : ℝ} (hp : 2 ≤ p)
    (C : Channel Qubit Qubit) (D : Channel J P)
    (lower : let T := (P.ι ⊕ P.ι) ⊕ (D.env.ι ⊕ D.env.ι)
      ∀ W : Matrix (T ⊕ T) (T ⊕ T) ℂ, W.PosSemidef →
      schattenNorm (scalarCompression (p/(p-1)) W) (p/(p-1)) ≤ schattenNorm W (p/(p-1))) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  have hp' : 1 < p := by linarith
  apply FromCompression.qubit_additive_of_upper hp'
  intro A B a b c d e f
  apply SquarePadding.rectangular_upper_of_square (show p ≠ 0 by linarith)
  exact fun L M N => triangle_of_positive_lower hp' lower L M N

end Renyi.KingDuality
