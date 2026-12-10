import Renyi.AudenaertScalar
import Renyi.IntegerCompression

/-! # The triangular comparison from King's positive-block theorem

Audenaert's reduction for real Schatten orders at least four. King's theorem
appears explicitly as an input inequality on the positive block Gram matrix. -/
noncomputable section
namespace Renyi.AudenaertReduction
open Matrix HermitianMat RenyiAntinorm Renyi.GeneralCompression Renyi.AudenaertScalar
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem trace_le_norm₁ (A : Matrix d d ℂ) : A.trace.re ≤ schattenNorm A 1 := by
  have h := (Complex.re_le_norm _).trans (Matrix.abs_trace_le_traceNorm A)
  simpa only [Matrix.traceNorm_eq_sum_singularValues, schattenNorm_eq_sum_singularValues_rpow A
    (by norm_num : 0 < (1:ℝ)), Real.rpow_one, div_one] using h

/-- The ordinary Schatten triangle inequality for positive matrices, through
the dual norming power of their sum. -/
theorem psd_schatten_add {A B : Matrix d d ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {p : ℝ} (hp : 1 < p) :
    schattenNorm (A+B) p ≤ schattenNorm A p + schattenNorm B p := by
  let C : HermitianMat d ℂ := ⟨A+B,(hA.add hB).1⟩
  have hC : 0 ≤ C := HermitianMat.zero_le_iff.mpr (hA.add hB)
  let q := p/(p-1)
  let N := schattenNorm (A+B) p
  have hN : 0 ≤ N := schattenNorm_nonneg _ _
  have hq : 0 < q := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  have hprod : (p-1)*q = p := by dsimp [q]; field_simp [(sub_pos.mpr hp).ne']
  have hdual : 1/(1:ℝ) = 1/q+1/p := by dsimp [q]; field_simp; ring
  let W := (C^(p-1)).mat
  have hW : schattenNorm W q = N^(p-1) := by
    change schattenNorm (C^(p-1)).mat q = _
    rw [schattenNorm_pow_eq C hC q (p-1) hq (sub_pos.mpr hp),hprod]
    rfl
  have bound (D : Matrix d d ℂ) :
      (W*D).trace.re ≤ N^(p-1) * schattenNorm D p := by
    rw [← hW]
    exact (trace_le_norm₁ _).trans
      (schattenNorm_mul_le W D (by norm_num) hq (zero_lt_one.trans hp) hdual)
  have hmass : N^p = (W*(A+B)).trace.re := by
    change schattenNorm C.mat p ^ p = _
    rw [← trace_eq_schattenNorm_rpow C hC p (zero_lt_one.trans hp)]
    change ((C^p).mat).trace.re = _
    have h := HermitianMat.mat_rpow_add (A := C) (p := p-1) (q := 1) hC
      (by linarith : p-1+1 ≠ 0)
    rw [sub_add_cancel, HermitianMat.rpow_one] at h
    rw [h]
    rfl
  have h := add_le_add (bound A) (bound B)
  rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ← hmass, ← mul_add] at h
  rcases hN.eq_or_lt with hz | hz
  · change N ≤ _
    rw [← hz]
    exact add_nonneg (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _)
  · have e : N^p = N^(p-1)*N := by simpa using Real.rpow_add_one hz.ne' (p-1)
    rw [e] at h
    exact le_of_mul_le_mul_left h (Real.rpow_pos_of_pos hz _)

private theorem gram_block_norm (X : Matrix d d ℂ) {p : ℝ} (hp : 0 < p) :
    schattenNorm (X*Xᴴ) p = (gramNorm p X)^2 := by
  let H : HermitianMat d ℂ := ⟨X*Xᴴ,(posSemidef_self_mul_conjTranspose X).1⟩
  have hh : 0 ≤ H := HermitianMat.zero_le_iff.mpr (posSemidef_self_mul_conjTranspose X)
  have he : (H^p).trace = gramMass p X := by
    rw [HermitianMat.rpow_eq_cfc,HermitianMat.trace_eq_re_trace,HermitianMat.mat_cfc]
    change (cfc (fun x : ℝ => x^p) (X*Xᴴ)).trace.re = _
    rw [← CFC.rpow_eq_cfc_real (posSemidef_self_mul_conjTranspose X).nonneg]
    rfl
  change schattenNorm H.mat p = _
  rw [schattenNorm_hermitian_pow hh hp,he,gramNorm,← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (gramMass_nonneg p X)]
  congr 1
  push_cast
  field_simp

private theorem gram_adjoint (X : Matrix d d ℂ) {p : ℝ} (hp : 0 < p) :
    gramNorm p Xᴴ = gramNorm p X := by
  unfold gramNorm gramMass
  simp only [conjTranspose_conjTranspose]
  rw [trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self _),
    trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose _),
    PureOutput.complementary_moment X hp.ne']

private theorem gram_scalar (a b c : ℝ) :
    let S := ScalarTriangle.triangle a b c
    S*Sᴴ = symm (a^2) (a*b) (b^2+c^2) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    simp [ScalarTriangle.triangle, AudenaertScalar.symm, pow_two, mul_comm]

/-- King's positive two-by-two block compression, restricted to the Gram
matrix of the given triangle. The norm compression of a positive block matrix
is itself positive as included in the hypothesis. -/
def KingAt (L M N : Matrix d d ℂ) (p : ℝ) : Prop :=
  let Z := fromBlocks L (0 : Matrix d d ℂ) M N
  let K := symm (schattenNorm (L*Lᴴ) p) (schattenNorm (L*Mᴴ) p)
    (schattenNorm (M*Mᴴ+N*Nᴴ) p)
  K.PosSemidef ∧ trPower p (Z*Zᴴ) ≤ trPower p K

/-- All steps of Audenaert's reduction following King's positive-block
comparison. No integrality of the exponent is used. -/
theorem upper_of_king {p : ℝ} (hp : 1 < p) (L M N : Matrix d d ℂ) (hK : KingAt L M N p) :
    UpperCompressionAt p L M N := by
  have h₀ := zero_lt_one.trans hp
  let a := gramNorm p L
  let b := gramNorm p M
  let c := gramNorm p N
  let S := ScalarTriangle.triangle a b c
  have hs : (symm (a^2) (a*b) (b^2+c^2)).PosSemidef :=
    gram_scalar a b c ▸ posSemidef_self_mul_conjTranspose S
  have hc : schattenNorm (L*Mᴴ) p ≤ a*b := by
    have H := schattenNorm_mul_le L Mᴴ (r := p) (p := 2*p) (q := 2*p) h₀
      (mul_pos (by norm_num) h₀) (mul_pos (by norm_num) h₀) (by field_simp; ring)
    rw [IntegerCompression.schattenNorm_eq_gramNorm h₀, IntegerCompression.schattenNorm_eq_gramNorm h₀,
      gram_adjoint M h₀] at H
    exact H
  have hdd : schattenNorm (M*Mᴴ+N*Nᴴ) p ≤ b^2+c^2 := by
    have H := psd_schatten_add (posSemidef_self_mul_conjTranspose M) (posSemidef_self_mul_conjTranspose N) hp
    simpa only [gram_block_norm _ h₀] using H
  obtain ⟨hk,hm⟩ := hK
  have h := hm.trans (trPower_entrywise_mono hp.le hk hs (schattenNorm_nonneg _ _)
    (gram_block_norm L h₀).le hc hdd)
  rw [← gram_scalar] at h
  exact Real.rpow_le_rpow (gramMass_nonneg _ _) h (inv_nonneg.mpr (mul_pos (by norm_num) h₀).le)

end Renyi.AudenaertReduction
