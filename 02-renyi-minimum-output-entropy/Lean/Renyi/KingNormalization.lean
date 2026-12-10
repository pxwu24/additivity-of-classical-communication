import QuantumInfo.ForMathlib.HermitianMat.Sqrt
import Renyi.HermitianKlein
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
set_option maxHeartbeats 1200000
namespace Renyi.KingNormalization
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem normalized_schur (U : Matrix d d ℂ)
    (h : (fromBlocks (1 : Matrix d d ℂ) U Uᴴ 1).PosDef) :
    (1-U*Uᴴ).PosDef := by
  let T := fromBlocks (1 : Matrix d d ℂ) (-U) 0 (1 : Matrix d d ℂ)
  have iT : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [T]
  have ht := h.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit iT)
  have ee : T * fromBlocks 1 U Uᴴ 1 * Tᴴ = fromBlocks (1-U*Uᴴ) (0 : Matrix d d ℂ) 0 1 := by
    simp [T,fromBlocks_multiply,fromBlocks_conjTranspose,sub_eq_add_neg,add_comm]
  rw [ee] at ht
  exact ht.submatrix (e := Sum.inl) Sum.inl_injective

/-- Put both diagonal blocks equal to the identity before applying the
Schur complement and Hadamard's determinant bound. -/
theorem whitened_schur {A C : Matrix d d ℂ} (hA : A.PosDef) (hC : C.PosDef)
    (b : d → ℝ) (hW : (fromBlocks A (diagonal (fun i => (b i : ℂ))) (diagonal (fun i => (b i : ℂ))) C).PosDef) :
    let P := (HermitianMat.sqrt (⟨A,hA.isHermitian⟩ : HermitianMat d ℂ)).mat
    let Q := (HermitianMat.sqrt (⟨C,hC.isHermitian⟩ : HermitianMat d ℂ)).mat
    let Y := diagonal (fun i => (b i : ℂ))
    let U := P⁻¹ * Y * Q⁻¹
    (1-U*Uᴴ).PosDef ∧ (fromBlocks A Y Y C).det = A.det*C.det*(1-U*Uᴴ).det := by
  let H : HermitianMat d ℂ := ⟨A,hA.isHermitian⟩
  let K : HermitianMat d ℂ := ⟨C,hC.isHermitian⟩
  let P := H.sqrt.mat
  let Q := K.sqrt.mat
  let Y := diagonal (fun i => (b i : ℂ))
  let U := P⁻¹ * Y * Q⁻¹
  let I := fromBlocks (1 : Matrix d d ℂ) U Uᴴ 1
  let W := fromBlocks A Y Y C
  let D := fromBlocks P (0 : Matrix d d ℂ) 0 Q
  let V := fromBlocks P⁻¹ (0 : Matrix d d ℂ) 0 Q⁻¹
  have hP : P.PosDef := HermitianMat.sqrt_posDef hA
  have hQ : Q.PosDef := HermitianMat.sqrt_posDef hC
  have p₂ : P*P = A := HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hA.posSemidef)
  have q₂ : Q*Q = C := HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hC.posSemidef)
  have punit := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have qunit := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hp₁ := Matrix.mul_nonsing_inv _ punit
  have hp₂ := Matrix.nonsing_inv_mul _ punit
  have hq₁ := Matrix.mul_nonsing_inv _ qunit
  have hq₂ := Matrix.nonsing_inv_mul _ qunit
  have hY : Yᴴ = Y := by simp [Y]
  have pds : Pᴴ=P := hP.isHermitian.eq
  have qds : Qᴴ=Q := hQ.isHermitian.eq
  have pis : P⁻¹ᴴ=P⁻¹ := hP.inv.isHermitian.eq
  have qis : Q⁻¹ᴴ=Q⁻¹ := hQ.inv.isHermitian.eq
  have iv : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa only [V,det_fromBlocks_zero₁₂,Matrix.det_nonsing_inv,Ring.inverse_eq_inv] using punit.inv.mul qunit.inv
  have vd : D*V = 1 := by simp [V,D,fromBlocks_multiply,hp₁,hq₁,fromBlocks_one]
  have hh : V * W * Vᴴ = I := by
    simp only [V,W,I,fromBlocks_conjTranspose,fromBlocks_multiply,pis,qis,conjTranspose_zero,
      add_zero,zero_add,Matrix.mul_zero,Matrix.zero_mul]
    congr 1
    · rw [← p₂,← Matrix.mul_assoc,hp₂,Matrix.one_mul,hp₁]
    · simp [U,conjTranspose_mul,hY,pis,qis,Matrix.mul_assoc]
    · rw [← q₂,← Matrix.mul_assoc,hq₂,Matrix.one_mul,hq₁]
  have hi : I.PosDef := hh ▸ hW.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit iv)
  have hx := normalized_schur U hi
  refine ⟨hx,?_⟩
  have dw : D * I * Dᴴ = W := by
    rw [← hh, ← Matrix.mul_assoc, ← Matrix.mul_assoc,vd,Matrix.one_mul,Matrix.mul_assoc,
      ← Matrix.conjTranspose_mul,vd,Matrix.conjTranspose_one,Matrix.mul_one]
  have dd : Dᴴ = D := by simp [D,fromBlocks_conjTranspose,pds,qds]
  have di : I.det = (1-U*Uᴴ).det := Matrix.det_fromBlocks_one₂₂ _ _ _
  have hprod := congrArg Matrix.det dw
  rw [dd, Matrix.det_mul, Matrix.det_mul, di, show D.det=P.det*Q.det by simp [D]] at hprod
  change W.det = A.det*C.det*(1-U*Uᴴ).det
  rw [← hprod,← p₂,← q₂,Matrix.det_mul,Matrix.det_mul]
  ring

end Renyi.KingNormalization
