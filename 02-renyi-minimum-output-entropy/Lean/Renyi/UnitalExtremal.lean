import Renyi.UnitalMax

/-! A maximal expectation in dimension two diagonalizes its Hermitian
operator. This is applied on the input and on the output of a channel. -/
noncomputable section
namespace Renyi.UnitalForm
open Matrix RenyiChannels Renyi.HalfOrder
open scoped Matrix ComplexOrder MatrixOrder

def flip : QUnit := ⟨!![0,1;1,0],by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,one_apply]⟩

theorem max_diagonal {A : QMat} (hA : A.PosSemidef)
    (h : ∀ W : QUnit, ((W.valᴴ*A*W.val) 0 0).re ≤ (A 0 0).re) : A 1 0 = 0 := by
  let U := hA.isHermitian.eigenvectorUnitary
  let f := hA.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (f i : ℂ))
  let a := (A 0 0).re
  have hu : U.valᴴ*U.val=1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
  have hu' : U.val*U.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp U.prop
  have he : A=U.val*D*U.valᴴ := hA.isHermitian.spectral_theorem
  have hh (V : QUnit) : ((U*V).valᴴ * A * (U*V).val) = V.valᴴ * D * V.val := by
    rw [he]
    change (U.val*V.val)ᴴ*(U.val*D*U.valᴴ)*(U.val*V.val)=_
    simp only [conjTranspose_mul,Matrix.mul_assoc,hu,Matrix.one_mul,← Matrix.mul_assoc U.valᴴ U.val]
  have hf (i : Fin 2) : f i ≤ a := by
    fin_cases i
    · have hn := h (U*1)
      rw [hh] at hn
      simpa [D] using hn
    · have hn := h (U*flip)
      rw [hh] at hn
      simpa [D,flip,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two] using hn
  let B := (a : ℂ) • (1 : QMat) - A
  have hb : B.PosSemidef := by
    let E := Matrix.diagonal (fun i => ((a-f i : ℝ) : ℂ))
    have hE : E.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast sub_nonneg.mpr (hf i))
    have e : E = (a : ℂ) • (1 : QMat) - D := by
      ext i j
      by_cases h : i=j <;> simp [E,D,Matrix.smul_apply,one_apply,h]
    convert (hE.mul_mul_conjTranspose_same U.val) using 1
    rw [e,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu',←he]
  have h00 : B 0 0 = 0 := by
    have hi := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := 0))).2
    simp [B,a,Matrix.smul_apply,Complex.ext_iff,hi.symm]
  have zero : B *ᵥ (Pi.single 0 1) = 0 := hb.dotProduct_mulVec_zero_iff.mp (by simp [h00])
  have hz := congrFun zero 1
  simpa [B,Matrix.smul_apply,Matrix.mulVec_single_one,one_apply] using hz
end Renyi.UnitalForm
