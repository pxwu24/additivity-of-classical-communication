import Renyi.HalfQubit
import Renyi.BlockAlgebra
import QuantumInfo.ForMathlib.Isometry

/-! Qubit channels represented by one or two Kraus operators attain a pure
output. The determinantal pencil gives an explicit rank-one input state and
the proof allows arbitrary Kraus labels. -/

noncomputable section
namespace Renyi.SmallEnvironment

open Matrix RenyiChannels Renyi.HalfQubit Renyi.PureOutput
open scoped Matrix ComplexOrder BigOperators

/-- A two-by-two coefficient pencil has a singular member on the unit sphere. -/
theorem unit_singular_pencil (A B : BlockAlgebra.Mat₂) :
    ∃ z w : ℂ, z * star z + w * star w = 1 ∧ (z • A + w • B).det = 0 := by
  obtain ⟨a,b,hab,hd⟩ := BlockAlgebra.exists_singular_pencil A B
  let d := Complex.normSq a + Complex.normSq b
  have hdpos : 0 < d := hab.elim
    (fun ha => add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ha) (Complex.normSq_nonneg b))
    (fun hb => add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (Complex.normSq_pos.mpr hb))
  let t := (Real.sqrt d)⁻¹
  have ht : t * t * d = 1 := by
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt hdpos.le, inv_mul_cancel₀ hdpos.ne']
  refine ⟨(t : ℂ) * a, (t : ℂ) * b, ?_, ?_⟩
  · rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
    exact_mod_cast (show Complex.normSq ((t : ℂ)*a) + Complex.normSq ((t : ℂ)*b) = 1 by
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_add]
      exact ht)
  · rw [← smul_smul, ← smul_smul, ← smul_add, Matrix.det_smul, hd, mul_zero]

/-- A unit input qubit and the pure output on its rank-one density matrix. -/
theorem exists_pure_output_vector (C : Channel Qubit Qubit) (h : C.env.dim ≤ 2) :
    ∃ (v : Fin 2 → ℂ) (σ : SpectralState Qubit), (∑ i, v i * star (v i)) = 1 ∧
      C.apply (vecMulVec v (star v)) = σ.matrix ∧ σ.IsPure := by
  let e : C.env.ι → Fin 2 := Fin.castLE h ∘ Fintype.equivFin C.env.ι
  have hinj : Function.Injective e := (Fin.castLE_injective h).comp (Fintype.equivFin _).injective
  let P := (1 : BlockAlgebra.Mat₂).submatrix id e
  have hP : Pᴴ * P = 1 := Matrix.submatrix_one_id_right_isometry hinj
  let A : Matrix (Fin 2) C.env.ι ℂ := fun i k => C.K k i 0
  let B : Matrix (Fin 2) C.env.ι ℂ := fun i k => C.K k i 1
  obtain ⟨z,w,hn,hd⟩ := unit_singular_pencil (A*Pᴴ) (B*Pᴴ)
  let v : Fin 2 → ℂ := ![z,w]
  have hv : ∑ i, v i * star (v i) = 1 := by simpa [v,Fin.sum_univ_two] using hn
  let X := coefficient C v
  have he : X = z • A + w • B := by
    ext i k
    change (∑ l : Fin 2, C.K k i l * v l) = z * C.K k i 0 + w * C.K k i 1
    simp [v,Fin.sum_univ_two,mul_comm]
  have hdX : (X*Pᴴ).det = 0 := by
    simpa only [he, Matrix.add_mul, Matrix.smul_mul] using hd
  have hGram : (X*Pᴴ)*(X*Pᴴ)ᴴ = X*Xᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᴴ P, hP, Matrix.one_mul]
  let H := C.apply (vecMulVec v (star v))
  obtain ⟨σ,hσ⟩ := SpectralState.exists_of_density (I := Qubit) H
    (C.preserves_positive (posSemidef_vecMulVec_self_star v)) ((C.preserves_trace _).trans hv)
  refine ⟨v,σ,hv,hσ.symm,isPure_of_det_zero σ ?_⟩
  rw [hσ, show H = X*Xᴴ from partner_output_gram C v, ← hGram, Matrix.det_mul, hdX, zero_mul]

theorem exists_pure_output (C : Channel Qubit Qubit) (h : C.env.dim ≤ 2) :
    ∃ (ρ σ : SpectralState Qubit), C.apply ρ.matrix = σ.matrix ∧ σ.IsPure := by
  obtain ⟨v,σ,hv,hσ,hp⟩ := exists_pure_output_vector C h
  obtain ⟨ρ,hρ⟩ := SpectralState.exists_of_density (I := Qubit) (vecMulVec v (star v))
    (posSemidef_vecMulVec_self_star _) hv
  exact ⟨ρ,σ,hρ ▸ hσ,hp⟩

/-- A qubit channel with at most two Kraus operators is strongly additive
with every finite partner throughout the entire interval below one. -/
theorem strongly_additive_below_one {J P : Basis} (C : Channel Qubit Qubit) (h : C.env.dim ≤ 2)
    (D : Channel J P) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D :=
  pure_output_strong_additivity C D (exists_pure_output C h) hp hp'

end Renyi.SmallEnvironment
