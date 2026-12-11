import Renyi.UnitalGeometryCore
import Renyi.DepolarizingChannel
import Renyi.ClassicalInput

noncomputable section
namespace Renyi.UnitalLower
open Matrix RenyiChannels Renyi.HalfOrder UnitalForm UnitalGeometry
open scoped Matrix MatrixOrder ComplexOrder

theorem restore (C : Channel Qubit Qubit) (U V : U2) (l u v : ℝ)
    (hc : ∀ X : QMat, V.valᴴ*C.apply (U.val*X*U.valᴴ)*V.val = normal l u v X) (X : QMat) :
    C.apply X = conj V (normal l u v (conj U⁻¹ X)) := by
  have hrev : conj U (conj U⁻¹ X)=X := by rw [←conj_mul]; simp
  have h := congrArg (conj V) (hc (conj U⁻¹ X))
  have unitV : V.val*V.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp V.prop
  change V.val*(V.valᴴ*C.apply (conj U (conj U⁻¹ X))*V.val)*V.valᴴ = _ at h
  rw [hrev,← Matrix.mul_assoc,← Matrix.mul_assoc,unitV,Matrix.one_mul,Matrix.mul_assoc,unitV,Matrix.mul_one] at h
  exact h

theorem witness_upper {l u v p : ℝ} (hp' : p<1) (hl : 0≤l) (hl' : l≤1)
    (C : Channel Qubit Qubit) (U V : U2)
    (hc : ∀ X : QMat, V.valᴴ*C.apply (U.val*X*U.valᴴ)*V.val = normal l u v X) :
    minMoment p C ≤ DepolarizingChannel.value l p := by
  let a := (1+l)/2
  let b := (1-l)/2
  let ρ : SpectralState Qubit := ⟨U.val,Matrix.mem_unitaryGroup_iff'.mp U.prop,
    ![1,0],by intro i; fin_cases i <;> norm_num,by simp [Fin.sum_univ_two]⟩
  let σ : SpectralState Qubit := ⟨V.val,Matrix.mem_unitaryGroup_iff'.mp V.prop,
    ![a,b],by intro i; fin_cases i <;> simp [a,b] <;> linarith,by simp [a,b,Fin.sum_univ_two]; ring⟩
  let X : QMat := diagonal (fun i => (ρ.w i : ℂ))
  have hX : ρ.matrix = conj U X := rfl
  have h : C.apply ρ.matrix=σ.matrix := by
    rw [restore C U V l u v hc,hX,conj_inv]
    change V.val * normal l u v X * V.valᴴ = V.val * diagonal (fun i => (σ.w i : ℂ)) * V.valᴴ
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normal,X,ρ,σ,a,b]
  have z := ClassicalInput.moment_ge_min hp' C ρ σ h
  simpa [σ,a,b,RenyiBounds.moment,Fin.sum_univ_two,DepolarizingChannel.value] using z

end Renyi.UnitalLower
