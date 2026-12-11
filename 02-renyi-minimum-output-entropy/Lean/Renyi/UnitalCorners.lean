import Renyi.UnitalGeometryCore

/-! The four corners of the admissible rectangle are phase dampings in
the equatorial Pauli bases, up to a diagonal output unitary. -/
noncomputable section
namespace Renyi.UnitalCorners
open Matrix Renyi.UnitalForm Renyi.UnitalGeometry
open scoped Matrix
private def raw : Bool → QMat
  | false => !![1,1;1,-1]
  | true => !![1,-Complex.I;1,Complex.I]
private def q : ℂ := (Real.sqrt (1/2) : ℝ)
private theorem qs : q*q = (1/2:ℂ) := by
  change ((Real.sqrt (1/2) : ℝ) : ℂ)*Real.sqrt (1/2) = _
  rw [←Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤1/2)]
  norm_num
private theorem qh : star q=q := by simp [q]
private theorem raw_gram (y : Bool) : (raw y)ᴴ*raw y = (2:ℂ) • 1 := by
  ext i j
  cases y <;> fin_cases i <;> fin_cases j <;>
    norm_num [raw,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,one_apply,Complex.star_def]
private def gate (y : Bool) : U2 := ⟨q • raw y, Matrix.mem_unitaryGroup_iff'.mpr (by
  change (q • raw y)ᴴ * (q • raw y) = 1
  rw [conjTranspose_smul,qh,Matrix.smul_mul,Matrix.mul_smul,smul_smul,qs,raw_gram,smul_smul]
  norm_num)⟩
private theorem in_eq (y : Bool) (X : QMat) :
    conj (gate y) X = (1/2:ℂ) • (raw y * X * (raw y)ᴴ) := by
  change (q • raw y)*X*(q • raw y)ᴴ=_
  rw [conjTranspose_smul,qh,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,qs]
private theorem out_eq (y : Bool) (X : QMat) :
    conj (gate y)⁻¹ X = (1/2:ℂ) • ((raw y)ᴴ * X * raw y) := by
  change (q • raw y)ᴴ*X*((q • raw y)ᴴ)ᴴ=_
  rw [conjTranspose_conjTranspose,conjTranspose_smul,qh,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,qs]

private theorem corner_eq (l : ℝ) (y : Bool) :
    (fun X => conj (gate y)⁻¹ (schur l (conj (gate y) X))) =
      normal l ((1+l)/2) (if y then -((1-l)/2) else (1-l)/2) := by
  funext X
  rw [out_eq,in_eq]
  ext i j
  cases y <;> fin_cases i <;> fin_cases j <;>
    simp [raw,schur,normal,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,conjTranspose_apply,Matrix.smul_apply] <;> ring_nf <;> norm_num [Complex.I_sq]

private theorem off (r : QMat) (hr : r.IsHermitian) : r 1 0=star (r 0 1) :=
  (congrFun₂ hr 1 0).symm

theorem cornerX (l : ℝ) (r : QMat) (hr : r.IsHermitian) (ht : r.trace=1) (hx : (r 0 1).re=0) :
    Balanced l r (normal l ((1+l)/2) ((1-l)/2)) := by
  have eq := corner_eq l false
  simp only [Bool.false_eq_true,ite_false] at eq
  rw [←eq]
  apply Balanced.phase
  intro i
  have h := off r hr
  have hs : r 0 1+r 1 0=0 := by rw [h,Complex.star_def,Complex.add_conj,hx]; norm_num
  rw [Matrix.trace_fin_two] at ht
  have d : r 1 1=1-r 0 0 := by linear_combination ht
  have w : r 1 0= -r 0 1 := by linear_combination hs
  rw [in_eq]
  fin_cases i <;> simp [raw,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,conjTranspose_apply,Matrix.smul_apply,d,w]
  all_goals ring

theorem cornerY (l : ℝ) (r : QMat) (hr : r.IsHermitian) (ht : r.trace=1) (hx : (r 0 1).im=0) :
    Balanced l r (normal l ((1+l)/2) (-((1-l)/2))) := by
  have eq := corner_eq l true
  simp only [ite_true] at eq
  rw [←eq]
  apply Balanced.phase
  intro i
  have hs : r 1 0=r 0 1 := by
    rw [off r hr]
    exact Complex.ext (by simp) (by simp [hx])
  rw [Matrix.trace_fin_two] at ht
  have d : r 1 1=1-r 0 0 := by linear_combination ht
  rw [in_eq]
  fin_cases i <;> simp [raw,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,conjTranspose_apply,Matrix.smul_apply,hs,d] <;> ring_nf <;> norm_num [Complex.I_sq]

private def Z : U2 := ⟨!![1,0;0,-1], Matrix.mem_unitaryGroup_iff'.mpr (by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,one_apply])⟩

private theorem flip {l u v : ℝ} {r : QMat} (h : Balanced l r (normal l u v)) :
    Balanced l r (normal l (-u) (-v)) := by
  have h' := twist (l:=l) (r:=r) (F:=normal l u v) 1 Z (by simpa using h)
  have eq : (fun X => conj Z (normal l u v (conj 1 X))) = normal l (-u) (-v) := by
    funext X
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conj,Z,normal,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply] <;> ring
  rwa [eq] at h'

private theorem interval_mix {x a : ℝ} (h : |x|≤a) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ t*a+(1-t)*(-a)=x := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  rcases (abs_nonneg x |>.trans h).eq_or_lt with hz|hp
  · exact ⟨0,by norm_num,by norm_num,by linarith⟩
  refine ⟨(x+a)/(2*a),div_nonneg (by linarith) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith),?_⟩
  field_simp
  ring

theorem diagonal (l u v : ℝ) (_hl : 0≤l) (_hl' : l≤1)
    (hu : |u|≤(1+l)/2) (hv : |v|≤(1-l)/2) (r : QMat) (hr : r.IsHermitian)
    (ht : r.trace=1) (hr01 : r 0 1=0) : Balanced l r (normal l u v) := by
  let a := (1+l)/2
  let b := (1-l)/2
  have x : Balanced l r (normal l a b) := cornerX l r hr ht (by rw [hr01]; rfl)
  have y : Balanced l r (normal l a (-b)) := cornerY l r hr ht (by rw [hr01]; rfl)
  have w : Balanced l r (normal l (-a) b) := by simpa using flip y
  obtain ⟨t,ht0,ht1,htu⟩ := interval_mix hu
  obtain ⟨s,hs0,hs1,hsv⟩ := interval_mix hv
  change t*a+(1-t)*(-a)=u at htu
  change s*b+(1-s)*(-b)=v at hsv
  have same (t a : ℝ) : t*a+(1-t)*a=a := by ring
  have top := normal_mix t ht0 ht1 x w
  have bot := normal_mix t ht0 ht1 y (flip x)
  rw [htu,same] at top bot
  have final := normal_mix s hs0 hs1 top bot
  rwa [same,hsv] at final
/-- The positive equatorial ray and its expectation on any qubit matrix. -/
theorem plus_ray : ∃ W : U2,
    conj W (Matrix.single 0 0 (1:ℂ)) = (!![1/2,1/2;1/2,1/2] : QMat) ∧
    ∀ X : QMat, (W.valᴴ * X * W.val) 0 0 = (X 0 0+X 0 1+X 1 0+X 1 1)/2 := by
  refine ⟨gate false,?_,?_⟩
  · rw [in_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [raw,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
        conjTranspose_apply,Matrix.smul_apply,Matrix.single_apply]
  · intro X
    have h : (gate false).valᴴ * X * (gate false).val =
        (1/2:ℂ) • ((raw false)ᴴ * X * raw false) := by
      change (q • raw false)ᴴ*X*(q • raw false)=_
      rw [conjTranspose_smul,qh,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,qs]
    rw [h]
    simp [raw,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Matrix.smul_apply]
    ring

end Renyi.UnitalCorners
