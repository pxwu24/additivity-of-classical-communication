import Renyi.UnitalForm

/-! Geometry of balanced mixtures of rotated phase-damping maps. -/
noncomputable section
namespace Renyi.UnitalGeometry
open Matrix Renyi.UnitalForm
open scoped Matrix
abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ

def conj (U : U2) (X : QMat) : QMat := U.val*X*U.valᴴ

def schur (l : ℝ) (X : QMat) : QMat := !![X 0 0,(l:ℂ)*X 0 1;(l:ℂ)*X 1 0,X 1 1]

inductive Balanced (l : ℝ) (r : QMat) : (QMat → QMat) → Prop where
  | phase (U V : U2) (hb : ∀ i, conj U r i i = 1/2) :
      Balanced l r (fun X => conj V (schur l (conj U X)))
  | mix {F G : QMat → QMat} (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
      (hF : Balanced l r F) (hG : Balanced l r G) :
      Balanced l r (fun X => t • F X + (1-t) • G X)

theorem conj_mul (V U : U2) (X : QMat) : conj (V*U) X = conj V (conj U X) := by
  simp [conj,Matrix.mul_assoc]

@[simp] theorem conj_one (X : QMat) : conj 1 X=X := by simp [conj]

theorem conj_inv (U : U2) (X : QMat) : conj U⁻¹ (conj U X) = X := by rw [←conj_mul]; simp

theorem conj_herm (U : U2) {r : QMat} (hr : r.IsHermitian) : (conj U r).IsHermitian := by
  change (U.val*r*U.valᴴ)ᴴ = U.val*r*U.valᴴ
  simp [hr.eq,Matrix.mul_assoc]

theorem conj_trace (U : U2) (r : QMat) : (conj U r).trace = r.trace := by
  have hu : U.valᴴ * U.val = 1 := Matrix.UnitaryGroup.star_mul_self U
  rw [conj,trace_mul_cycle,hu,Matrix.one_mul]

theorem twist {l : ℝ} {r : QMat} {F : QMat → QMat} (U V : U2)
    (h : Balanced l (conj U r) F) : Balanced l r (fun X => conj V (F (conj U X))) := by
  induction h with
  | phase U' V' hb =>
    simpa only [conj_mul] using (Balanced.phase (l:=l) (r:=r) (U'*U) (V*V') (by simpa only [conj_mul] using hb))
  | mix t ht ht' _ _ ih jh =>
    simpa only [conj,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] using
      (Balanced.mix t ht ht' ih jh)

theorem normal_mix {l u v u' v' : ℝ} {r : QMat} (t : ℝ) (ht : 0≤t) (ht' : t≤1)
    (h : Balanced l r (normal l u v)) (h' : Balanced l r (normal l u' v')) :
    Balanced l r (normal l (t*u+(1-t)*u') (t*v+(1-t)*v')) := by
  have eq : normal l (t*u+(1-t)*u') (t*v+(1-t)*v') =
      (fun X => t • normal l u v X + (1-t) • normal l u' v' X) := by
    funext X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normal,Complex.real_smul] <;> ring
  rw [eq]
  exact Balanced.mix t ht ht' h h'

end Renyi.UnitalGeometry
