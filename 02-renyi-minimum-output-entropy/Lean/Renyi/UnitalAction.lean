import Renyi.UnitalBranch
import Renyi.UnitalGeometryCore
import Renyi.ClassicalInput

noncomputable section
namespace Renyi.UnitalAction
open Matrix RenyiAntinorm Renyi.EntanglementBreaking RenyiChannels Renyi.HalfOrder Renyi.PureOutput
open UnitalBranch UnitalForm UnitalGeometry
open scoped Matrix MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000

def action {b e : Type*} [Fintype e] (f : QMat→QMat) (F : Fin 2 → Matrix b e ℂ) :
    Matrix (Fin 2 × b) (Fin 2 × b) ℂ := ∑ i, ∑ j, f (single i j 1) ⊗ₖ (F i * (F j)ᴴ)

theorem channel_action {J P : Basis} (C : Channel Qubit Qubit) (D : Channel J P)
    (x : Fin 2 × J.ι → ℂ) : (C.tensor D).apply (vecMulVec x (star x)) =
    action C.apply (fun i => coefficient D (fun j => x (i,j))) := by
  let X := vecMulVec x (star x)
  change (C.tensor D).apply X = _
  conv_lhs => rw [ClassicalInput.matrix_blocks (I:=Qubit) (J:=J) X]
  rw [ClassicalInput.apply_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ClassicalInput.apply_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Channel.tensor_apply,← SchmidtInputs.coefficient_cross]
  rfl

theorem action_mix {b e : Type*} [Fintype e] (f g : QMat→QMat) (t : ℝ) (F : Fin 2 → Matrix b e ℂ) :
    action (fun X => t • f X+(1-t) • g X) F = t • action f F+(1-t) • action g F := by
  simp only [action, add_kronecker, smul_kronecker,Finset.sum_add_distrib,Finset.smul_sum]

def rotate {e : Type*} (U : U2) (x : Fin 2 × e → ℂ) (i : Fin 2) (j : e) :=
  ∑ k, U.val i k * x (k,j)

def rotatedF {b e : Type*} (U : U2) (F : Fin 2 → Matrix b e ℂ) (i : Fin 2) :=
  ∑ k, U.val i k • F k

theorem rotate_coeff {J P : Basis} (D : Channel J P) (U : U2) (x : Fin 2 × J.ι → ℂ) (i : Fin 2) :
    coefficient D (rotate U x i) = rotatedF U (fun k => coefficient D (fun j => x (k,j))) i := by
  ext b e
  simp [rotatedF,rotate,coefficient,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,
    Fin.sum_univ_two,Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_left_comm]

def marginal {e : Type*} [Fintype e] (x : Fin 2 × e → ℂ) : QMat :=
  let X : Matrix (Fin 2) e ℂ := fun i j => x (i,j)
  X*Xᴴ

theorem rotate_balance {e : Type*} [Fintype e] (U : U2) (x : Fin 2 × e → ℂ) (i : Fin 2) :
    ∑ j, rotate U x i j * star (rotate U x i j) = conj U (marginal x) i i := by
  let X : Matrix (Fin 2) e ℂ := fun r j => x (r,j)
  have h : U.val*(X*Xᴴ)*U.valᴴ=(U.val*X)*(U.val*X)ᴴ := by simp [conjTranspose_mul,Matrix.mul_assoc]
  rw [show conj U (marginal x) = U.val*(X*Xᴴ)*U.valᴴ by rfl, h, Matrix.mul_apply]
  rfl

private theorem middle_entry {b e : Type*} [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (l : ℝ) (F : Fin 2 → Matrix b e ℂ) (i j : Fin 2) (a c : b) :
    (blockDiagonal F * ((1 : Matrix e e ℂ) ⊗ₖ H l) * (blockDiagonal F)ᴴ) (a,i) (c,j) =
      H l i j * (F i*(F j)ᴴ) a c := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,blockDiagonal_apply,one_apply,
    Finset.mul_sum,mul_assoc]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem branch_entry {b e : Type*} [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (l : ℝ) (V : U2) (F : Fin 2 → Matrix b e ℂ) (i j : Fin 2) (a c : b) :
    branch l V.val F (i,a) (j,c) =
      ∑ m, ∑ n, V.val i m * H l m n * star (V.val j n) * (F m*(F n)ᴴ) a c := by
  let M := blockDiagonal F * ((1 : Matrix e e ℂ) ⊗ₖ H l) * (blockDiagonal F)ᴴ
  change (liftedFrame (b:=b) V.val*M*(liftedFrame (b:=b) V.val)ᴴ) (i,a) (j,c) = _
  have left (z : b) (n : Fin 2) : (liftedFrame (b:=b) V.val*M) (i,a) (z,n) =
      ∑ m, V.val i m * M (a,m) (z,n) := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,liftedFrame,ite_mul]
  have hm (m n : Fin 2) : M (a,m) (c,n) = H l m n * (F m*(F n)ᴴ) a c :=
    middle_entry l F m n a c
  rw [Matrix.mul_apply]
  simp [Fintype.sum_prod_type,left,Matrix.conjTranspose_apply,liftedFrame,apply_ite,Fin.sum_univ_two,hm]
  ring


private theorem conj_single (U : U2) (m n i j : Fin 2) : conj U (single i j 1) m n = U.val m i * star (U.val n j) := by
  simp [conj,Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply,ite_and,mul_ite,ite_mul]

private theorem schur_entry (l : ℝ) (X : QMat) (i j : Fin 2) : schur l X i j = H l i j*X i j := by
  fin_cases i <;> fin_cases j <;> simp [schur,H,AudenaertScalar.symm]

private theorem conjugated (U V : U2) (l : ℝ) (a b i j : Fin 2) :
    conj V (schur l (conj U (single i j 1))) a b =
      ∑ m, ∑ n, V.val a m * H l m n * U.val m i * star (U.val n j) * star (V.val b n) := by
  unfold conj
  simp only [Matrix.mul_apply,schur_entry,Matrix.conjTranspose_apply]
  change (∑ k, (∑ q, V.val a q*(H l q k*conj U (single i j 1) q k))*star (V.val b k)) = _
  simp [conj_single, Fin.sum_univ_two]
  ring

theorem action_phase {b e : Type*} [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (U V : U2) (l : ℝ) (F : Fin 2 → Matrix b e ℂ) :
    action (fun X => conj V (schur l (conj U X))) F = branch l V.val (rotatedF U F) := by
  ext ⟨i,a⟩ ⟨j,c⟩
  rw [branch_entry]
  simp only [action,Matrix.sum_apply,Matrix.kronecker_apply,conjugated,rotatedF,Fin.sum_univ_two,conjTranspose_add,
    conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

end Renyi.UnitalAction
