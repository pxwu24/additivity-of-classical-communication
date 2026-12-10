import Renyi.GeneralInput
import QuantumInfo.ForMathlib.HermitianMat.Rpow

/-! Powers and traces in a finite family of orthogonal control blocks. -/
noncomputable section
namespace Renyi.EntanglementBreaking
open Matrix RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {b ι o : Type*} [Fintype b] [Fintype ι] [Fintype o]
    [DecidableEq b] [DecidableEq ι] [DecidableEq o]

def blocks (T : ι → HermitianMat b ℂ) : HermitianMat (b × ι) ℂ :=
  ⟨Matrix.blockDiagonal (fun i => (T i).mat),by
    change (Matrix.blockDiagonal _)ᴴ = _
    simp⟩

theorem blocks_power (p : ℝ) (T : ι → HermitianMat b ℂ) : (blocks T)^p = blocks (fun i => (T i)^p) := by
  let U i := (T i).H.eigenvectorUnitary
  let W : Matrix.unitaryGroup (b × ι) ℂ := ⟨Matrix.blockDiagonal (fun i => (U i).val),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (blockDiagonal fun i => (U i).val)ᴴ * (blockDiagonal fun i => (U i).val) = 1
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have hu (i : ι) : (U i).valᴴ * (U i).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (U i).prop
    simp only [hu]
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : j=l <;> simp [blockDiagonal_apply,Matrix.one_apply,h,Prod.ext_iff]⟩
  let f (i : ι) (j : b) := (T i).H.eigenvalues j
  let D := HermitianMat.diagonal ℂ (fun x : b × ι => f x.2 x.1)
  have rep (g : ι → b → ℝ) :
      blocks (fun i => (HermitianMat.diagonal ℂ (g i)).conj (U i).val) =
      (HermitianMat.diagonal ℂ (fun x : b × ι => g x.2 x.1)).conj W.val := by
    apply HermitianMat.ext
    change (Matrix.blockDiagonal fun i => ((U i).val * Matrix.diagonal (fun j => (g i j : ℂ)) * (U i).valᴴ)) = _
    rw [blockDiagonal_mul,blockDiagonal_mul,blockDiagonal_diagonal,← blockDiagonal_conjTranspose]
    rfl
  have ht (i : ι) : T i = (HermitianMat.diagonal ℂ (f i)).conj (U i).val := (T i).eq_conj_diagonal
  have hx : blocks T = D.conj W.val := by
    calc blocks T = blocks (fun i => (HermitianMat.diagonal ℂ (f i)).conj (U i).val) := congrArg blocks (funext ht)
         _ = _ := rep f
  rw [hx,HermitianMat.rpow_conj_unitary,show D^p=HermitianMat.diagonal ℂ (fun x : b × ι => f x.2 x.1 ^p) from HermitianMat.rpow_diagonal _ _,← rep (fun i j => f i j ^ p)]
  apply congrArg blocks
  funext i
  rw [ht i,HermitianMat.rpow_conj_unitary,HermitianMat.rpow_diagonal]

theorem blocks_nonneg (T : ι → HermitianMat b ℂ) (h : ∀ i, 0 ≤ T i) : 0 ≤ blocks T := by
  let S (i : ι) := ((T i)^(1/2 : ℝ)).mat
  have hs (i : ι) : S i * (S i)ᴴ = (T i).mat := by
    simp only [S,HermitianMat.conjTranspose_mat,← HermitianMat.mat_rpow_add (h i) (by norm_num : (1/2 : ℝ) + 1/2 ≠ 0)]
    norm_num
  apply HermitianMat.zero_le_iff.mpr
  change (blockDiagonal _).PosSemidef
  simpa only [blockDiagonal_conjTranspose,← blockDiagonal_mul,hs] using Matrix.posSemidef_self_mul_conjTranspose (blockDiagonal S)

/-- Frame matrix on the first output tensor factor with the two control indices transposed. -/
def liftedFrame (V : Matrix o ι ℂ) : Matrix (o × b) (b × ι) ℂ :=
  fun x y => if x.2 = y.1 then V x.1 y.2 else 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq o] in
theorem lifted_gram (V : Matrix o ι ℂ) :
    (liftedFrame (b := b) V)ᴴ * liftedFrame (b := b) V = (1 : Matrix b b ℂ) ⊗ₖ (Vᴴ*V) := by
  ext ⟨j,i⟩ ⟨k,l⟩
  classical
  by_cases h : j=k
  · subst k
    simp [mul_apply,Fintype.sum_prod_type,liftedFrame,conjTranspose_apply,one_apply]
  · simp [mul_apply,Fintype.sum_prod_type,liftedFrame,conjTranspose_apply,one_apply,h,Ne.symm h]

omit [Fintype o] [DecidableEq o] in
theorem lifted_sandwich (V : Matrix o ι ℂ) (T : ι → Matrix b b ℂ) :
    liftedFrame (b := b) V * blockDiagonal T * (liftedFrame (b := b) V)ᴴ =
    ∑ i, (vecMulVec (fun x => V x i) (star (fun x => V x i))) ⊗ₖ T i := by
  classical
  ext ⟨x,j⟩ ⟨y,k⟩
  simp [mul_apply,Fintype.sum_prod_type,liftedFrame,blockDiagonal_apply,conjTranspose_apply,
    Matrix.sum_apply,vecMulVec_apply]
  rw [Finset.sum_comm]
  simp [apply_ite]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem block_weighted_trace (G : Matrix ι ι ℂ) (T : ι → Matrix b b ℂ) :
    (((1 : Matrix b b ℂ) ⊗ₖ G) * blockDiagonal T).trace = ∑ i, G i i * (T i).trace := by
  classical
  simp [trace,mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,one_apply,Finset.mul_sum]
  exact Finset.sum_comm

end Renyi.EntanglementBreaking
