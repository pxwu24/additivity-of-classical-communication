import Renyi.AudenaertReduction
import Renyi.SquarePadding

/-! Independent unitary changes of basis in two block coordinates reduce
a positive block matrix to one whose off-diagonal block is nonnegative
diagonal. The reduction preserves the full Schatten norm and each block
Schatten norm, for every positive real exponent. -/
noncomputable section
namespace Renyi.KingAlignment
open Matrix HermitianMat RenyiAntinorm Renyi.GeneralCompression
open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem schatten_isometric_sandwich {e : Type*} [Fintype e] [DecidableEq e]
    {p : ℝ} (hp : 0 < p) (A : Matrix d d ℂ) (U V : Matrix e d ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    schattenNorm (U*A*Vᴴ) p = schattenNorm A p := by
  let b := p/2
  have hb : 0 < b := half_pos hp
  rw [show p=2*b by dsimp [b]; ring, IntegerCompression.schattenNorm_eq_gramNorm hb,
    IntegerCompression.schattenNorm_eq_gramNorm hb]
  have h := BlockAlgebra.trace_gram_rpow_isometric_sandwich Aᴴ V U hV hU hb.ne'
  have eq : (U*A*Vᴴ)*(U*A*Vᴴ)ᴴ = (V*Aᴴ*Uᴴ)ᴴ*(V*Aᴴ*Uᴴ) := by
    simp [Matrix.mul_assoc]
  unfold gramNorm gramMass trPower
  rw [eq]
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
    congrArg (fun z : ℂ => z.re ^ (2*b)⁻¹) h

/-- The conjugating unitary, its block action, and the diagonal singular
values are provided independently of the exponent. -/
theorem positive_block_alignment (A Y C : Matrix d d ℂ)
    (h : (fromBlocks A Y Yᴴ C).PosSemidef) :
    ∃ (U V : Matrix.unitaryGroup d ℂ) (s : d → ℝ) (A' C' : Matrix d d ℂ),
      (∀ i, 0 ≤ s i) ∧
      A' = U.valᴴ * A * U.val ∧ C' = V.valᴴ * C * V.val ∧
      U.valᴴ * Y * V.val = diagonal (fun i => (s i : ℂ)) ∧
      (let S := diagonal (fun i => (s i : ℂ))
       (fromBlocks A' S S C').PosSemidef ∧
       ∀ p : ℝ, 0 < p →
         schattenNorm (fromBlocks A' S S C') p = schattenNorm (fromBlocks A Y Yᴴ C) p ∧
         schattenNorm A' p = schattenNorm A p ∧ schattenNorm S p = schattenNorm Y p ∧
         schattenNorm C' p = schattenNorm C p) := by
  let hY := Matrix.isHermitian_conjTranspose_mul_self Y
  let s : d → ℝ := fun i => Real.sqrt (hY.eigenvalues i)
  let S := diagonal (fun i => (s i : ℂ))
  obtain ⟨U,V,hs⟩ := exists_svd_sqrt_eigenvalues Y
  change Y = U.val*S*V.valᴴ at hs
  have u : U.valᴴ*U.val=1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
  have uu : U.val*U.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp U.prop
  have v : V.valᴴ*V.val=1 := Matrix.mem_unitaryGroup_iff'.mp V.prop
  have vv : V.val*V.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp V.prop
  have hS : Sᴴ=S := by simp [S,Matrix.diagonal_conjTranspose]
  have diag : U.valᴴ*Y*V.val = S := by
    rw [hs]
    calc
      _ = (U.valᴴ*U.val)*S*(V.valᴴ*V.val) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [u,v,Matrix.one_mul,Matrix.mul_one]
  let W := fromBlocks U.val (0 : Matrix d d ℂ) 0 V.val
  have wU : W*Wᴴ=1 := by
    simp [W,fromBlocks_conjTranspose,fromBlocks_multiply,uu,vv,fromBlocks_one]
  have blockEq : Wᴴ * fromBlocks A Y Yᴴ C * W =
      fromBlocks (U.valᴴ*A*U.val) S S (V.valᴴ*C*V.val) := by
    have rev : V.valᴴ*Yᴴ*U.val = S := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hS,Matrix.mul_assoc] using
        congrArg conjTranspose diag
    simp [W,fromBlocks_conjTranspose,fromBlocks_multiply,diag,rev]
  refine ⟨U,V,s,_,_,fun i => Real.sqrt_nonneg _,rfl,rfl,diag,?_,?_⟩
  · rw [← blockEq]
    exact h.conjTranspose_mul_mul_same W
  intro p hp
  constructor
  · rw [← blockEq]
    simpa only [conjTranspose_conjTranspose] using schatten_isometric_sandwich hp
      (fromBlocks A Y Yᴴ C) Wᴴ Wᴴ (by simpa using wU) (by simpa using wU)
  constructor
  · simpa only [conjTranspose_conjTranspose] using schatten_isometric_sandwich hp A
      U.valᴴ U.valᴴ (by simpa using uu) (by simpa using uu)
  constructor
  · change schattenNorm S p = _
    rw [←diag]
    simpa only [conjTranspose_conjTranspose] using schatten_isometric_sandwich hp Y
      U.valᴴ V.valᴴ (by simpa using uu) (by simpa using vv)
  · simpa only [conjTranspose_conjTranspose] using schatten_isometric_sandwich hp C
      V.valᴴ V.valᴴ (by simpa using vv) (by simpa using vv)

end Renyi.KingAlignment
