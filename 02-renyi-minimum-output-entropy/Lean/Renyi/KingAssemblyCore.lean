import Renyi.FangAssemblyCore
import Renyi.AudenaertReduction
import Renyi.IntegerCompression
import Renyi.KingDuality
import Renyi.KingAlignment

/-! From the diagonal-cross-block norm bound to King's lower compression. -/
noncomputable section
namespace Renyi.KingAssemblyCore
open Matrix HermitianMat RenyiAntinorm Renyi.AudenaertScalar
open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem norm_power_of_psd {p : ℝ} (hp : 0 < p) {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    schattenNorm A p ^ p = trPower p A := by
  let H : HermitianMat d ℂ := ⟨A,hA.1⟩
  have hh : 0 ≤ H := HermitianMat.zero_le_iff.mpr hA
  change schattenNorm H.mat p ^ p = _
  rw [←trace_eq_schattenNorm_rpow H hh p hp,HermitianMat.rpow_eq_cfc,
    HermitianMat.trace_eq_re_trace,HermitianMat.mat_cfc]
  change (cfc (fun x : ℝ => x^p) A).trace.re = (A^p).trace.re
  rw [←CFC.rpow_eq_cfc_real hA.nonneg]

theorem norm_diag_pow {p : ℝ} (hp : 0 < p) (s : d → ℝ) (hs : ∀ i, 0 ≤ s i) :
    schattenNorm (diagonal (fun i => (s i : ℂ))) p ^ p = ∑ i, (s i)^p := by
  have hA : (diagonal (fun i => (s i : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast hs i)
  rw [norm_power_of_psd hp hA, trPower, CFC.rpow_eq_cfc_real hA.nonneg]
  trans (diagonal (fun i => ((s i ^ p : ℝ) : ℂ))).trace.re
  · exact congrArg (fun (Z : Matrix d d ℂ) => Z.trace.re) (Matrix.cfc_diagonal s (fun x => x^p))
  · simp [Matrix.trace_diagonal,Complex.re_sum]

theorem adjoint_schatten {p : ℝ} (hp : 0 < p) (Y : Matrix d d ℂ) :
    schattenNorm Yᴴ p = schattenNorm Y p := by
  let q := p/2
  have hq : 0 < q := half_pos hp
  rw [show p=2*q by dsimp [q]; ring, IntegerCompression.schattenNorm_eq_gramNorm hq,
    IntegerCompression.schattenNorm_eq_gramNorm hq]
  unfold GeneralCompression.gramNorm
  change trPower q (Yᴴ * Yᴴᴴ) ^ (2*q)⁻¹ = _
  rw [conjTranspose_conjTranspose,FangAssemblyCore.mass_adjoint hq.ne']

theorem arbitrary_of_diagonal {p : ℝ} (hp : 0 < p)
    (hd : ∀ (A C : Matrix d d ℂ) (s : d → ℝ), (∀ i, 0 ≤ s i) →
      let S := diagonal (fun i => (s i : ℂ))
      (fromBlocks A S S C).PosSemidef →
      schattenNorm (symm (schattenNorm A p) (schattenNorm S p) (schattenNorm C p)) p ≤
        schattenNorm (fromBlocks A S S C) p)
    (W : Matrix (d ⊕ d) (d ⊕ d) ℂ) (h : W.PosSemidef) :
    schattenNorm (KingDuality.scalarCompression p W) p ≤ schattenNorm W p := by
  let A := W.toBlocks₁₁
  let Y := W.toBlocks₁₂
  let C := W.toBlocks₂₂
  have h21 : W.toBlocks₂₁ = Yᴴ := by
    ext i j
    exact (congrFun (congrFun h.1 (Sum.inr i)) (Sum.inl j)).symm
  have hw : fromBlocks A Y Yᴴ C = W := by
    rw [← h21]
    exact fromBlocks_toBlocks W
  obtain ⟨U,V,s,A',C',hs,_,_,_,hA',hn⟩ :=
    KingAlignment.positive_block_alignment A Y C (hw.symm ▸ h)
  obtain ⟨hZ,hA,hB,hC⟩ := hn p hp
  have bound := hd A' C' s hs hA'
  rw [hZ, hA,hB,hC,hw] at bound
  simpa only [KingDuality.scalarCompression, h21,adjoint_schatten hp,
    AudenaertScalar.symm,A,Y,C] using bound

end Renyi.KingAssemblyCore
