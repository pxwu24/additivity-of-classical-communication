import Renyi.KingDiagonalTransfer
import Renyi.KingAssemblyCore
import Renyi.KingGain
import Renyi.KingAggregation
import Renyi.KingPinching
import Renyi.FangCompression
import Renyi.OneSpectralBridge

/-! Positive-block compression in the conjugate range, followed by duality
and the channel theorem at every finite Rényi order above one.

The positive-block inequality is Christopher King's “Inequalities for trace norms
of 2 × 2 block matrices” (arXiv:quant-ph/0302069). The application to Schatten
norm compression uses Koenraad Audenaert's “On a norm compression inequality
for 2 × N partitioned block matrices” (arXiv:math/0702186). -/
noncomputable section
namespace Renyi.KingCompression
open Matrix HermitianMat RenyiAntinorm Renyi.AudenaertScalar
open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem diagonal_lower {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (A C : Matrix d d ℂ) (s : d → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hW : (fromBlocks A (KingTransfer.cross s) (KingTransfer.cross s) C).PosSemidef) :
    schattenNorm (symm (schattenNorm A p) (schattenNorm (KingTransfer.cross s) p) (schattenNorm C p)) p ≤
      schattenNorm (fromBlocks A (KingTransfer.cross s) (KingTransfer.cross s) C) p := by
  let S := KingTransfer.cross s
  let y (i : d) := (A i i).re
  let z (i : d) := (C i i).re
  have hp0 : 0 < p := by linarith
  have hA : A.PosSemidef := hW.submatrix Sum.inl
  have hC : C.PosSemidef := hW.submatrix Sum.inr
  have hy (i : d) : 0 ≤ y i := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
  have hz (i : d) : 0 ≤ z i := (Complex.nonneg_iff.mp (hC.diag_nonneg (i := i))).1
  have hps (i : d) : (s i)^2 ≤ y i * z i := by
    have h := (Complex.nonneg_iff.mp (KingTransfer.paired_minor_psd A C s hA hC hW i).det_nonneg).1
    apply sub_nonneg.mp
    simpa [y,z,AudenaertScalar.symm,Matrix.det_fin_two_of,Complex.mul_re,pow_two] using h
  have hX : 0 ≤ schattenNorm S p := schattenNorm_nonneg _ _
  have hY : 0 ≤ schattenNorm A p := schattenNorm_nonneg _ _
  have hZ : 0 ≤ schattenNorm C p := schattenNorm_nonneg _ _
  have hXm : (∑ i, s i^p) = schattenNorm S p ^ p := (KingAssemblyCore.norm_diag_pow hp0 s hs).symm
  have hYm : (∑ i, y i^p) ≤ schattenNorm A p ^ p :=
    (FangAggregation.sum_diag_rpow_le hA hp.le).trans_eq (KingAssemblyCore.norm_power_of_psd hp0 hA).symm
  have hZm : (∑ i, z i^p) ≤ schattenNorm C p ^ p :=
    (FangAggregation.sum_diag_rpow_le hC hp.le).trans_eq (KingAssemblyCore.norm_power_of_psd hp0 hC).symm
  have hcomp := KingAggregation.norm_gain_domain hp s y z hs hy hz hps hX hY hZ hXm hYm hZm
  have agg := KingAggregation.norm_gain_le_sum hp (KingGain.gain p)
    (fun _ _ _ _ ht _ ha hb hv => KingGain.gain_homogeneous ht.le ha hb hv)
    (KingGain.gain_zero p) (KingGain.gain_convex hp hp')
    (fun hv hY' hZ' => KingGain.gain_antitone hp hp' hv.1 hv.2.1 (by simpa using hv.2.2) hY' hZ')
    s y z hs hy hz hps hX hY hZ hXm hYm hZm
  have hi (i : d) := KingGain.gain_eq_trace (p := p) (hy i) (hz i) (hps i)
  simp only [hi,KingGain.gain_eq_trace hY hZ hcomp,KingAssemblyCore.norm_power_of_psd hp0 hA,
    KingAssemblyCore.norm_power_of_psd hp0 hC] at agg
  have hmatrix := KingTransfer.diagonal_lower hp hp' A C s hA hC hW
    (fun _ _ b hA' hC' hd => KingPinching.diagonal_logdet_ratio_le hA' hC' b hd)
  have htotal := agg.trans hmatrix
  apply (Real.rpow_le_rpow_iff (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _) hp0).mp
  rw [KingAssemblyCore.norm_power_of_psd hp0 (KingGain.symm_psd hY hZ hcomp),
    KingAssemblyCore.norm_power_of_psd hp0 hW]
  linarith

/-- The positive two-by-two block inequality in the dual range. -/
theorem positive_lower {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (W : Matrix (d ⊕ d) (d ⊕ d) ℂ) (hW : W.PosSemidef) :
    schattenNorm (KingDuality.scalarCompression p W) p ≤ schattenNorm W p :=
  KingAssemblyCore.arbitrary_of_diagonal (zero_lt_one.trans hp)
    (fun A C s hs hw => diagonal_lower hp hp' A C s hs hw) W hW

/-- Every qubit-to-qubit channel is strongly additive at every real order above one. -/
theorem qubit_strong_additivity {J P : RenyiChannels.Basis} {p : ℝ} (hp : 1 < p)
    (C : RenyiChannels.Channel Renyi.HalfOrder.Qubit Renyi.HalfOrder.Qubit) (D : RenyiChannels.Channel J P) :
    RenyiChannels.minEntropy p (C.tensor D) = RenyiChannels.minEntropy p C + RenyiChannels.minEntropy p D := by
  rcases lt_trichotomy p 2 with h|h|h
  · exact FangCompression.qubit_strong_additivity hp h C D
  · subst p
    exact FromCompression.qubit_two_strongly_additive C D
  · have hd : 0 < p-1 := sub_pos.mpr hp
    have hq : 1 < p/(p-1) := (lt_div_iff₀ hd).mpr (by linarith)
    have hq' : p/(p-1) < 2 := (div_lt_iff₀ hd).mpr (by linarith)
    exact KingDuality.qubit_additive_of_positive_lower h.le C D (fun W hW => positive_lower hq hq' W hW)

/-- The finite-order minimum, using the von Neumann entropy at the removable singularity. -/
def minimumAt {I O : RenyiChannels.Basis} (p : ℝ) (C : RenyiChannels.Channel I O) : ℝ :=
  if p = 1 then VonNeumann.minimumOutputVonNeumannBits (OneSpectralBridge.bundled C)
  else RenyiChannels.minEntropy p C

/-- Strong additivity simultaneously for all finite real orders at least one. -/
theorem qubit_strong_additivity_ge_one {J P : RenyiChannels.Basis} {p : ℝ} (hp : 1 ≤ p)
    (C : RenyiChannels.Channel Renyi.HalfOrder.Qubit Renyi.HalfOrder.Qubit) (D : RenyiChannels.Channel J P) :
    minimumAt p (C.tensor D) = minimumAt p C + minimumAt p D := by
  rcases hp.eq_or_lt with he|ht
  · subst p
    simpa [minimumAt,OneSpectralBridge.bundled_tensor] using
      VonNeumann.qubit_minimumOutputVonNeumannBits_stronglyAdditive
        (OneSpectralBridge.bundled C) (OneSpectralBridge.bundled D)
  · simpa [minimumAt,ht.ne'] using qubit_strong_additivity ht C D

end Renyi.KingCompression
