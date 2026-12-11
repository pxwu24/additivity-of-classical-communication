import Renyi.OneSpectralBridge
import Renyi.HalfQubit
import Renyi.HalfOrder

/-! A single output of every qubit-output channel realizes the half-order
minimum and the second-order maximum. Both are controlled by its determinant. -/
noncomputable section
namespace Renyi.QubitBenchmark
open Matrix RenyiChannels RenyiBounds Renyi.HalfOrder
open scoped BigOperators

theorem moment_two (w : SpectralState Qubit) :
    moment 2 w.w = 1 - 2*w.matrix.det.re := by
  change (∑ i : Fin 2, (w.w i)^(2:ℝ)) = _
  have ht : w.w 0+w.w 1=1 := by simpa only [Fin.sum_univ_two] using w.total
  rw [Fin.sum_univ_two,Real.rpow_two,Real.rpow_two,qubit_state_det]
  nlinarith [congrArg (fun t : ℝ => t^2) ht]

/-- No dimension restriction on the input or the Kraus space is needed. -/
theorem exists_output {I : Basis} (C : Channel I Qubit) :
    ∃ (v : SpectralState I) (w : SpectralState Qubit), C.apply v.matrix=w.matrix ∧
      minMoment (1/2) C = moment (1/2) w.w ∧ maxMoment 2 C=moment 2 w.w := by
  let Φ := OneSpectralBridge.bundled C
  let f (s : MState I.ι) := (Φ s).m.det.re
  have hc : Continuous (fun s : MState I.ι => Φ s) := map_continuous Φ.toPTPMap
  have hc' : Continuous (fun s : MState I.ι => (Φ s).m) :=
    HermitianMat.continuous_mat.comp (MState.Continuous_HermitianMat.comp hc)
  have hd : Continuous f := Complex.continuous_re.comp hc'.matrix_det
  obtain ⟨s,_,hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hd.continuousOn
  obtain ⟨v,hv⟩ := SpectralState.exists_of_density (I := I) s.m s.psd s.tr'
  obtain ⟨w,hw⟩ := SpectralState.exists_of_density (I := Qubit) (Φ s).m (Φ s).psd (Φ s).tr'
  have hout : C.apply v.matrix=w.matrix := by rw [hv,hw,OneSpectralBridge.bundled_apply]
  have hdet (u : SpectralState I) (z : SpectralState Qubit) (he : C.apply u.matrix=z.matrix) :
      w.matrix.det.re ≤ z.matrix.det.re := by
    have h := isMinOn_iff.mp hmin (OneSpectralBridge.ofSpectral u) (Set.mem_univ _)
    change (Φ s).m.det.re ≤ (Φ (OneSpectralBridge.ofSpectral u)).m.det.re at h
    rw [← hw,OneSpectralBridge.bundled_apply] at h
    change w.matrix.det.re ≤ (C.apply u.matrix).det.re at h
    rwa [he] at h
  refine ⟨v,w,hout,?_,?_⟩
  · let att : AttainsMoment (1/2) C (moment (1/2) w.w) := ⟨v,w,hout,rfl⟩
    have hb : BddBelow {m | AttainsMoment (1/2) C m} := by
      refine ⟨1,?_⟩
      rintro m ⟨_,z,_,rfl⟩
      exact z.one_le_moment (by norm_num)
    refine le_antisymm (csInf_le hb att) (le_csInf ⟨_,att⟩ ?_)
    rintro m ⟨u,z,he,rfl⟩
    have h := Real.sqrt_le_sqrt (hdet u z he)
    have hw' := HalfQubit.half_moment_sq_eq w
    have hz' := HalfQubit.half_moment_sq_eq z
    nlinarith [w.one_le_moment (p := 1/2) (by norm_num),z.one_le_moment (p := 1/2) (by norm_num)]
  · let att : AttainsMoment 2 C (moment 2 w.w) := ⟨v,w,hout,rfl⟩
    refine le_antisymm (csSup_le ⟨_,att⟩ ?_) (le_csSup (PureOutput.bounded_moments C (by norm_num)) att)
    rintro m ⟨u,z,he,rfl⟩
    rw [moment_two,moment_two]
    linarith [hdet u z he]

end Renyi.QubitBenchmark
