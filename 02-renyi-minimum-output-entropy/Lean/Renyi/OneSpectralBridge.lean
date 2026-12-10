import Renyi.VonNeumann
import Renyi.PureOutputOne

/-! The von Neumann minimum is independent of representing channels by their
bundled CPTP maps or by finite Kraus families and spectral decompositions. -/

noncomputable section
namespace Renyi.OneSpectralBridge

open RenyiChannels Matrix Renyi.VonNeumann
open scoped Matrix MatrixMap Kronecker ComplexOrder

variable {I O J P : RenyiChannels.Basis}

def bundled (C : Channel I O) : CPTPMap I.ι O.ι :=
  CPTPMap.of_kraus_CPTPMap C.K C.complete

theorem bundled_apply (C : Channel I O) (ρ : MState I.ι) :
    (bundled C ρ).m = C.apply ρ.m := by
  change (MatrixMap.of_kraus C.K C.K) ρ.m = _
  simp [MatrixMap.of_kraus,Channel.apply]

theorem bundled_tensor (C : Channel I O) (D : Channel J P) :
    bundled (C.tensor D) = bundled C ⊗ᶜᵖ bundled D := by
  apply CPTPMap.ext
  exact (MatrixMap.kron_of_kraus C.K D.K).symm

/-- Every bundled map has an actual finite trace-preserving Kraus presentation,
with the environment indexed by pairs of output and input coordinates. -/
theorem exists_bundled (Φ : CPTPMap I.ι O.ι) : ∃ C : Channel I O, bundled C = Φ := by
  obtain ⟨K,hK⟩ := Φ.cp.exists_kraus _
  have ht : (MatrixMap.of_kraus K K).IsTracePreserving := hK ▸ Φ.TP
  have hc : ∑ k, (K k)ᴴ * K k = 1 := by
    ext i j
    have h := ht (Matrix.of fun x y => if x = j then if y = i then 1 else 0 else 0)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    convert h using 1
    · simp [MatrixMap.of_kraus, Matrix.sum_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]
      congr! 2
      ring
    · simp [Matrix.one_apply, eq_comm]
  exact ⟨⟨O.prod I,K,hc⟩, CPTPMap.ext hK.symm⟩

/-- Bundled state having exactly the given spectral density matrix. -/
def ofSpectral (ρ : SpectralState I) : MState I.ι where
  M := ⟨ρ.matrix,ρ.matrix_positive.isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr ρ.matrix_positive
  tr := (HermitianMat.trace_eq_one_iff _).mpr ρ.matrix_trace

theorem vonNeumann_eq_sum {σ : MState I.ι} (ρ : SpectralState I) (h : ρ.matrix = σ.m) :
    Sᵥₙ σ = ∑ i, Real.negMulLog (ρ.w i) := by
  have e : σ.m.charpoly = (diagonal (fun i => (ρ.w i : ℂ))).charpoly := by
    rw [← h, SpectralState.matrix, charpoly_mul_comm, ← Matrix.mul_assoc,ρ.unitary, Matrix.one_mul]
  have hroots : σ.m.charpoly.roots = Finset.univ.val.map (fun i => (ρ.w i : ℂ)) := by
    rw [e, charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  have he := hroots.symm.trans σ.Hermitian.roots_charpoly_eq_eigenvalues
  have hh := congrArg (fun s : Multiset ℂ => (s.map (fun t => Real.negMulLog t.re)).sum) he
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re] at hh
  exact hh.symm

theorem minimum_eq_spectral (C : Channel I O) :
    minimumOutputVonNeumannBits (bundled C) =
      sInf {t : ℝ | ∃ (ρ : SpectralState I) (σ : SpectralState O),
        C.apply ρ.matrix = σ.matrix ∧ (∑ i, Real.negMulLog (σ.w i))/Real.log 2 = t} := by
  unfold minimumOutputVonNeumannBits
  congr 1
  ext t
  constructor
  · rintro ⟨R,rfl⟩
    obtain ⟨ρ,hr⟩ := SpectralState.exists_of_density (I := I) R.m R.psd R.tr'
    let S := bundled C R
    obtain ⟨σ,hs⟩ := SpectralState.exists_of_density (I := O) S.m S.psd S.tr'
    refine ⟨ρ,σ,?_,?_⟩
    · rw [hr,hs,bundled_apply]
    · exact congrArg (fun a : ℝ => a/Real.log 2) (vonNeumann_eq_sum σ hs).symm
  · rintro ⟨ρ,σ,h,rfl⟩
    refine ⟨ofSpectral ρ,?_⟩
    have hm : σ.matrix = (bundled C (ofSpectral ρ)).m := by
      rw [bundled_apply]; exact h.symm
    exact congrArg (fun a : ℝ => a/Real.log 2) (vonNeumann_eq_sum σ hm)

/-- Both definitions optimize precisely the same output entropy values. -/
theorem minimum_eq (C : Channel I O) :
    minimumOutputVonNeumannBits (bundled C) = PureOutputOne.minimum C :=
  minimum_eq_spectral C

private abbrev coordinates (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    RenyiChannels.Basis := ⟨A⟩

variable {A B D E : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype E] [DecidableEq E]

/-- An arbitrary CPTP tensor product has minimum entropy at least the second
factor's minimum entropy, in bits. -/
theorem minimum_tensor_ge_partner (Φ : CPTPMap A B) (Ω : CPTPMap D E) :
    minimumOutputVonNeumannBits Ω ≤ minimumOutputVonNeumannBits (Φ ⊗ᶜᵖ Ω) := by
  let _ : Nonempty B := (Φ (default : MState A)).nonempty
  let _ : Nonempty E := (Ω (default : MState D)).nonempty
  obtain ⟨C,hC⟩ := exists_bundled (I := coordinates A) (O := coordinates B) Φ
  obtain ⟨K,hK⟩ := exists_bundled (I := coordinates D) (O := coordinates E) Ω
  rw [← hC, ← hK, ← bundled_tensor, minimum_eq, minimum_eq]
  exact PureOutputOne.minimum_tensor_ge_partner C K

omit [Nonempty A] in
private theorem minimum_le_value (Φ : CPTPMap A B) (ρ : MState A) :
    minimumOutputVonNeumannBits Φ ≤ outputVonNeumannBits Φ ρ := by
  apply csInf_le _ (Set.mem_range_self ρ)
  refine ⟨0,?_⟩
  rintro _ ⟨σ,rfl⟩
  exact div_nonneg (Sᵥₙ_nonneg _) (Real.log_nonneg (by norm_num))

/-- A CPTP map with a pure output is strongly additive at order one against
every finite-dimensional partner. The input realizing the pure output may be mixed. -/
theorem pure_output_strong_additivity (Φ : CPTPMap A B) (Ω : CPTPMap D E)
    (pureOutput : ∃ (ρ : MState A) (ψ : Ket B), Φ ρ = MState.pure ψ) :
    minimumOutputVonNeumannBits (Φ ⊗ᶜᵖ Ω) =
      minimumOutputVonNeumannBits Φ + minimumOutputVonNeumannBits Ω := by
  obtain ⟨ρ,ψ,hρ⟩ := pureOutput
  have hzero : outputVonNeumannBits Φ ρ = 0 := by
    simp [outputVonNeumannBits,hρ,Sᵥₙ_of_pure_zero]
  obtain ⟨R,hR⟩ := exists_minimumOutputVonNeumannBits Φ
  have hmin : minimumOutputVonNeumannBits Φ = 0 := by
    apply le_antisymm ((minimum_le_value Φ ρ).trans_eq hzero)
    rw [← hR]
    exact div_nonneg (Sᵥₙ_nonneg _) (Real.log_nonneg (by norm_num))
  rw [hmin, zero_add]
  refine le_antisymm ?_ (minimum_tensor_ge_partner Φ Ω)
  obtain ⟨τ,hτ⟩ := exists_minimumOutputVonNeumannBits Ω
  calc
    _ ≤ outputVonNeumannBits (Φ ⊗ᶜᵖ Ω) (ρ ⊗ᴹ τ) := minimum_le_value _ _
    _ = outputVonNeumannBits Φ ρ + outputVonNeumannBits Ω τ := by
      simp only [outputVonNeumannBits, CPTPMap.prod_apply_prod, QubitAdditivity.entropy_prod, add_div]
    _ = _ := by rw [hzero,zero_add,hτ]

end Renyi.OneSpectralBridge
