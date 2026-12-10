import Renyi.FangAssemblyCore
import Renyi.FangScalarMass
import Renyi.FangPinching
import Renyi.FangAggregation

/-! Fractional upper compression and strong additivity over the entire open
interval 1 < p < 2, including singular middle blocks and rectangular shapes.
The proof follows Kun Fang, “The classical capacity of generalized amplitude-damping channels and its strong-converse exponent”, Theorem 3 and Appendix A, arXiv:2609.14621. Fang's triangular Schatten exponent is q = 2p. -/
noncomputable section
namespace Renyi.FangCompression
open Matrix OAI.GAD RenyiAntinorm Renyi.GeneralCompression Renyi.FangAssemblyCore Renyi.FangPinching
open scoped Matrix MatrixOrder ComplexOrder

theorem diagonal_upper_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 1 < p) (hp' : p < 2) (s : ι → ℝ) (B C : Matrix ι ι ℂ) :
    SquareMassBound p (diagonal (fun i => (s i : ℂ))) B C := by
  let A : Matrix ι ι ℂ := diagonal (fun i => (s i : ℂ))
  let x (i : ι) := s i ^ 2
  let y (i : ι) := (gram B i i).re
  let z (i : ι) := ((Cᴴ*C) i i).re
  have hx (i : ι) : 0 ≤ x i := sq_nonneg _
  have hy (i : ι) : 0 ≤ y i :=
    (Complex.nonneg_iff.mp ((posSemidef_self_mul_conjTranspose B).diag_nonneg (i := i))).1
  have hz (i : ι) : 0 ≤ z i :=
    (Complex.nonneg_iff.mp ((posSemidef_conjTranspose_mul_self C).diag_nonneg (i := i))).1
  have hp0 := zero_lt_one.trans hp
  have hX : (∑ i, x i ^ p) = (gramNorm p A ^ 2)^p := by
    rw [norm_square_power hp0, mass_eq_sum_diag_power]
  have hY : (∑ i, y i ^ p) ≤ (gramNorm p B ^ 2)^p := by
    rw [norm_square_power hp0]
    exact FangAggregation.sum_diag_rpow_le (posSemidef_self_mul_conjTranspose B) hp.le
  have hZ : (∑ i, z i ^ p) ≤ (gramNorm p C ^ 2)^p := by
    rw [norm_square_power hp0, ← mass_adjoint hp0.ne']
    exact FangAggregation.sum_diag_rpow_le (posSemidef_conjTranspose_mul_self C) hp.le
  have agg := FangAggregation.sum_gain_le hp (gain p)
    (fun _ _ _ _ ht hu hv hw => gain_homogeneous ht.le hu hv hw)
    (fun _ _ hy hz => gain_zero hp hp' hy hz) (gain_concave hp hp')
    (fun ha hb hc hd => gain_mono hp hp' zero_le_one ha hb hc hd)
    x y z hx hy hz (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hX hY hZ
  have pin := diagonal_gain_bound hp hp' s B C
  change gramMass p (fromBlocks A B C 0) - gramMass p A - gramMass p B - gramMass p C ≤
    ∑ i, gain p (x i) (y i) (z i) at pin
  have cmp := pin.trans agg
  unfold gain at cmp
  rw [norm_square_power hp0, norm_square_power hp0, norm_square_power hp0] at cmp
  change gramMass p (fromBlocks A B C 0) ≤
    gramMass p (ScalarTriangle.triangle (gramNorm p C) (gramNorm p A) (gramNorm p B))
  rw [FangScalarMass.scalar_mass_eigen hp _ _ _
    (gramNorm_nonneg _ _) (gramNorm_nonneg _ _) (gramNorm_nonneg _ _)]
  linarith

/-- Upper compression of three arbitrary square matrices. -/
theorem square_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 1 < p) (hp' : p < 2) (L M N : Matrix ι ι ℂ) :
    UpperCompressionAt p L M N := by
  obtain ⟨U,V,s,_,hM⟩ := exists_unitary_singular_decomposition M
  exact upper_of_square_mass (zero_lt_one.trans hp) L M N
    (square_mass_of_decomposition (zero_lt_one.trans hp).ne' M N L U V s hM
      (diagonal_upper_mass hp hp' s))

/-- Fang's upper triangular compression at Schatten index 2p. -/
theorem rectangular_upper {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq t] [DecidableEq u]
    {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (L : Matrix r t ℂ) (M : Matrix s t ℂ) (N : Matrix s u ℂ) : UpperCompressionAt p L M N :=
  SquarePadding.rectangular_upper_of_square (zero_lt_one.trans hp).ne' L M N (square_upper hp hp')

/-- No additional channel or matrix hypotheses occur. -/
theorem qubit_strong_additivity {J P : RenyiChannels.Basis} {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (C : RenyiChannels.Channel Renyi.HalfOrder.Qubit Renyi.HalfOrder.Qubit) (D : RenyiChannels.Channel J P) :
    RenyiChannels.minEntropy p (C.tensor D) = RenyiChannels.minEntropy p C + RenyiChannels.minEntropy p D := by
  apply FromCompression.qubit_additive_of_upper hp
  intro A B a b c d e f
  exact rectangular_upper hp hp' _ _ _

end Renyi.FangCompression
