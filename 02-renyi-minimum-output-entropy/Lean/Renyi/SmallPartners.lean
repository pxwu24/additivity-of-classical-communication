import Renyi.FromCompression
import Renyi.BoundedCompression
import Mathlib.Data.Matrix.Basis

/-! Bounded output or environment dimensions and tensor powers. The analytic
weighted-minimizer step of Section 5 is explicit in these statements. -/
noncomputable section
namespace Renyi.SmallPartners
open Matrix RenyiChannels Renyi.HalfOrder Renyi.BoundedCompression Renyi.FromCompression
open scoped Matrix Kronecker

private lemma channel_add {I O : Basis} (C : Channel I O) (X Y : Matrix I.ι I.ι ℂ) :
    C.apply (X+Y) = C.apply X + C.apply Y := by
  simp [Channel.apply,Matrix.add_mul,Matrix.mul_add,Finset.sum_add_distrib]

/-- Changing the Kraus representation of the second channel preserves its
tensor-product action on entangled inputs as well. -/
theorem tensor_congr_right {I O J P : Basis} (C : Channel I O) (D E : Channel J P)
    (heq : ∀ X, D.apply X = E.apply X) (X : Matrix (I.prod J).ι (I.prod J).ι ℂ) :
    (C.tensor D).apply X = (C.tensor E).apply X := by
  induction X using Matrix.induction_on
  case h_add A B ha hb =>
    rw [channel_add,channel_add,ha,hb]
  case h_std_basis i j z =>
    obtain ⟨i,j'⟩ := i
    obtain ⟨k,l⟩ := j
    have he : (single (i,j') (k,l) z : Matrix (I.prod J).ι (I.prod J).ι ℂ) =
        single i k z ⊗ₖ single j' l (1:ℂ) := by rw [single_kronecker_single, mul_one]
    rw [he, Channel.tensor_apply, Channel.tensor_apply, heq]

/-- The minimal number of Kraus operators is the Choi rank. This formulation
uses the equivalent existence of a representation with bounded cardinality. -/
def HasKrausRepresentationAtMost {J P : Basis} (D : Channel J P) (d : ℕ) : Prop :=
  ∃ E : Channel J P, E.env.dim ≤ d ∧ ∀ X, D.apply X = E.apply X

/-- Matrix compression at one square size implies additivity for a partner
whose output or chosen Kraus dimension is bounded, given the weighted
witness step in that shape. -/
theorem additive_with_bounded_representation {J P : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (D : Channel J P) {d : ℕ} (hsq : SquareLower p d)
    (hsize : P.dim ≤ d ∨ D.env.dim ≤ d)
    (hw : HasWeightedWitness p P.ι P.ι D.env.ι D.env.ι) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  apply qubit_additive_of_lower hp hp'
  intro A B a b c e f g
  exact lower_of_bounded_shape hp.ne' hsq hsize hw _ _ _

/-- The same result depends only on the existence of a small Kraus
representation; the optimized values can use any presentation of the partner. -/
theorem additive_with_bounded_partner {J P : Basis} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (D : Channel J P) {d : ℕ} (hsq : SquareLower p d)
    (hsize : P.dim ≤ d ∨ HasKrausRepresentationAtMost D d)
    (hw : ∀ E : Channel J P, (P.dim ≤ d ∨ E.env.dim ≤ d) →
      HasWeightedWitness p P.ι P.ι E.env.ι E.env.ι) :
    minEntropy p (C.tensor D) = minEntropy p C + minEntropy p D := by
  rcases hsize with ho | ⟨E,hE,he⟩
  · exact additive_with_bounded_representation hp hp' C D hsq (Or.inl ho) (hw D (Or.inl ho))
  · rw [minEntropy_congr p (tensor_congr_right C D E he),minEntropy_congr p he]
    exact additive_with_bounded_representation hp hp' C E hsq (Or.inr hE) (hw E (Or.inr hE))

/-- Additivity through N+2 copies assuming one size-2^(N+1) compression
result and the weighted witness theorem on the tested partner shapes. -/
theorem additive_through_copies {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (C : Channel Qubit Qubit) (N : ℕ) (hsq : SquareLower p (2^(N+1)))
    (hw : ∀ (J P : Basis) (D : Channel J P), P.dim ≤ 2^(N+1) →
      HasWeightedWitness p P.ι P.ι D.env.ι D.env.ι) (j : ℕ) (hj : j ≤ N+1) :
    minEntropy p (C.copies j) = ((j+1 : ℕ) : ℝ) * minEntropy p C := by
  apply minEntropy_tensor_powers p C (by decide) N _ j hj
  intro J P D hd
  exact additive_with_bounded_representation hp hp' C D hsq (Or.inl hd) (hw J P D hd)

end Renyi.SmallPartners
