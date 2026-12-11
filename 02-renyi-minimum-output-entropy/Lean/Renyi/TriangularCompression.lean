import Renyi.OuterPinching
import Renyi.TriangularNormalForm
import Renyi.ScalarPerspective
import Renyi.ScalarRegularity
import Renyi.CompressionInterpolation

/-! # From outer joint convexity to triangular Schatten compression

This is the square-block step of Theorem 1.2. The scalar sum inequality follows
from the one-dimensional case of joint convexity. The dimension of the other
convexity input agrees with the size of the blocks.
-/

noncomputable section
namespace Renyi.OuterPinching
open Matrix Renyi.TriangularNormalForm
open scoped Matrix MatrixOrder ComplexOrder Norms.L2Operator

private def oneByOne (x : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  diagonal (fun _ => (x : ℂ))

private theorem one_psd {x : ℝ} (hx : 0 ≤ x) : (oneByOne x).PosSemidef :=
  Matrix.PosSemidef.diagonal (fun _ => by simpa using hx)

private theorem one_combo (a b x z : ℝ) :
    oneByOne (a * x + b * z) = a • oneByOne x + b • oneByOne z := by
  ext i j
  simp [oneByOne, Subsingleton.elim i j, Complex.real_smul]

private theorem slice (p : ℝ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    phi p (fun _ : Fin 1 => 1) (oneByOne x) (oneByOne z) = scalar p x 1 z := by
  unfold phi oneByOne
  rw [DiagonalMoments.rpow_diagonal (fun _ => x) (fun _ => hx),
    DiagonalMoments.rpow_diagonal (fun _ => z) (fun _ => hz)]
  dsimp only
  rw [DiagonalMoments.gram_triangle]
  simp [scalar]

/-- Convexity of the section at middle mass one is the scalar case. -/
theorem scalar_slice {p : ℝ} (h : JointConvexity p (fun _ : Fin 1 => 1)) :
    ConvexOn ℝ {a : ℝ × ℝ | 0 ≤ a.1 ∧ 0 ≤ a.2} (fun a => scalar p a.1 1 a.2) := by
  constructor
  · rintro ⟨x,z⟩ ⟨hx,hz⟩ ⟨u,v⟩ ⟨hu,hv⟩ a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hu),
      add_nonneg (mul_nonneg ha hz) (mul_nonneg hb hv)⟩
  rintro ⟨x,z⟩ ⟨hx,hz⟩ ⟨u,v⟩ ⟨hu,hv⟩ a b ha hb hab
  change scalar p (a*x+b*u) 1 (a*z+b*v) ≤ a * scalar p x 1 z + b * scalar p u 1 v
  rw [← slice _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hu))
    (add_nonneg (mul_nonneg ha hz) (mul_nonneg hb hv)), one_combo, one_combo,
    ← slice p hx hz, ← slice p hu hv]
  unfold JointConvexity at h
  exact h.2 (x := (oneByOne x,oneByOne z)) (y := (oneByOne u,oneByOne v))
    ⟨one_psd hx,one_psd hz⟩ ⟨one_psd hu,one_psd hv⟩ ha hb hab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem scalar_nonneg (p x y z : ℝ) : 0 ≤ scalar p x y z := by
  have h (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ ((A ^ p).trace).re := by
    have hA : (A ^ p).PosSemidef := Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
    exact (Complex.nonneg_iff.mp hA.trace_nonneg).1
  exact h _

set_option maxHeartbeats 800000 in
/-- Norm comparison for square blocks from outer convexity and the scalar sum bound. -/
theorem compression_of_sum (svd : HasSVD ι) {p : ℝ} (hp : 0 < p)
    (hc : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → JointConvexity p s) (hsum : ScalarSum p ι)
    (L M N : Matrix ι ι ℂ) :
    (scalar p (mass p L) (mass p M) (mass p N)) ^ ((2*p)⁻¹) ≤
      (mass p (fromBlocks L 0 M N)) ^ ((2*p)⁻¹) := by
  obtain ⟨X,Y,R,T,s,_,_,hr,ht,hs,hx,hy,hl,hn,_,hm,_,hfull⟩ := normal_form svd hp L M N
  have h := trace_bound hp hs (hc s hs) hsum hr ht
  have hms : (∑ i, s i ^ (2*p)) = mass p M :=
    (DiagonalMoments.gram_diagonal s hs p).symm.trans hm
  rw [hl, hn, hms] at h
  have hphi : phi p s R T = mass p (fromBlocks L 0 M N) := by
    unfold phi
    rw [hx,hy]
    exact hfull
  rw [hphi] at h
  exact Real.rpow_le_rpow (scalar_nonneg _ _ _ _) h (by positivity)

/-- The two convexity instances suffice, without a separate diagonal inequality. -/
theorem compression_of_joint (svd : HasSVD ι) {p : ℝ} (hp : 0 < p)
    (h₁ : JointConvexity p (fun _ : Fin 1 => 1))
    (hc : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → JointConvexity p s)
    (L M N : Matrix ι ι ℂ) :
    (scalar p (mass p L) (mass p M) (mass p N)) ^ ((2*p)⁻¹) ≤
      (mass p (fromBlocks L 0 M N)) ^ ((2*p)⁻¹) :=
  compression_of_sum svd hp hc
    (Renyi.ScalarPerspective.sum_bound (scalar_cont hp) (scalar_hom hp) (scalar_slice h₁)) L M N

open MeasureTheory Renyi.TwoCompressions

/-- This form records the analytic inputs still needed in the proof of joint convexity.
The same scalar integral data work in both matrix sizes. -/
theorem compression_of_inputs (svd : HasSVD ι) {p : ℝ} (hp : 0 < p)
    {μ : Measure Renyi.StieltjesKernel.HalfLine} [SFinite μ]
    (H : InterpolationInputs μ p⁻¹) (D₁ : SpectralInputs p (fun _ : Fin 1 => 1))
    (D : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → SpectralInputs p s)
    (L M N : Matrix ι ι ℂ) :
    (scalar p (mass p L) (mass p M) (mass p N)) ^ ((2*p)⁻¹) ≤
      (mass p (fromBlocks L 0 M N)) ^ ((2*p)⁻¹) :=
  compression_of_joint svd hp (jointConvexity_of_inputs hp H D₁)
    (fun s hs => jointConvexity_of_inputs hp H (D s hs)) L M N

end Renyi.OuterPinching
