import Renyi.SchurMoment
import Renyi.KingRoots
import Renyi.CoefficientMoments
import Renyi.DepolarizingChannel

noncomputable section
set_option maxHeartbeats 1500000
namespace Renyi.UnitalBranch
open Matrix RenyiAntinorm Renyi.EntanglementBreaking RenyiChannels Renyi.HalfOrder Renyi.PureOutput
open scoped Matrix MatrixOrder ComplexOrder Kronecker

def H (l : ℝ) := AudenaertScalar.symm 1 l 1

theorem H_pos {l : ℝ} (hl : 0≤l) (hl' : l≤1) : (H l).PosSemidef :=
  KingGain.symm_psd zero_le_one zero_le_one (by nlinarith [mul_nonneg hl (sub_nonneg.mpr hl')])

theorem H_power (p : ℝ) {l : ℝ} (hl : 0≤l) (hl' : l≤1) :
    trPower p (H l) = (1+l)^p + (1-l)^p := by
  have hh := KingGain.gain_eq_trace (p:=p) (m:=l) zero_le_one zero_le_one
    (by nlinarith [mul_nonneg hl (sub_nonneg.mpr hl')])
  have sq : Real.sqrt (((1:ℝ)+1)^2-4*(1*1-l^2)) = 2*l := by
    rw [show ((1:ℝ)+1)^2-4*(1*1-l^2)=(2*l)^2 by ring,Real.sqrt_sq (by positivity)]
  simp only [KingGain.gain,KingGain.upper,KingGain.lower,ScalarWeights.high,ScalarWeights.low,sq] at hh
  rw [show (1+1+2*l)/2=1+l by ring,show (1+1-2*l)/2=1-l by ring] at hh
  change trPower p (AudenaertScalar.symm 1 l 1) = _
  linarith only [hh]

theorem isometry_moment {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    {p : ℝ} (hp : 0<p) {W : Matrix d e ℂ} (hW : Wᴴ*W=1) {X : Matrix e e ℂ} (hX : X.PosSemidef) :
    trPower p (W*X*Wᴴ)=trPower p X := by
  let B : HermitianMat e ℂ := ⟨X,hX.isHermitian⟩
  let T := B.sqrt.mat
  have hs : T*T=X := HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr hX)
  have ht : Tᴴ=T := B.sqrt.H
  have a : (W*T)*(W*T)ᴴ=W*X*Wᴴ := by rw [conjTranspose_mul,ht,← Matrix.mul_assoc _ _ Wᴴ,Matrix.mul_assoc W T T,hs]
  have b : (W*T)ᴴ*(W*T)=X := by rw [conjTranspose_mul,ht,← Matrix.mul_assoc _ W T,Matrix.mul_assoc T Wᴴ W,hW,Matrix.mul_one,hs]
  simpa only [a,b] using (gram_trace_switch hp.ne' (W*T))

def branch {o b e : Type*} [Fintype o] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (l : ℝ) (V : Matrix o (Fin 2) ℂ) (F : Fin 2 → Matrix b e ℂ) :=
  let M := blockDiagonal F * ((1 : Matrix e e ℂ) ⊗ₖ H l) * (blockDiagonal F)ᴴ
  liftedFrame (b:=b) V * M * (liftedFrame (b:=b) V)ᴴ

theorem branch_lower {J P : Basis} {p l : ℝ} (hp : 0<p) (hp' : p<1) (hl : 0≤l) (hl' : l≤1)
    (D : Channel J P) (V : Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin 2 → J.ι → ℂ)
    (hv : ∀ i, ∑ j, v i j * star (v i j) = (1/2 : ℂ)) :
    DepolarizingChannel.value l p * minMoment p D ≤ trPower p (branch l V.val (fun i => coefficient D (v i))) := by
  let F i := coefficient D (v i)
  let S : HermitianMat (Fin 2) ℂ := ⟨H l,(H_pos hl hl').isHermitian⟩
  have hS : 0≤S := HermitianMat.zero_le_iff.mpr (H_pos hl hl')
  have hlow := SchurMoment.schur_lower hp hp'.le S hS F
  have hF (i : Fin 2) : minMoment p D * (1/2:ℝ)^p ≤ trPower p (F i*(F i)ᴴ) := by
    have h := CoefficientMoments.coefficient_moment_lower D hp hp' (v i)
    have tr := SchmidtInputs.coefficient_cross_trace D (v i) (v i)
    rw [hv i] at tr
    have ev : coefficientSize (F i) ^ (2*p)=(1/2:ℝ)^p := by
      unfold coefficientSize
      change (Real.sqrt ((coefficient D (v i)*(coefficient D (v i))ᴴ).trace.re))^(2*p) = _
      rw [tr,show ((1/2:ℂ)).re = 1/2 by norm_num,Real.sqrt_eq_rpow,←Real.rpow_mul (by norm_num)]
      congr 1
      ring
    change minMoment p D * coefficientSize (F i)^(2*p) ≤ _ at h
    rwa [ev] at h
  have hd (i : Fin 2) : 0≤((S^p).mat i i).re :=
    (Complex.nonneg_iff.mp ((HermitianMat.zero_le_iff.mp (HermitianMat.rpow_nonneg hS)).diag_nonneg (i:=i))).1
  let T := ((1 : Matrix D.env.ι D.env.ι ℂ) ⊗ₖ H l)
  have hT : T.PosSemidef := Matrix.PosSemidef.one.kronecker (H_pos hl hl')
  have hv' : (liftedFrame (b:=P.ι) V.val)ᴴ * liftedFrame (b:=P.ι) V.val = 1 := by
    have vunit : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.prop
    rw [lifted_gram,vunit,one_kronecker_one]
  unfold branch
  rw [isometry_moment hp hv' (hT.mul_mul_conjTranspose_same (blockDiagonal F))]
  apply le_trans _ hlow
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hF i) (hd i))
  rw [← Finset.sum_mul] at hh
  apply le_trans _ hh
  have hs : ∑ i, ((S^p).mat i i).re = (1+l)^p + (1-l)^p := by
    rw [← H_power p hl hl']
    rw [mat_power p hS]
    simp only [trPower,Matrix.trace,Matrix.diag,Complex.re_sum]; rfl
  rw [hs]
  have hplus : (1+l)/2 = (1+l)*(1/2) := by ring
  have hminus : (1-l)/2 = (1-l)*(1/2) := by ring
  rw [DepolarizingChannel.value,hplus,hminus,Real.mul_rpow (by linarith : 0≤1+l) (by norm_num),
    Real.mul_rpow (by linarith : 0≤1-l) (by norm_num)]
  exact le_of_eq (by ring)

end Renyi.UnitalBranch
