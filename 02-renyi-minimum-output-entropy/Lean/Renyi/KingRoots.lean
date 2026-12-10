import Renyi.AudenaertScalar
import Renyi.FangIntegral
import QubitAdditivity.TwoExpectation

/-! The two eigenvalues, trace moments and log-determinant of a real
symmetric positive semidefinite matrix of size two. The middle parameter is
written first to agree with the scalar perspective used in King's bound. -/
noncomputable section
namespace Renyi.KingGain
open Matrix Renyi.AudenaertScalar Renyi.ScalarWeights RenyiAntinorm
open scoped Matrix ComplexOrder

def upper (m y z : ℝ) := high (y+z) (y*z-m^2)
def lower (m y z : ℝ) := low (y+z) (y*z-m^2)
def gain (p m y z : ℝ) := (upper m y z)^p + (lower m y z)^p - y^p - z^p

theorem root_info {m y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hps : m^2 ≤ y*z) :
    0 ≤ upper m y z ∧ 0 ≤ lower m y z ∧
    upper m y z+lower m y z = y+z ∧ upper m y z*lower m y z = y*z-m^2 := by
  have e : (y+z)^2-4*(y*z-m^2)=(y-z)^2+4*m^2 := by ring
  have sq := Real.sq_sqrt (show 0 ≤ (y+z)^2-4*(y*z-m^2) by rw [e]; positivity)
  have nn := Real.sqrt_nonneg ((y+z)^2-4*(y*z-m^2))
  have le := (Real.sqrt_le_iff).mpr ⟨add_nonneg hy hz, (show (y+z)^2-4*(y*z-m^2) ≤ (y+z)^2 by linarith)⟩
  unfold upper lower high low
  exact ⟨by linarith,by linarith,by ring,by nlinarith only [sq]⟩

theorem symm_psd {m y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hps : m^2 ≤ y*z) :
    (AudenaertScalar.symm y m z).PosSemidef := by
  apply QubitAdditivity.posSemidef_of_fin_two
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [AudenaertScalar.symm, Matrix.conjTranspose_apply]
  · simpa [AudenaertScalar.symm,Matrix.trace_fin_two] using add_nonneg hy hz
  · simpa [AudenaertScalar.symm,Matrix.det_fin_two_of,Complex.mul_re,pow_two] using sub_nonneg.mpr hps

theorem gain_eq_trace {p m y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hps : m^2 ≤ y*z) :
    gain p m y z = trPower p (AudenaertScalar.symm y m z) - y^p - z^p := by
  rw [← gramPower_eq_trPower p _ (symm_psd hy hz hps)]
  simp [gain,gramPower,upper,lower,AudenaertScalar.symm,Matrix.trace_fin_two,Matrix.det_fin_two_of,Complex.mul_re,pow_two]

theorem gain_homogeneous {p a m y z : ℝ} (ha : 0 ≤ a)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hps : m^2 ≤ y*z) :
    gain p (a*m) (a*y) (a*z) = a^p * gain p m y z := by
  have hs : Real.sqrt ((a*y+a*z)^2-4*(a*y*(a*z)-(a*m)^2)) =
      a * Real.sqrt ((y+z)^2-4*(y*z-m^2)) := by
    rw [show (a*y+a*z)^2-4*(a*y*(a*z)-(a*m)^2) = a^2*((y+z)^2-4*(y*z-m^2)) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have hu : upper (a*m) (a*y) (a*z) = a * upper m y z := by
    dsimp [upper,high]; rw [hs]; ring
  have hl : lower (a*m) (a*y) (a*z) = a * lower m y z := by
    dsimp [lower,low]; rw [hs]; ring
  simp only [gain,hu,hl,Real.mul_rpow ha hy,Real.mul_rpow ha hz,
    Real.mul_rpow ha (root_info hy hz hps).1,Real.mul_rpow ha (root_info hy hz hps).2.1]
  ring

theorem gain_zero (p y z : ℝ) (_hy : 0 ≤ y) (_hz : 0 ≤ z) :
    gain p 0 y z = 0 := by
  have e : (y+z)^2-4*(y*z-0^2)=(y-z)^2 := by ring
  unfold gain upper lower high low
  rw [e, Real.sqrt_sq_eq_abs]
  rcases le_total y z with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),show (y+z+ -(y-z))/2=z by ring,
      show (y+z- -(y-z))/2=y by ring];ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),show (y+z+(y-z))/2=y by ring,
      show (y+z-(y-z))/2=z by ring];ring

def values (m y z : ℝ) : Fin 4 → ℝ := ![upper m y z, lower m y z, y,z]
def signs : Fin 4 → ℝ := ![1,1,-1,-1]

theorem values_nonneg {m y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hps : m^2 ≤ y*z) (i : Fin 4) :
    0 ≤ values m y z i := by
  obtain ⟨hu,hl,_,_⟩ := root_info hy hz hps
  fin_cases i <;> simpa [values]

theorem values_trace {m y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hps : m^2 ≤ y*z) :
    ∑ i, signs i * values m y z i = 0 := by
  have h := (root_info hy hz hps).2.2.1
  simp [values,signs,Fin.sum_univ_succ]
  linarith

theorem values_power (p m y z : ℝ) :
    ∑ i, signs i * (values m y z i)^p = gain p m y z := by
  simp [values,signs,Fin.sum_univ_succ,gain]
  ring

theorem values_log {m y z t : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hps : m^2 ≤ y*z) (ht : 0 < t) :
    ∑ i, signs i * Real.log (1+values m y z i / t) =
        Real.log (1 - m^2/((t+y)*(t+z))) := by
  obtain ⟨hu,hl,hs,hprod⟩ := root_info hy hz hps
  have hy' : 0 < t+y := by positivity
  have hz' : 0 < t+z := by positivity
  have hn (a : ℝ) (ha : 0 ≤ a) : 0 < 1+a/t := by positivity
  have den : 0 < (t+y)*(t+z) := mul_pos hy' hz'
  have arg : 0 < 1-m^2/((t+y)*(t+z)) := by
    have h' : m^2/((t+y)*(t+z)) < 1 := (div_lt_one den).2 (by
      nlinarith [mul_nonneg ht.le hy, mul_nonneg ht.le hz, mul_pos ht ht])
    linarith
  have eq : (1+upper m y z/t)*(1+lower m y z/t) =
      (1+y/t)*(1+z/t)*(1-m^2/((t+y)*(t+z))) := by
    have e1 : (1+upper m y z/t)*(1+lower m y z/t) = ((t+y)*(t+z)-m^2)/t^2 := by
      field_simp
      nlinarith only [congrArg (fun v : ℝ => v*t) hs,hprod]
    rw [e1]
    field_simp
  have he := congrArg Real.log eq
  rw [Real.log_mul (hn _ hu).ne' (hn _ hl).ne',
    Real.log_mul (mul_pos (hn _ hy) (hn _ hz)).ne' arg.ne',
    Real.log_mul (hn _ hy).ne' (hn _ hz).ne'] at he
  simp [values,signs,Fin.sum_univ_succ]
  linarith

end Renyi.KingGain
