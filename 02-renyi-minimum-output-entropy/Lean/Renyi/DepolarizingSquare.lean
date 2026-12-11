import Renyi.DepolarizingMoment
import Renyi.DepolarizingSpin

/-! Pure-input moment of the square of the qubit depolarizing channel,
for any Kraus realization of the channel and any subunit order. -/
noncomputable section
namespace Renyi.DepolarizingSquare
open Matrix RenyiChannels Renyi.HalfOrder RenyiAntinorm
open scoped Matrix MatrixOrder ComplexOrder

theorem pure_moment {p l : ℝ} {C : Channel Qubit Qubit} (hp : 0<p) (hp' : p<1)
    (hl : -1≤l) (hl' : l≤1)
    (hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C.apply X = (l:ℂ) • X + ((((1-l)/2:ℝ):ℂ)*X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (x : Fin 2 × Fin 2 → ℂ) (hx : (vecMulVec x (star x)).trace=1) :
    (((1+l)/2)^p+((1-l)/2)^p)^2 ≤ trPower p ((C.tensor C).apply (vecMulVec x (star x))) := by
  let a := (1+l)/2
  let b := (1-l)/2
  have hla : l+b=a := by dsimp [a,b]; ring
  have pair_eq (v : Q → ℂ) : DepolarizingRankTwo.pair v v = (vecMulVec v (star v)).trace := by
    simp [DepolarizingRankTwo.pair,Matrix.trace,Matrix.diag,vecMulVec_apply,mul_comm]
  apply DepolarizingRankTwo.moment_lower (a:=a) (b:=b) (l:=l) hp hp'
    (by dsimp [a]; linarith) (by dsimp [b]; linarith) (by dsimp [a,b]; ring)
    x (flip x) (by rw [pair_eq,hx]) (by rw [pair_eq,flip_length,hx]) _
    ((C.tensor C).preserves_positive (posSemidef_vecMulVec_self_star x))
  have h := spin_output C (l:ℂ) (b:ℂ) hc x
  dsimp only at h
  rw [hx,mul_one] at h
  rw [← hla]
  push_cast
  simpa [DepolarizingRankTwo.outer,mul_comm] using h

end Renyi.DepolarizingSquare
