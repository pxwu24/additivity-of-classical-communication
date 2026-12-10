import Renyi.GeneralCompression
import QuantumInfo.ForMathlib.HermitianMat.Schatten

/-! # Integer-order block compression by the Schatten–Hölder inequality

Block multiplication expands into finite sums of ordered products. For a word
of length N, Hölder bounds each product of m factors in Schatten order N/m.
At m=N its trace is bounded by its trace norm. Applying this successively to
the word (A A*) repeated k times gives compression at integer order k.
-/

noncomputable section
namespace Renyi.IntegerCompression

open Matrix RenyiAntinorm Renyi.GeneralCompression Renyi.PureOutput
open scoped Matrix ComplexOrder MatrixOrder

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

/-- The scalar matrix whose entries are Schatten norms of the square blocks. -/
def entrySchatten (q : ℝ) (A : Matrix n n (Matrix d d ℂ)) : Matrix n n ℝ :=
  fun i j => schattenNorm (A i j) q

private theorem right_left_moment (X : Matrix d d ℂ) {p : ℝ} (hp : p ≠ 0) :
    (∑ i, ((isHermitian_mul_conjTranspose_self Xᴴ).eigenvalues i)^p) =
      trPower p (X*Xᴴ) := by
  calc
    _ = trPower p (Xᴴ*(Xᴴ)ᴴ) := (trPower_eq_sum_eigenvalues p (posSemidef_self_mul_conjTranspose Xᴴ)).symm
    _ = trPower p (Xᴴ*X) := by rw [conjTranspose_conjTranspose]
    _ = _ := by
      rw [trPower_eq_sum_eigenvalues p (posSemidef_conjTranspose_mul_self _),
        trPower_eq_sum_eigenvalues p (posSemidef_self_mul_conjTranspose _)]
      exact (complementary_moment X hp).symm

theorem schattenNorm_eq_gramNorm {p : ℝ} (hp : 0 < p) (X : Matrix d d ℂ) :
    schattenNorm X (2*p) = gramNorm p X := by
  unfold schattenNorm gramNorm gramMass
  rw [schattenNorm_trace_as_eigenvalue_sum, show 2*p/2 = p by ring,
    right_left_moment _ hp.ne', one_div]

private theorem adjoint_norm (X : Matrix d d ℂ) {q : ℝ} (hq : 0 < q) :
    schattenNorm Xᴴ q = schattenNorm X q := by
  let p := q/2
  have hp : 0 < p := half_pos hq
  rw [show q = 2*p by dsimp [p]; ring, schattenNorm_eq_gramNorm hp, schattenNorm_eq_gramNorm hp]
  unfold gramNorm gramMass
  rw [conjTranspose_conjTranspose,
    trPower_eq_sum_eigenvalues _ (posSemidef_conjTranspose_mul_self _),
    trPower_eq_sum_eigenvalues _ (posSemidef_self_mul_conjTranspose _), complementary_moment X hp.ne']

private theorem trace_re_le_one (W : Matrix d d ℂ) : W.trace.re ≤ schattenNorm W 1 := by
  have h := (Complex.re_le_norm _).trans (Matrix.abs_trace_le_traceNorm W)
  simpa only [Matrix.traceNorm_eq_sum_singularValues, schattenNorm_eq_sum_singularValues_rpow W
    (by norm_num : 0 < (1:ℝ)), Real.rpow_one, div_one] using h

private theorem scalar_prod_nonneg (q : ℝ) (X : List (Matrix n n (Matrix d d ℂ))) :
    ∀ i j, 0 ≤ (X.map (entrySchatten q)).prod i j := by
  induction X with
  | nil => intro i j; simp only [List.map_nil, List.prod_nil, Matrix.one_apply]; split <;> norm_num
  | cons A T ih =>
    intro i j
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (schattenNorm_nonneg _ _) (ih _ _)

/-- A partial word W of length m may be followed by any path through the
remaining factors. This estimate keeps the order of the noncommuting blocks. -/
private theorem walk_bound (q : ℝ) (hq : 0 < q) (X : List (Matrix n n (Matrix d d ℂ))) :
    ∀ (m : ℕ) (_ : 0 < m) (_ : q = m + (X.length : ℝ)) (W : Matrix d d ℂ) (i j : n),
      (W * X.prod i j).trace.re ≤
        schattenNorm W (q/m) * (X.map (entrySchatten q)).prod i j := by
  induction X with
  | nil =>
    intro m hm he W i j
    have hqm : q = m := by simpa using he
    have heq : q / (m:ℝ) = 1 := by rw [← hqm, div_self hq.ne']
    by_cases hij : i = j
    · simpa [List.prod_nil, Matrix.one_apply, hij, heq] using trace_re_le_one W
    · simp [List.prod_nil, hij]
  | cons A T ih =>
    intro m hm he W i j
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hmn : (0:ℝ) < m+1 := by positivity
    have he' : q = (m+1:ℕ) + (T.length : ℝ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at he ⊢
      linarith
    have holder (l : n) : schattenNorm (W * A i l) (q/(m+1:ℕ)) ≤
        schattenNorm W (q/m) * entrySchatten q A i l := by
      apply schattenNorm_mul_le _ _ (by positivity) (by positivity) hq
      push_cast
      field_simp
    simp only [List.prod_cons, List.map_cons]
    change (W * (∑ l, A i l * T.prod l j)).trace.re ≤
      schattenNorm W (q/m) * (∑ l, entrySchatten q A i l * (T.map (entrySchatten q)).prod l j)
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [← Matrix.mul_assoc]
    exact (ih (m+1) (by omega) he' (W * A i l) l j).trans
      ((mul_le_mul_of_nonneg_right (holder l) (scalar_prod_nonneg q T l j)).trans_eq (mul_assoc _ _ _))

/-- The trace of an arbitrary nonempty product of equally partitioned block
matrices is bounded by the scalar trace of the product of the entrywise
Schatten-N matrices, where N is the number of factors. -/
theorem trace_list_prod_le (X : List (Matrix n n (Matrix d d ℂ))) (hne : X ≠ []) :
    X.prod.trace.trace.re ≤ (X.map (entrySchatten (X.length : ℝ))).prod.trace := by
  cases X with
  | nil => contradiction
  | cons A T =>
    let q : ℝ := (A :: T).length
    have hq : q = 1 + (T.length : ℝ) := by simp [q, add_comm]
    have hqpos : 0 < q := hq ▸ by positivity
    change ((A * T.prod).trace).trace.re ≤ (entrySchatten q A * (T.map (entrySchatten q)).prod).trace
    calc
      _ = ∑ i, ∑ l, (A i l * T.prod l i).trace.re := by
        change (∑ i, (A * T.prod) i i).trace.re = _
        simp only [Matrix.mul_apply (M := A), Matrix.trace_sum, Complex.re_sum]
      _ ≤ _ := by
        change (∑ i, ∑ l, (A i l * T.prod l i).trace.re) ≤
          ∑ i, ∑ l, entrySchatten q A i l * (T.map (entrySchatten q)).prod l i
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro l _
        simpa only [entrySchatten, Nat.cast_one, div_one] using
          walk_bound q hqpos T 1 (by decide) (by simpa using hq) (A i l) l i

private def gramWord (A : Matrix n n (Matrix d d ℂ)) : ℕ → List (Matrix n n (Matrix d d ℂ))
  | 0 => []
  | k+1 => A :: Aᴴ :: gramWord A k

omit [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] in
private theorem gramWord_length (A : Matrix n n (Matrix d d ℂ)) (k : ℕ) :
    (gramWord A k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gramWord, List.length_cons, ih]; omega

private theorem gramWord_prod (A : Matrix n n (Matrix d d ℂ)) (k : ℕ) :
    (gramWord A k).prod = (A*Aᴴ)^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gramWord, List.prod_cons, ih, pow_succ', mul_assoc]

private theorem gramWord_scalar_prod (A : Matrix n n (Matrix d d ℂ)) (k : ℕ) {q : ℝ} (hq : 0 < q) :
    ((gramWord A k).map (entrySchatten q)).prod = (entrySchatten q A * (entrySchatten q A)ᵀ)^k := by
  have hstar : entrySchatten q Aᴴ = (entrySchatten q A)ᵀ := by
    ext i j
    exact adjoint_norm _ hq
  induction k with
  | zero => rfl
  | succ k ih => simp only [gramWord, List.map_cons, List.prod_cons, ih, hstar, pow_succ', mul_assoc]

/-- Integer-order compression of block matrices over an arbitrary finite
square inner space. The outer index set may also be any finite type. -/
theorem integer_block_trace_le (A : Matrix n n (Matrix d d ℂ)) (k : ℕ) (hk : 0 < k) :
    (((A*Aᴴ)^k).trace).trace.re ≤
      ((entrySchatten (2*(k:ℝ)) A * (entrySchatten (2*(k:ℝ)) A)ᵀ)^k).trace := by
  have hne : gramWord A k ≠ [] := by cases k with | zero => omega | succ k => simp [gramWord]
  have h := trace_list_prod_le (gramWord A k) hne
  simpa only [gramWord_prod, gramWord_length, Nat.cast_mul, Nat.cast_ofNat,
    gramWord_scalar_prod A k (by positivity : 0 < 2*(k:ℝ))] using h

end Renyi.IntegerCompression
