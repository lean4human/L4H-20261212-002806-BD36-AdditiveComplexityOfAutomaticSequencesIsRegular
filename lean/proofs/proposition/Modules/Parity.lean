import Counts

open Real
namespace AdditiveCounterexample

def rangeCounts (m : ℕ) : ℤ := max (counts m 0) (max (counts m 1) (counts m 2)) - min (counts m 0) (min (counts m 1) (counts m 2))

theorem parity_three (m : ℕ) (hm : 0 < m) :
    counts (3*m) 0 % 2 = 0 ∧ counts (3*m) 1 % 2 = 1 ∧ counts (3*m) 2 % 2 = 1 := by
  have h01 : (0 : ZMod 3)-1 = 2 := by decide
  have h12 : (1 : ZMod 3)-1 = 0 := by decide
  have h20 : (2 : ZMod 3)-1 = 1 := by decide
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have he : 3*(k+1+1) = 3*(k+1)+1+1+1 := by omega
    rw [he]
    simp only [counts_rec,h01,h12,h20]
    rcases ih (by omega) with ⟨i0,i1,i2⟩
    change counts (3*(k+1)) 0 % 2 = 0 at i0
    change counts (3*(k+1)) 1 % 2 = 1 at i1
    change counts (3*(k+1)) 2 % 2 = 1 at i2


    omega

theorem parity_range (m : ℕ) (hm : 0 < m) :
    rangeCounts (3*m) % 2 = 0 ↔
      (counts (3*m) 1 < counts (3*m) 0 ∧ counts (3*m) 0 < counts (3*m) 2) ∨
      (counts (3*m) 2 < counts (3*m) 0 ∧ counts (3*m) 0 < counts (3*m) 1) := by
  obtain ⟨h0,h1,h2⟩ := parity_three m hm
  unfold rangeCounts
  simp only [max_def,min_def]
  repeat' split <;> omega

theorem product_formula (m : ℕ) :
    ((counts m 0 : ℝ)-counts m 1)*((counts m 0 : ℝ)-counts m 2) =
      (7:ℝ)^m/3 * (4*cos (m*θ)^2-1) := by
  obtain ⟨h0,h1,h2⟩ := counts_formula m
  rw [h0,h1,h2]
  have hs : (√3 : ℝ)^2 = 3 := sq_sqrt (by norm_num)
  have ht : (√7 : ℝ)^2 = 7 := sq_sqrt (by norm_num)
  have he : ((√7 : ℝ)^m)^2 = 7^m := by rw [← pow_mul, mul_comm, pow_mul, ht]
  have htrig := sin_sq_add_cos_sq (m*θ)
  calc
    _ = ((√7 : ℝ)^m)^2/3 * (3*cos (m*θ)^2-sin (m*θ)^2) := by
      ring_nf
      nlinarith [congrArg (fun x : ℝ => x * (√7:ℝ)^(m*2) * sin (m*θ)^2) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
    _ = _ := by rw [he]; congr 1; linarith

theorem parity_cosine (m : ℕ) (hm : 0 < m) :
    rangeCounts (3*m) % 2 = 0 ↔ |cos ((3*m : ℕ)*θ)| < 1/2 := by
  rw [parity_range m hm]
  have hprod := product_formula (3*m)
  have hp : (0:ℝ) < (7:ℝ)^(3*m)/3 := by positivity
  have hneg : (((counts (3*m) 0 : ℝ)-counts (3*m) 1)*
      ((counts (3*m) 0 : ℝ)-counts (3*m) 2) < 0) ↔
      |cos ((3*m : ℕ)*θ)| < 1/2 := by
    rw [hprod, mul_neg_iff]
    simp [hp, not_lt.mpr hp.le]
    rw [← sq_abs (cos (3 * (m:ℝ) * θ))]
    constructor <;> intro h <;> nlinarith [abs_nonneg (cos (3 * (m:ℝ) * θ))]
  rw [← hneg, mul_neg_iff]
  simp only [sub_pos, sub_neg, Int.cast_lt]
  tauto


end AdditiveCounterexample
