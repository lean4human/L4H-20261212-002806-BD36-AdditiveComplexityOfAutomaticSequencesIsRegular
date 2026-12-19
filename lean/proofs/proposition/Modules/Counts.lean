import Spectral
import Extrema

open Real
namespace AdditiveCounterexample

def countWeight : Weight := fun a => if a = 0 then 1 else 0

def counts (m : ℕ) (a : ZMod 3) : ℤ := blockWeight countWeight m (-a)

theorem counts_rec (m : ℕ) (a : ZMod 3) : counts (m+1) a = 3*counts m a + counts m (a-1) := by
  unfold counts
  rw [block_rec,show -(a-1) = -a+1 by ring]

theorem counts_zero (a : ZMod 3) : counts 0 a = if a=0 then 1 else 0 := by
  fin_cases a <;> decide +kernel

theorem counts_formula (m : ℕ) :
    (counts m 0 : ℝ) = (4^m + 2*(√7)^m*cos (m*θ))/3 ∧
    (counts m 1 : ℝ) = (4^m - (√7)^m*cos (m*θ) + √3*(√7)^m*sin (m*θ))/3 ∧
    (counts m 2 : ℝ) = (4^m - (√7)^m*cos (m*θ) - √3*(√7)^m*sin (m*θ))/3 := by
  induction m with
  | zero => simp [counts_zero]; norm_num; decide
  | succ m ih =>
    have h01 : (0 : ZMod 3)-1 = 2 := by decide
    have h12 : (1 : ZMod 3)-1 = 0 := by decide
    have h20 : (2 : ZMod 3)-1 = 1 := by decide
    have hs : (√3 : ℝ)^2 = 3 := sq_sqrt (by norm_num)
    simp only [counts_rec,h01,h12,h20,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    rw [ih.1,ih.2.1,ih.2.2]
    obtain ⟨hc,hsn⟩ := trig_step m
    push_cast at hc hsn ⊢
    rw [pow_succ (4 : ℝ)]
    have hsine : √3 * (√7 ^ (m+1) * sin (((m:ℝ)+1)*θ)) =
        (3 * √7^m * cos (m*θ) + 5*√3*√7^m*sin (m*θ))/2 := by
      rw [hsn]
      calc
        _ = (√3^2 * √7^m * cos (m*θ) + 5*√3*√7^m*sin (m*θ))/2 := by ring
        _ = _ := by rw [hs]
    constructor
    · nlinarith [hc]
    constructor
    · nlinarith [hc,hsine]
    · nlinarith [hc,hsine]

end AdditiveCounterexample
