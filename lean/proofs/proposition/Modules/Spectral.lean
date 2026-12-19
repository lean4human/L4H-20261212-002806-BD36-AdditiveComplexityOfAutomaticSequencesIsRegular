import Rotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Real
namespace AdditiveCounterexample

noncomputable def θ : ℝ := arccos (5 / (2 * √7))

theorem cos_theta : cos θ = 5 / (2 * √7) := by
  have hs : (√7 : ℝ)^2 = 7 := sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < √7 := sqrt_pos.2 (by norm_num)
  have hb : (5 : ℝ) ≤ 2 * √7 := by nlinarith
  apply cos_arccos
  · have hpos : (0 : ℝ) ≤ 5 / (2 * √7) := by positivity
    linarith
  · exact (div_le_one (by positivity)).2 hb

theorem sin_theta : sin θ = √3 / (2 * √7) := by
  have hs : (√7 : ℝ)^2 = 7 := sq_sqrt (by norm_num)
  have ht : (√3 : ℝ)^2 = 3 := sq_sqrt (by norm_num)
  rw [θ, sin_arccos]
  have h : (1 - (5 / (2 * √7))^2 : ℝ) = (√3 / (2 * √7))^2 := by
    field_simp
    nlinarith
  rw [h, sqrt_sq (by positivity)]

theorem cos_double_theta : cos (2 * θ) = 11 / 14 := by
  rw [cos_two_mul, cos_theta]
  have hs : (√7 : ℝ)^2 = 7 := sq_sqrt (by norm_num)
  field_simp
  nlinarith

theorem trig_step (m : ℕ) :
    (√7 : ℝ)^(m+1) * cos ((m+1 : ℕ) * θ) =
      (5 * (√7 : ℝ)^m * cos (m * θ) - √3 * (√7 : ℝ)^m * sin (m * θ))/2 ∧
    (√7 : ℝ)^(m+1) * sin ((m+1 : ℕ) * θ) =
      (√3 * (√7 : ℝ)^m * cos (m * θ) + 5 * (√7 : ℝ)^m * sin (m * θ))/2 := by
  push_cast
  rw [add_mul, one_mul, cos_add, sin_add, cos_theta, sin_theta, pow_succ]
  constructor <;> field_simp
  ring


end AdditiveCounterexample
