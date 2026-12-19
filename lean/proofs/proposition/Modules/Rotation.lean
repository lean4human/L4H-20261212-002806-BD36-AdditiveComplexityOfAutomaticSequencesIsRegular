import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

open Real Filter Set Topology

namespace AdditiveCounterexample
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
local instance : CompactSpace Angle := by exact AddCircle.compactSpace (2 * π)


theorem irrational_angle (θ : ℝ) (h : cos (2 * θ) = 11 / 14) :
    Irrational (θ / (2 * π)) := by
  intro hr
  obtain ⟨q, hq⟩ := hr
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have he : 2 * θ = ((4 * q : ℚ) : ℝ) * π := by
    push_cast
    have hh := (eq_div_iff hp).mp hq
    nlinarith
  have hn := niven ⟨4 * q, he⟩ (by exact ⟨11 / 14, by norm_num [h]⟩)
  rw [h] at hn
  norm_num at hn

theorem cluster (θ : ℝ) (h : Irrational (θ / (2 * π))) (x : Angle) :
    MapClusterPt x atTop (fun n : ℕ => n • (θ : Angle)) := by
  apply (mapClusterPt_atTop_nsmul_tfae x (θ : Angle)).out 4 1 |>.mp
  have hd : DenseRange (fun n : ℤ => n • (θ : Angle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr h
  exact hd x

theorem cosine_both (θ : ℝ) (h : cos (2 * θ) = 11 / 14) (p : ℕ) (hp : 0 < p) (N : ℕ) :
    (∃ n ≥ N, |cos ((n : ℝ) * p * θ)| < 1 / 2) ∧
    (∃ n ≥ N, 1 / 2 < |cos ((n : ℝ) * p * θ)|) := by
  have hi := irrational_angle θ h
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hm : Irrational (((p : ℝ) * θ) / (2 * π)) := by
    simpa only [mul_div_assoc, Rat.cast_natCast] using hi.ratCast_mul hp'
  let φ : ℝ := p * θ
  have hc : Continuous (fun x : Angle => |x.cos|) := Angle.continuous_cos.abs
  have hl : ∀ᶠ x : Angle in 𝓝 ((π / 2 : ℝ) : Angle), |x.cos| < 1 / 2 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp [Angle.cos_coe, Real.cos_pi_div_two])
  have hu : ∀ᶠ x : Angle in 𝓝 (0 : Angle), 1 / 2 < |x.cos| :=
    continuousAt_const.eventually_lt hc.continuousAt (by simp; norm_num)
  have h1 := frequently_atTop.mp ((cluster φ hm _).frequently hl) N
  have h2 := frequently_atTop.mp ((cluster φ hm _).frequently hu) N
  constructor
  · obtain ⟨n, hn, hn'⟩ := h1
    refine ⟨n, hn, ?_⟩
    rw [← Angle.coe_nsmul, Angle.cos_coe, nsmul_eq_mul] at hn'
    simpa [φ, mul_assoc] using hn'
  · obtain ⟨n, hn, hn'⟩ := h2
    refine ⟨n, hn, ?_⟩
    rw [← Angle.coe_nsmul, Angle.cos_coe, nsmul_eq_mul] at hn'
    simpa [φ, mul_assoc] using hn'

end AdditiveCounterexample
