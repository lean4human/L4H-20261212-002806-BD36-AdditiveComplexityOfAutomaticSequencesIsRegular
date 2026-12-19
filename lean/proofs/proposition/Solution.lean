import Target
import Regularity
import Nonperiodic

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hf := h 2 (by decide) 1 (by decide) AdditiveCounterexample.binaryWord AdditiveCounterexample.kernel_finite
  change (Submodule.span ℤ (AdditiveCounterexample.kernel AdditiveCounterexample.complexity)).FG at hf
  obtain ⟨p,hp,N,hN⟩ := AdditiveCounterexample.gap_eventually_periodic hf
  apply AdditiveCounterexample.gap_not_periodic
  refine ⟨p,hp,N,?_⟩
  intro n hn
  exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mp (hN n hn)
