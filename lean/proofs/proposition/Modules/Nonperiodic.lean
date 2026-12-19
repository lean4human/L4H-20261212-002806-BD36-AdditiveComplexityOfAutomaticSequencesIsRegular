import Parity
import Complexity

open Real
namespace AdditiveCounterexample

theorem block_neg (m : ℕ) (a : ZMod 3) : blockWeight (-indicator) m a = -blockWeight indicator m a := by
  simp [blockWeight,prefixWeight,Finset.sum_neg_distrib]

theorem gap_eq (m : ℕ) : gap m = rangeCounts m := by
  have h0 : blockWeight indicator m 0 = counts m 0 := by rfl
  have h1 : blockWeight indicator m 1 = counts m 2 := by
    unfold counts; rw [show -(2 : ZMod 3) = 1 by decide]; rfl
  have h2 : blockWeight indicator m 2 = counts m 1 := by
    unfold counts; rw [show -(1 : ZMod 3) = 2 by decide]; rfl
  have hmax : bestBlock indicator m = max (counts m 0) (max (counts m 1) (counts m 2)) := by
    unfold bestBlock
    apply le_antisymm
    · apply Finset.sup'_le
      intro a ha
      fin_cases a <;> simp_all <;> omega
    · apply max_le
      · rw [← h0]; exact Finset.le_sup' _ (Finset.mem_univ 0)
      · apply max_le
        · rw [← h2]; exact Finset.le_sup' _ (Finset.mem_univ 2)
        · rw [← h1]; exact Finset.le_sup' _ (Finset.mem_univ 1)
  have hmin : bestBlock (-indicator) m = -min (counts m 0) (min (counts m 1) (counts m 2)) := by
    unfold bestBlock
    apply le_antisymm
    · apply Finset.sup'_le
      intro a ha
      rw [block_neg]
      fin_cases a <;> simp_all <;> omega
    · have hh (a : ZMod 3) : blockWeight (-indicator) m a ≤ (Finset.univ : Finset (ZMod 3)).sup' Finset.univ_nonempty (blockWeight (-indicator) m) := Finset.le_sup' _ (Finset.mem_univ a)
      have ha := hh 0; have hb := hh 1; have hc := hh 2
      rw [block_neg,h0] at ha
      rw [block_neg,h1] at hb
      rw [block_neg,h2] at hc
      simp only [min_def]
      repeat' split <;> omega
  unfold gap rangeCounts
  rw [hmax,hmin]
  ring

theorem gap_not_periodic : ¬ ∃ p > 0, ∃ N, ∀ m ≥ N, gap (m+p)%2 = gap m%2 := by
  rintro ⟨p,hp,N,hper⟩
  have hconst (k : ℕ) : gap (N*p+k*p)%2 = gap (N*p)%2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N*p+(k+1)*p = N*p+k*p+p by ring]
      rw [hper _ (by nlinarith), ih]
  obtain ⟨⟨n,hn,hl⟩,⟨j,hj,hu⟩⟩ := cosine_both θ cos_double_theta (3*p) (by positivity) (N+1)
  have hn' : 0 < p*n := Nat.mul_pos hp (by omega)
  have hj' : 0 < p*j := Nat.mul_pos hp (by omega)
  have hn0 : gap (3*(p*n))%2 = 0 := by
    rw [gap_eq,parity_cosine _ hn']
    simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hl
  have hj0 : gap (3*(p*j))%2 ≠ 0 := by
    intro h
    rw [gap_eq,parity_cosine _ hj'] at h
    have hh : |cos ((j:ℝ)*(3*p)*θ)| < 1/2 := by simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h
    exact (not_lt_of_gt hh) (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hu)

  have hkn := hconst (3*n-N)
  have hkj := hconst (3*j-N)
  rw [show N*p+(3*n-N)*p = 3*(p*n) by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]; ring] at hkn
  rw [show N*p+(3*j-N)*p = 3*(p*j) by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]; ring] at hkj
  exact hj0 (hkj.trans (hkn.symm.trans hn0))

theorem aSeq_not_periodic : ¬ ∃ p > 0, ∃ N, ∀ m ≥ N, aSeq (m+p)%2 = aSeq m%2 := by
  rintro ⟨p,hp,N,hper⟩
  apply gap_not_periodic
  refine ⟨p,hp,N,?_⟩
  intro m hm
  have h1 := hper m hm
  have h2 := hper (m+1) (by omega)
  rw [show m+1+p = m+p+1 by omega, aSeq_rec, aSeq_rec] at h2
  omega

end AdditiveCounterexample
