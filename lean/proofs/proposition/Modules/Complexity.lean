import Extrema
import Mathlib.Order.Interval.Set.Nat
import Mathlib.RingTheory.Finiteness.Basic

open Finset Set

namespace AdditiveCounterexample

def indicator : Weight := fun a => if a=0 then 1 else 0

def count (s n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (binaryWord (s+i)).val

noncomputable def complexity (n : ℕ) : ℤ := (Set.range (fun s => count s n)).ncard

noncomputable def aSeq (m : ℕ) : ℤ := complexity (4^m)

noncomputable def gap (m : ℕ) : ℤ := bestBlock indicator m + bestBlock (-indicator) m

theorem count_eq_segment (s n : ℕ) : (count s n : ℤ) = segment indicator s n := by
  unfold count segment
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  unfold binaryWord indicator
  split <;> simp_all

theorem neg_segment (s n : ℕ) : segment (-indicator) s n = -(count s n : ℤ) := by
  rw [count_eq_segment]
  simp [segment,Finset.sum_neg_distrib]

theorem count_step (s n : ℕ) : (count (s+1) n : ℤ) ≤ count s n + 1 ∧
    (count s n : ℤ) ≤ count (s+1) n + 1 := by
  have h₁ := segment_append indicator s 1 n
  have h₂ := segment_append indicator s n 1
  rw [Nat.add_comm 1 n] at h₁
  rw [h₂] at h₁
  simp only [segment,Finset.range_one,Finset.sum_singleton,Nat.add_zero] at h₁
  have h0 (q : ℕ) : 0 ≤ indicator (letter q) ∧ indicator (letter q) ≤ 1 := by unfold indicator; split <;> omega
  rw [count_eq_segment,count_eq_segment]
  unfold segment
  constructor <;> linarith [ (h0 s).1, (h0 s).2, (h0 (s+n)).1,(h0 (s+n)).2 ]

theorem hits_between (f : ℕ → ℕ) (hstep : ∀ s, f (s+1) ≤ f s+1 ∧ f s ≤ f (s+1)+1)
    (s t x : ℕ) (hs : f s ≤ x) (ht : x ≤ f t) : ∃ u, f u = x := by
  by_contra! h
  have hside : ∀ n, (f n < x ↔ f (n+1) < x) := by
    intro n
    obtain ⟨h₁,h₂⟩ := hstep n
    have hn := h (n+1)
    have hn' := h n
    omega
  have same (n : ℕ) : f n < x ↔ f 0 < x := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hside n).symm.trans ih
  have hs' : f s < x := by have hs'' := h s; omega
  have ht' : f t < x := (same t).2 ((same s).1 hs')
  omega

theorem complexity_extrema (m : ℕ) :
    aSeq m = maximum indicator m + maximum (-indicator) m + 1 := by
  obtain ⟨s,hs,hmax⟩ := max_attained indicator m
  obtain ⟨t,ht,hmin⟩ := max_attained (-indicator) m
  have hs' : (count s (4^m) : ℤ) = maximum indicator m := (count_eq_segment _ _).trans hs
  have ht' : -(count t (4^m) : ℤ) = maximum (-indicator) m := (neg_segment _ _).symm.trans ht
  have hbounds (u : ℕ) : count t (4^m) ≤ count u (4^m) ∧ count u (4^m) ≤ count s (4^m) := by
    have h₁ := hmax u
    have h₂ := hmin u
    rw [← count_eq_segment,← hs'] at h₁
    rw [neg_segment,← ht'] at h₂
    omega
  have hr : Set.range (fun u => count u (4^m)) =
      Set.Icc (count t (4^m)) (count s (4^m)) := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact hbounds u
    · intro hx
      obtain ⟨u,hu⟩ := hits_between (fun u => count u (4^m)) (fun u => by
        have he := count_step u (4^m)
        omega) t s x hx.1 hx.2
      exact ⟨u,hu⟩
  unfold aSeq complexity
  rw [hr,Set.ncard_Icc_nat]
  have h := (hbounds s).1
  omega

theorem aSeq_rec (m : ℕ) : aSeq (m+1) = aSeq m + 3*gap m := by
  rw [complexity_extrema,complexity_extrema,max_rec,max_rec,gap]
  ring

end AdditiveCounterexample
