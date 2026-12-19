import BinaryWord
import Mathlib.Data.Finset.Max

open scoped BigOperators
open Finset

namespace AdditiveCounterexample

abbrev Weight := ZMod 3 → ℤ

def segment (w : Weight) (start len : ℕ) : ℤ :=
  ∑ i ∈ range len, w (letter (start+i))

def prefixWeight (w : Weight) (a : ZMod 3) (len : ℕ) : ℤ :=
  ∑ i ∈ range len, w (a+letter i)

def blockWeight (w : Weight) (m : ℕ) (a : ZMod 3) : ℤ := prefixWeight w a (4^m)

def bridge (w : Weight) (m : ℕ) (a b : ZMod 3) (t : ℕ) : ℤ :=
  blockWeight w m a - prefixWeight w a t + prefixWeight w b t

theorem segment_append (w : Weight) (s l t : ℕ) :
    segment w s (l+t) = segment w s l + segment w (s+l) t := by
  unfold segment
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  omega

theorem aligned_prefix (w : Weight) (m n t : ℕ) (ht : t ≤ 4^m) :
    segment w (4^m*n) t = prefixWeight w (letter n) t := by
  unfold segment prefixWeight
  apply Finset.sum_congr rfl
  intro i hi
  rw [letter_block m n i (lt_of_lt_of_le (mem_range.mp hi) ht)]

theorem window_bridge (w : Weight) (m n t : ℕ) (ht : t ≤ 4^m) :
    segment w (4^m*n+t) (4^m) = bridge w m (letter n) (letter (n+1)) t := by
  have he : 4^m*n+4^m = 4^m*(n+1) := by ring
  have h₁ := segment_append w (4^m*n) t (4^m-t)
  have h₂ := segment_append w (4^m*n+t) (4^m-t) t
  rw [Nat.add_sub_of_le ht] at h₁
  rw [Nat.sub_add_cancel ht,show 4^m*n+t+(4^m-t)=4^m*n+4^m by omega,he] at h₂
  rw [aligned_prefix w m n _ le_rfl, aligned_prefix w m n _ ht] at h₁
  rw [aligned_prefix w m (n+1) _ ht] at h₂
  unfold bridge blockWeight
  linarith

theorem period_block_rec (w : Weight) (m n : ℕ) :
    blockWeight w (m+1) (letter n) = 3*blockWeight w m (letter n) + blockWeight w m (letter n + 1) := by
  have he : 4^(m+1)*n = 4^m*(4*n) := by rw [pow_succ]; ring
  have hlen : 4^(m+1) = ((4^m+4^m)+4^m)+4^m := by rw [pow_succ]; ring
  rw [blockWeight,← aligned_prefix w (m+1) n _ le_rfl,he,hlen]
  rw [segment_append,segment_append,segment_append]
  rw [← show 4^m*(4*n+1)=4^m*(4*n)+4^m by ring,
      ← show 4^m*(4*n+2)=4^m*(4*n)+(4^m+4^m) by ring,
      ← show 4^m*(4*n+3)=4^m*(4*n)+((4^m+4^m)+4^m) by ring]
  rw [aligned_prefix w m _ _ le_rfl,aligned_prefix w m _ _ le_rfl,
      aligned_prefix w m _ _ le_rfl,aligned_prefix w m _ _ le_rfl]
  rw [show letter (4*n)=letter n by simpa using letter_step n 0 (by decide),letter_step n 1 (by decide),letter_step n 2 (by decide),
    letter_step n 3 (by decide)]
  simp only [show (1:ℕ)≠3 by decide,show (2:ℕ)≠3 by decide,
    ite_false,ite_true,add_zero]
  unfold blockWeight
  ring

theorem letter_pair (a b : ZMod 3) : ∃ n, letter n = a ∧ letter (n+1)=b := by
  have h : ∀ a b : ZMod 3, ∃ n : Fin 256, letter n.val = a ∧ letter (n.val+1)=b := by
    decide +kernel
  obtain ⟨n,hn⟩ := h a b
  exact ⟨n.val,hn⟩

theorem block_rec (w : Weight) (m : ℕ) (a : ZMod 3) :
    blockWeight w (m+1) a = 3*blockWeight w m a + blockWeight w m (a+1) := by
  obtain ⟨n, hn, _⟩ := letter_pair a a
  simpa [hn] using period_block_rec w m n

theorem bridge_occurs (w : Weight) (m : ℕ) (a b : ZMod 3) (t : ℕ) (ht : t ≤ 4^m) :
    ∃ s, segment w s (4^m) = bridge w m a b t := by
  obtain ⟨n,ha,hb⟩ := letter_pair a b
  exact ⟨4^m*n+t, by rw [window_bridge _ _ _ _ ht, ha,hb]⟩

theorem window_four (w : Weight) (m n t : ℕ) (ht : t ≤ 4^m) :
    segment w (4^m*n+t) (4^(m+1)) =
      bridge w m (letter n) (letter (n+4)) t +
      blockWeight w m (letter (n+1)) +
      blockWeight w m (letter (n+2)) +
      blockWeight w m (letter (n+3)) := by
  let L := 4^m
  have hlen : 4^(m+1) = (((L-t+L)+L)+L)+t := by
    rw [pow_succ]; dsimp [L] at *; omega
  have htail := segment_append w (L*n) t (L-t)
  rw [Nat.add_sub_of_le ht,aligned_prefix w m n _ le_rfl,
    aligned_prefix w m n _ ht] at htail
  rw [hlen,segment_append,segment_append,segment_append,segment_append]
  have h1 : L*n+t+(L-t) = L*(n+1) := by
    rw [Nat.mul_add,Nat.mul_one]; dsimp [L] at *; omega
  have h2 : L*n+t+(L-t+L) = L*(n+2) := by
    rw [Nat.mul_add]; dsimp [L] at *; omega
  have h3 : L*n+t+(L-t+L+L) = L*(n+3) := by
    rw [Nat.mul_add]; dsimp [L] at *; omega
  have h4 : L*n+t+(L-t+L+L+L) = L*(n+4) := by
    rw [Nat.mul_add]; dsimp [L] at *; omega
  change segment w (L*n+t) (L-t) + segment w (L*n+t+(L-t)) L +
    segment w (L*n+t+(L-t+L)) L + segment w (L*n+t+(L-t+L+L)) L +
    segment w (L*n+t+(L-t+L+L+L)) t = _
  rw [h1,h2,h3,h4]
  rw [aligned_prefix w m (n+1) _ le_rfl, aligned_prefix w m (n+2) _ le_rfl,
      aligned_prefix w m (n+3) _ le_rfl, aligned_prefix w m (n+4) _ ht]
  unfold bridge blockWeight
  dsimp [L] at *
  linarith

def isBest (w : Weight) (m : ℕ) (c : ZMod 3) : Prop :=
  ∀ a, blockWeight w m a ≤ blockWeight w m c

theorem choose_next (w : Weight) (m : ℕ) (c : ZMod 3) (hc : isBest w m c) :
    ∃ d, isBest w (m+1) d ∧ (d=c ∨ d=c-1) := by
  have hle : blockWeight w (m+1) (c+1) ≤ blockWeight w (m+1) c := by
    have h : ∀ d : ZMod 3, d+1+1=d-1 := by decide
    rw [block_rec,block_rec,h c]
    linarith [hc (c+1),hc (c-1)]
  have allcases : ∀ a c : ZMod 3, a=c ∨ a=c+1 ∨ a=c-1 := by decide
  have cases (a : ZMod 3) := allcases a c
  by_cases h : blockWeight w (m+1) (c-1) ≤ blockWeight w (m+1) c
  · refine ⟨c,?_,Or.inl rfl⟩
    intro a
    rcases cases a with rfl|rfl|rfl
    · exact le_rfl
    · exact hle
    · exact h
  · refine ⟨c-1,?_,Or.inr rfl⟩
    intro a
    rcases cases a with rfl|rfl|rfl
    · exact le_of_lt (lt_of_not_ge h)
    · exact hle.trans (le_of_lt (lt_of_not_ge h))
    · exact le_rfl

theorem upper_four (w : Weight) (m : ℕ) (c : ZMod 3) (H : ℤ)
    (hc : isBest w m c) (hH : ∀ s, segment w s (4^m) ≤ H) :
    ∀ s, segment w s (4^(m+1)) ≤ H+3*blockWeight w m c := by
  intro s
  let n := s/4^m
  let t := s%4^m
  have ht : t < 4^m := Nat.mod_lt _ (by positivity)
  have hs : s = 4^m*n+t := (Nat.div_add_mod s (4^m)).symm
  obtain ⟨u,hu⟩ := bridge_occurs w m (letter n) (letter (n+4)) t ht.le
  rw [hs,window_four _ _ _ _ ht.le,← hu]
  linarith [hH u,hc (letter (n+1)),hc (letter (n+2)),hc (letter (n+3))]

theorem lift_bridge (w : Weight) (m : ℕ) (c : ZMod 3) (t : ℕ) (ht : t < 4^m)
    (side : Bool) :
    ∃ T < 4^(m+1), bridge w (m+1) (c-1) c T =
      (if side then bridge w m c (c+1) t else bridge w m (c-1) c t) +
        3*blockWeight w m c := by
  obtain ⟨n,hn,hn'⟩ := letter_pair (c-1) c
  let j : ℕ := if side then 3 else 2
  let T := 4^m*j+t
  have hj : j < 4 := by dsimp [j]; split <;> decide
  have hT : T < 4^(m+1) := by
    rw [pow_succ]
    dsimp [T]
    have h : 4^m*j+4^m ≤ 4^m*4 := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨T,hT,?_⟩
  have hs : 4^(m+1)*n+T=4^m*(4*n+j)+t := by dsimp [T]; rw [pow_succ]; ring
  rw [← hn,← hn',← window_bridge w (m+1) n T hT.le,hs,window_four w m (4*n+j) t ht.le,hn,hn']
  cases side
  · dsimp [j]
    have ha : letter (4*n+2)=c-1 := by simpa [hn] using letter_step n 2 (by decide)
    have hb : letter (4*n+2+4)=c := by
      rw [show 4*n+2+4=4*(n+1)+2 by ring,letter_step _ 2 (by decide)]
      simp [hn']
    have h1 : letter (4*n+2+1)=c := by
      rw [show 4*n+2+1=4*n+3 by ring,letter_step n 3 (by decide)]
      simp [hn]
    have h2 : letter (4*n+2+2)=c := by
      rw [show 4*n+2+2=4*(n+1)+0 by ring,letter_step _ 0 (by decide)]
      simp [hn']
    have h3 : letter (4*n+2+3)=c := by
      rw [show 4*n+2+3=4*(n+1)+1 by ring,letter_step _ 1 (by decide)]
      simp [hn']
    rw [ha,hb,h1,h2,h3]
    ring
  · dsimp [j]
    have ha : letter (4*n+3)=c := by rw [letter_step n 3 (by decide)]; simp [hn]
    have hb : letter (4*n+3+4)=c+1 := by
      rw [show 4*n+3+4=4*(n+1)+3 by ring,letter_step _ 3 (by decide)]
      simp [hn']
    have h1 : letter (4*n+3+1)=c := by
      rw [show 4*n+3+1=4*(n+1)+0 by ring,letter_step _ 0 (by decide)]
      simp [hn']
    have h2 : letter (4*n+3+2)=c := by
      rw [show 4*n+3+2=4*(n+1)+1 by ring,letter_step _ 1 (by decide)]
      simp [hn']
    have h3 : letter (4*n+3+3)=c := by
      rw [show 4*n+3+3=4*(n+1)+2 by ring,letter_step _ 2 (by decide)]
      simp [hn']
    rw [ha,hb,h1,h2,h3]
    ring

theorem extremal_bridge (w : Weight) (m : ℕ) :
    ∃ c : ZMod 3, isBest w m c ∧ ∃ t < 4^m, ∃ side : Bool,
      ∀ s, segment w s (4^m) ≤
        (if side then bridge w m c (c+1) t else bridge w m (c-1) c t) := by
  induction m with
  | zero =>
    classical
    obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ (blockWeight w 0)
      (Finset.univ_nonempty : (Finset.univ : Finset (ZMod 3)).Nonempty)
    have hbest : isBest w 0 c := fun a => hc a (Finset.mem_univ a)
    refine ⟨c,hbest,0,by decide,true,?_⟩
    intro s
    have hz : letter 0 = 0 := by unfold letter; rw [digitCount]; simp
    simpa [segment,bridge,blockWeight,prefixWeight,hz] using hbest (letter s)
  | succ m ih =>
    obtain ⟨c,hc,t,ht,side,hH⟩ := ih
    obtain ⟨d,hd,he⟩ := choose_next w m c hc
    obtain ⟨T,hT,hbridge⟩ := lift_bridge w m c t ht side
    have hupper := upper_four w m c _ hc hH
    have hfinal : ∀ s, segment w s (4^(m+1)) ≤ bridge w (m+1) (c-1) c T := by
      intro s
      rw [hbridge]
      exact hupper s
    rcases he with he|he
    · subst d
      exact ⟨c,hd,T,hT,false,hfinal⟩
    · subst d
      have hz : c-1+1=c := sub_add_cancel _ _
      refine ⟨c-1,hd,T,hT,true,?_⟩
      intro s
      simpa only [hz,ite_true] using hfinal s

noncomputable def maximum (w : Weight) (m : ℕ) : ℤ :=
  sSup (Set.range fun s => segment w s (4^m))

theorem max_attained (w : Weight) (m : ℕ) :
    ∃ s, segment w s (4^m) = maximum w m ∧
      ∀ u, segment w u (4^m) ≤ maximum w m := by
  obtain ⟨c,hc,t,ht,side,hH⟩ := extremal_bridge w m
  cases side
  · obtain ⟨s,hs⟩ := bridge_occurs w m (c-1) c t ht.le
    have hm : ∀ u, segment w u (4^m) ≤ segment w s (4^m) := by
      intro u
      rw [hs]
      exact hH u
    have hmax : maximum w m = segment w s (4^m) := by
      unfold maximum
      exact (IsGreatest.csSup_eq ⟨⟨s,rfl⟩,by rintro _ ⟨u,rfl⟩; exact hm u⟩)
    exact ⟨s,hmax.symm,fun u => hmax.symm ▸ hm u⟩
  · obtain ⟨s,hs⟩ := bridge_occurs w m c (c+1) t ht.le
    have hm : ∀ u, segment w u (4^m) ≤ segment w s (4^m) := by
      intro u
      rw [hs]
      exact hH u
    have hmax : maximum w m = segment w s (4^m) := by
      unfold maximum
      exact (IsGreatest.csSup_eq ⟨⟨s,rfl⟩,by rintro _ ⟨u,rfl⟩; exact hm u⟩)
    exact ⟨s,hmax.symm,fun u => hmax.symm ▸ hm u⟩

noncomputable def bestBlock (w : Weight) (m : ℕ) := (Finset.univ : Finset (ZMod 3)).sup' Finset.univ_nonempty (blockWeight w m)

theorem bestBlock_eq (w : Weight) (m : ℕ) (c : ZMod 3) (hc : isBest w m c) :
    bestBlock w m = blockWeight w m c := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a _ => hc a
  · exact Finset.le_sup' _ (Finset.mem_univ c)

theorem max_rec (w : Weight) (m : ℕ) :
    maximum w (m+1) = maximum w m + 3*bestBlock w m := by
  obtain ⟨c,hc,t,ht,side,hH⟩ := extremal_bridge w m
  let H := if side then bridge w m c (c+1) t else bridge w m (c-1) c t
  have hHatt : ∃ s, segment w s (4^m) = H := by
    cases side
    · exact bridge_occurs w m (c-1) c t ht.le
    · exact bridge_occurs w m c (c+1) t ht.le
  obtain ⟨s,hs⟩ := hHatt
  have hmax : maximum w m = H := by
    unfold maximum
    exact IsGreatest.csSup_eq ⟨⟨s,hs⟩,by rintro _ ⟨u,rfl⟩; exact hH u⟩
  obtain ⟨T,hT,hbridge⟩ := lift_bridge w m c t ht side
  obtain ⟨v,hv⟩ := bridge_occurs w (m+1) (c-1) c T hT.le
  have hupper := upper_four w m c H hc hH
  rw [hmax,bestBlock_eq w m c hc]
  unfold maximum
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨v,hv.trans hbridge⟩
  · rintro _ ⟨u,rfl⟩
    exact hupper u

end AdditiveCounterexample
