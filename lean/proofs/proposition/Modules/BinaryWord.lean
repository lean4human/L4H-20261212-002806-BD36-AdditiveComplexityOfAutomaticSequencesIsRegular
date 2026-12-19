import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace AdditiveCounterexample

def digitCount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else digitCount (n / 4) + if n % 4 = 3 then 1 else 0
termination_by n
decreasing_by omega

def letter (n : ℕ) : ZMod 3 := digitCount n

def binaryWord (n : ℕ) : Fin 2 := if letter n = 0 then 1 else 0

theorem digitCount_step (n r : ℕ) (hr : r < 4) :
    digitCount (4*n+r) = digitCount n + (if r = 3 then 1 else 0) := by
  rw [digitCount]
  split
  · have hn : n = 0 := by omega
    have hrr : r = 0 := by omega
    subst n; subst r; simp [digitCount]
  · have hdiv : (4*n+r)/4 = n := by omega
    have hmod : (4*n+r)%4 = r := by omega
    rw [hdiv,hmod]

theorem letter_step (n r : ℕ) (hr : r < 4) :
    letter (4*n+r) = letter n + if r = 3 then 1 else 0 := by
  unfold letter
  rw [digitCount_step n r hr, Nat.cast_add]
  split <;> simp_all

theorem letter_block (m n r : ℕ) (hr : r < 4^m) :
    letter (4^m*n+r) = letter n + letter r := by
  induction m generalizing n r with
  | zero => have : r = 0 := by simpa using hr
            subst r; have hz : letter 0 = 0 := by unfold letter; rw [digitCount]; simp
            simp [hz]
  | succ m ih =>
    have hdiv : r/4 < 4^m := by rw [pow_succ] at hr; omega
    have hmod : r%4 < 4 := Nat.mod_lt _ (by decide)
    have he : 4^(m+1)*n+r = 4*(4^m*n+r/4)+r%4 := by rw [pow_succ]; ring_nf; omega
    have hr' : r = 4*(r/4)+r%4 := by omega
    rw [he,letter_step _ _ hmod,ih _ _ hdiv]
    conv_rhs => rhs; rw [hr',letter_step _ _ hmod]
    rw [add_assoc]

theorem kernel_finite : (Set.range (fun index : {p : ℕ × ℕ // p.2 < 2 ^ p.1} =>
    fun n => binaryWord (2 ^ index.val.1 * n + index.val.2))).Finite := by
  let candidates : Fin 3 × ZMod 3 → ℕ → Fin 2 := fun p n =>
    if letter (if p.1 = 0 then n else 2*n + p.1.val - 1) + p.2 = 0 then 1 else 0
  apply (Set.finite_range candidates).subset
  rintro _ ⟨⟨⟨e,r⟩,hr⟩,rfl⟩
  have he : e = 2*(e/2)+e%2 := by omega
  let m := e/2
  have hm : 2^e = 4^m * 2^(e%2) := by
    conv_lhs => rw [he,pow_add,pow_mul]
    rfl
  by_cases hp : e%2=0
  · have hr' : r<4^m := by simpa [hm,hp] using hr
    refine ⟨(0,letter r),?_⟩
    funext n
    simp [candidates,binaryWord,hm,hp,letter_block m n r hr']
  · have hp' : e%2=1 := by omega
    have hr' : r<4^m*2 := by simpa [hm,hp'] using hr
    have hdiv : r/4^m < 2 := by
      exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa [mul_comm] using hr')
    let j := r/4^m
    let t := r%4^m
    have ht : t < 4^m := Nat.mod_lt _ (by positivity)
    have hsplit : r = 4^m*j+t := by dsimp [j,t]; exact (Nat.div_add_mod r (4^m)).symm
    refine ⟨(⟨j+1, by dsimp [j]; omega⟩,letter t),?_⟩
    funext n
    have he' : 2^e*n+r = 4^m*(2*n+j)+t := by rw [hm,hp',hsplit]; ring
    change candidates _ n = binaryWord (2^e*n+r)
    rw [he']
    unfold candidates binaryWord
    simp only [Fin.mk_eq_zero, Nat.succ_ne_zero, ite_false]
    rw [show 2*n+(j+1)-1=2*n+j by rw [← Nat.add_assoc, Nat.add_sub_cancel],letter_block m (2*n+j) t ht]

end AdditiveCounterexample
