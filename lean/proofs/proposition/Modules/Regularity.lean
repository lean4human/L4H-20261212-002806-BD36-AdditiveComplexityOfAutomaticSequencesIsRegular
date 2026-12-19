import Complexity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace AdditiveCounterexample

open Finset Set

def kernel (f : ℕ → ℤ) : Set (ℕ → ℤ) :=
  Set.range fun index : {p : ℕ × ℕ // p.2 < 2^p.1} => fun n => f (2^index.val.1*n+index.val.2)

def reduced (f : ℕ → ℤ) : ℕ → ZMod 2 := fun n => f n

theorem finite_reductions (S : Submodule ℤ (ℕ → ℤ)) (hS : S.FG) :
    (reduced '' (S : Set (ℕ → ℤ))).Finite := by
  classical
  obtain ⟨generators,hgen⟩ := hS
  let values : (generators → ZMod 2) → ℕ → ZMod 2 := fun c n => ∑ i : generators, c i * (i.val n : ZMod 2)
  apply (Set.finite_range values).subset
  rintro g ⟨f,hf,rfl⟩
  rw [← hgen] at hf
  obtain ⟨c,hc⟩ := Submodule.mem_span_finset'.mp hf
  refine ⟨fun i => c i,?_⟩
  funext n
  have h := congrFun hc n
  unfold reduced values
  rw [← h]
  simp [Finset.sum_apply]

theorem finite_kernel_mod (f : ℕ → ℤ) (hf : (Submodule.span ℤ (kernel f)).FG) :
    (reduced '' kernel f).Finite :=
  (finite_reductions _ hf).subset (Set.image_mono Submodule.subset_span)

theorem powers_eventually_periodic (f : ℕ → ℤ) (hf : (Submodule.span ℤ (kernel f)).FG) :
    ∃ p > 0, ∃ N, ∀ n ≥ N, (f (4^(n+p)) : ZMod 2) = f (4^n) := by
  let K := reduced '' kernel f
  have hK : K.Finite := finite_kernel_mod _ hf
  let orbit : ℕ → K := fun m => ⟨fun n => f (4^m*n), by
    refine ⟨fun n => f (4^m*n),?_,rfl⟩
    refine ⟨⟨(2*m,0),by positivity⟩,?_⟩
    funext n
    change f (2^(2*m)*n+0)=_
    rw [pow_mul]
    rfl⟩
  let : Finite K := hK.to_subtype
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite orbit
  have equal (i j : ℕ) (he : orbit i = orbit j) (t : ℕ) :
      (f (4^(i+t)) : ZMod 2) = f (4^(j+t)) := by
    have hx := congrFun (congrArg Subtype.val he) (4^t)
    simpa only [orbit,pow_add] using hx
  by_cases h : i<j
  · refine ⟨j-i,by omega,i,?_⟩
    intro n hn
    have hx := (equal i j he (n-i)).symm
    rw [show i+(n-i)=n by omega,show j+(n-i)=n+(j-i) by omega] at hx
    exact hx
  · have h' : j < i := by omega
    refine ⟨i-j,by omega,j,?_⟩
    intro n hn
    have hx := (equal j i he.symm (n-j)).symm
    rw [show j+(n-j)=n by omega,show i+(n-j)=n+(i-j) by omega] at hx
    exact hx

theorem gap_eventually_periodic (hf : (Submodule.span ℤ (kernel complexity)).FG) :
    ∃ p > 0, ∃ N, ∀ n ≥ N, (gap (n+p) : ZMod 2) = gap n := by
  obtain ⟨p,hp,N,hN⟩ := powers_eventually_periodic complexity hf
  refine ⟨p,hp,N,?_⟩
  intro n hn
  have h0 : (aSeq (n+p) : ZMod 2) = (aSeq n : ZMod 2) := hN n hn
  have h1 : (aSeq ((n+1)+p) : ZMod 2) = (aSeq (n+1) : ZMod 2) := hN (n+1) (by omega)
  rw [show (n+1)+p=(n+p)+1 by omega,aSeq_rec,aSeq_rec,Int.cast_add,Int.cast_add,
      Int.cast_mul,Int.cast_mul,h0] at h1
  norm_num at h1
  exact h1.resolve_right (by decide)

end AdditiveCounterexample
