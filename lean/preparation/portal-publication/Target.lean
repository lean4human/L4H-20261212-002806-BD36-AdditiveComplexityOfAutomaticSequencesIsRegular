import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (alphabetMax : ℕ), 1 ≤ alphabetMax →
      ∀ word : ℕ → Fin (alphabetMax + 1),
        let kernel {α : Type} (sequence : ℕ → α) : Set (ℕ → α) :=
          Set.range (fun index : {p : ℕ × ℕ // p.2 < k ^ p.1} =>
            fun n => sequence (k ^ index.val.1 * n + index.val.2))
        let additiveComplexity (length : ℕ) : ℤ :=
          (Set.ncard (Set.range (fun start : ℕ =>
            Finset.sum (Finset.range length) (fun offset => (word (start + offset)).val))) : ℤ)
        (kernel word).Finite →
          (Submodule.span ℤ (kernel additiveComplexity)).FG
