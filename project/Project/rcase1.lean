import Mathlib.Tactic

example (n : ℕ) (h : n = 0 ∨ (n > 2 ∧ n < 5)) : n < 5 := by
  rcases h with rfl | ⟨hn2, hn5⟩
  · omega
  · omega
