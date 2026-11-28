import Mathlib.Tactic

example (h : ∃ x : ℤ, x = 1 ∨ x = -1) : x_sq_eq_one : ∃ y : ℤ, y ^ 2 = 1 := by
  rcases h with ⟨x, rfl | rfl⟩
  · exact ⟨1, by ring⟩
  · exact ⟨-1, by ring⟩
