import Mathlib.Tactic

example (n : ℕ) (h1 : n % 2 = 0) (h2 : n < 10) : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by
  omega
