import Mathlib.Tactic

example (a b : ℕ) : a + b = b + a := by
  exact?
  -- InfoView 通常會建議：exact Nat.add_comm a b
