import Mathlib.Tactic

example (a b c : ℤ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  apply?
  -- InfoView 會建議：exact le_trans h1 h2 或 apply le_trans
