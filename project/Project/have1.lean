import Mathlib.Tactic

example (x : ℝ) (h1 : x > 0) (h2 : x < 1) : x ^ 2 < 1 := by
  have hx_nonneg : 0 ≤ x := by linarith
  have hx_le : x ≤ 1 := by linarith
  nlinarith
