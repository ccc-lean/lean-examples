import Mathlib.Tactic

example (x y : ℝ) (h1 : 2 * x + y ≤ 10) (h2 : x ≥ 3) (h3 : y > 1) :
    x + y < 8 := by
  linarith
