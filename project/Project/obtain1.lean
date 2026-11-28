import Mathlib.Tactic

example (h : ∃ n : ℕ, n > 5 ∧ Even n) : ∃ k : ℕ, k > 2 := by
  obtain ⟨n, hn5, hn_even⟩ := h
  obtain ⟨k, hk⟩ := hn_even
  refine ⟨k, ?_⟩
  omega
