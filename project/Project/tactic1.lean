import Mathlib

example (n : ℕ) (h : n = 3) : n + 1 = 4 := by
  rw [h]        -- 把 n 重寫成 3；目標變成 3 + 1 = 4
  rfl           -- 由定義得證
