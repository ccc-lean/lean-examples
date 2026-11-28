import Mathlib

set_option linter.style.header false

/-!
# 03 - Tactic mode：常用 tactic 巡禮

`by` 後面是一串 tactic，每個 tactic 會把「證明目標」推到下一個更簡單的目標。
本檔依「目標形狀」分類說明最常用的 tactic。
-/

/-! ## `rfl` / `exact` / `apply` -/

-- 目標是 `a = a`（定義直接成立）
example : 1 + 1 = 2 := rfl

-- 目標已經有現成的證明：`exact` 直接交出
theorem add_comm_zero (n : ℕ) : n + 0 = 0 + n := by
  rw [Nat.add_zero, Nat.zero_add]

-- `apply` 把目標「套用」到一個引理上，產生新的子目標
example (n : ℕ) : n + 0 = n := by
  apply Nat.add_zero

-- `exact?` / `apply?` 可以讓 Lean 建議引理（本檔不啟用互動式）
-- example (n : ℕ) : n + 0 = n := by exact Nat.add_zero n

/-- `refine` 給你更細緻的控制，可以留下 `_` 讓 Lean 補 -/
example (n : ℕ) : n + 0 = n := by
  refine Nat.add_zero n

/-! ## `intro`：把蘊含的假設引進來 -/

theorem and_intro_tactic (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp
  · exact hq

-- `intro` 把蘊含的假設引進來
example {P Q : Prop} (h : P → Q) (hp : P) : Q := by
  exact h hp

-- 當命題寫成 `∀` 時，`intro` 會逐一引入
example (P Q : Prop) : P → (Q → (P → (Q → P))) := by
  intro _ _ hP _
  exact hP

/-! ## `rw`：用等式改寫 -/

example (n : ℕ) (h : n = 3) : n + 1 = 4 := by
  rw [h]   -- 目標變成 3 + 1 = 4，`rw` 會自動用 `rfl` 收尾

-- `←` 表示反向重寫
example (n : ℕ) (h : 3 = n) : n + 1 = 4 := by
  rw [← h]   -- 反向重寫

-- `simp` 會把重複的證明丟掉
example (n : ℕ) (h : n = 3) : n + 1 = 4 := by
  simp [h]

-- `simp only` 只用指定的引理
example (n : ℕ) : n + 0 = n := by
  simp only [Nat.add_zero]

/-! ## `cases`：拆開歸納型 / 假設 -/

example (n : ℕ) : n = 0 ∨ ∃ m, n = Nat.succ m := by
  cases n with
  | zero => exact Or.inl rfl
  | succ m => exact Or.inr ⟨m, rfl⟩

-- 對證明做 cases
example (h : 2 + 2 = 4) : 4 = 4 := by
  cases h
  rfl

/-- `rcases`：結構化的 `cases`，支援 `⟨a, b⟩` 模式 -/
example (h : 2 + 2 = 4 ∧ 1 + 1 = 2) : 4 = 4 := by
  rcases h with ⟨h1, h2⟩
  cases h1
  rfl

/-- `obtain` 讀起來更像自然語言 -/
example (h : 2 + 2 = 4 ∧ 1 + 1 = 2) : 4 = 4 := by
  obtain ⟨h1, h2⟩ := h
  cases h1
  rfl

/-! ## `have` / `show` / `suffices` / `calc` -/

/-- `have` 建立中間引理 -/
theorem three_mul_three : 3 * 3 = 9 := by
  have h : 3 * 3 = 3 + 3 + 3 := by omega
  omega

/-- `calc` 寫計算過程 -/
theorem calc_demo : (2 : ℕ) ^ 4 = 16 := by
  calc
    2 ^ 4 = 2 ^ (2 + 2) := by norm_num
    _ = (2 ^ 2) * (2 ^ 2) := by rw [pow_add]
    _ = 4 * 4 := by norm_num
    _ = 16 := by norm_num

/-- `suffices`：把目標換成一個「夠用的」目標 -/
example (n : ℕ) : n + 0 = n := by
  suffices n + 0 = n + 0 by rfl
  exact Nat.add_zero n

/-! ## `subst` 與 `replace` -/

example (n : ℕ) (h : n + 1 = 5) : n = 4 := by
  have h' : n = 5 - 1 := by omega
  omega

/-- `subst` 用等式取代變數 -/
example (n : ℕ) (h : n = 3) : n + 1 = 4 := by
  subst h
  rfl

/-! ## 演算法式 tactic（automation） -/

-- `omega`：決定性整數算術，完全自動
example (n : ℕ) (h : n ≤ 5) : n + 1 ≤ 6 := by omega

-- `norm_num`：把數字算成正規形
example : (2 : ℕ) ^ 10 = 1024 := by norm_num

-- `decide`：把命題當成布林運算
example : (2 : ℕ) + 2 = 4 := by decide

-- `simp_all`：simp 然後關閉所有子目標
example (n : ℕ) (h : n = 3) : n + 1 = 4 := by
  simp_all

-- 從上下文找出矛盾：`omega` / `exact absurd`
example (h1 : 2 + 2 = 4) (h2 : 2 + 2 = 5) : False := by
  omega

/-! ## `generalize` / `revert` / `induction` 的配合 -/

theorem double_even (n : ℕ) : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
      obtain ⟨m, hm | hm⟩ := ih
      · refine ⟨m, ?_⟩
        omega
      · refine ⟨m + 1, ?_⟩
        omega

/-! ## `simp` 的自訂引理 -/

/-- `simp [myLemma]` 加入一條簡化規則 -/
theorem my_add_one (n : ℕ) : n + 1 = Nat.succ n := rfl

example (n : ℕ) : n + 1 = Nat.succ n := by
  simp only [my_add_one]

/-! ## `exact?` 的替代品：`apply` + `simp` 的組合 -/

theorem sum_to_prod (a b : ℕ) : a + b = a + b := by
  simp
