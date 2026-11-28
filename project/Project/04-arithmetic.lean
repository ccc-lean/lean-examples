import Mathlib

set_option linter.style.header false

/-!
# 04 - 算術：用自動化 tactic 處理數字

Lean 的數學證明幾乎不需要手算。Mathlib 提供了一系列「自動化 tactic」，
把等式/不等式交給專門的決策程序處理。

速查表：

| 目標形狀              | 推薦 tactic        |
|-----------------------|--------------------|
| 具體數字相等/不等      | `norm_num`         |
| 多項式恆等式           | `ring` / `ring_nf` |
| 線性不等式             | `linarith`         |
| 非線性不等式           | `nlinarith`        |
| 整數線性算術（含 `≤`） | `omega`            |
| 有理式（含除法）        | `field_simp`       |
| 正性/非負性            | `positivity`       |
| 可判定的封閉命題        | `decide`           |
-/

/-! ## `norm_num`：把數字算到底 -/

example : (2 : ℕ) ^ 10 = 1024 := by norm_num
example : (2 : ℤ) ^ 10 = 1024 := by norm_num
example : (2 : ℚ) ^ 10 = 1024 := by norm_num
example : (2 : ℕ) % 7 = 2 := by norm_num
example : (7 : ℕ) / 2 = 3 := by norm_num
example : (-3 : ℤ) ^ 3 = -27 := by norm_num
example : Nat.factorial 3 = 6 := by norm_num   -- 階乘

/-! ## `ring`：多項式恆等式 -/

example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring

example (a b c : ℂ) : a * (b + c) = a * b + a * c := by ring

example (x : ℝ) : x ^ 2 - x ^ 2 = 0 := by ring

-- `ring_nf` 把目標正規化，常搭配 `simp`
example (x y : ℝ) : x ^ 2 + 2 * x * y + y ^ 2 = (x + y) ^ 2 := by
  ring_nf

/-! ## `linarith`：線性不等式 -/

example (x y : ℝ) (h1 : x ≤ 3) (h2 : y ≤ 4) : x + y ≤ 7 := by
  linarith

example (x : ℝ) (h : 2 * x ≤ 6) : x ≤ 3 := by
  linarith

-- `linarith` 只用上下文中的不等式，所以要自己提供線性關係
example (x y : ℝ) : x + y ≤ 2 * max x y := by
  linarith [le_max_left x y, le_max_right x y]

/-! ## `nlinarith`：非線性（可以平方）不等式 -/

example (x : ℝ) : x ^ 2 + 1 > 0 := by
  nlinarith [sq_nonneg x]

-- `nlinarith` 只能處理單一不等式；要得到析取，先把等式變成乘積為零
example (x : ℝ) (h : x ^ 2 = 4) : x = 2 ∨ x = -2 := by
  have h2 : (x - 2) * (x + 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp h2 with hx | hx
  · left; linarith
  · right; linarith

/-! ## `positivity`：證明非負/正 -/

example : (0 : ℝ) ≤ (3 : ℝ) ^ 2 := by positivity

example (a b : ℝ) (h : 0 < a) (h2 : 0 < b) : 0 < a * b := by positivity

/-! ## `field_simp`：有理式（消掉分母） -/

example (x : ℝ) (h : x ≠ 0) : 1 / x * x = 1 := by
  field_simp

example (x : ℝ) (h : x ≠ 0) : (1 / x) ^ 2 = 1 / (x * x) := by
  field_simp

/-! ## `omega`：ℕ / ℤ 上的線性整數算術 -/

example (n : ℕ) (h : n ≤ 5) : n + 1 ≤ 6 := by omega
example (a b : ℤ) (h1 : a ≤ 3) (h2 : b ≤ 4) : a + b ≤ 7 := by omega
example (n : ℕ) (h : 2 * n = 8) : n = 4 := by omega
example (n m : ℕ) (h : n + 1 ≤ m) : n < m := by omega

/-! ## `decide`：封閉且可判定的命題 -/

example : (2 : ℕ) + 2 = 4 := by decide

-- `Fin` 上的命題也可以直接算
example (n : Fin 5) (h : n.val = 3) : n.val + 1 = 4 := by
  omega

/-! ## 跨型別的數字強制轉換 -/

example : ((2 : ℕ) : ℤ) = (2 : ℤ) := by norm_num

example (n : ℕ) : (0 : ℤ) ≤ (n : ℤ) := by
  exact Int.natCast_nonneg n

/-! ## 結合使用：`simp` + `norm_num` + `ring` -/

example (n : ℕ) : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
  ring

example (n : ℕ) (h : n = 5) : n ^ 2 = 25 := by
  simp [h]

/-! ## 最大公因數與最小公倍數 -/

#check Nat.gcd
#check Nat.lcm

example : Nat.gcd 12 18 = 6 := by decide
example : Nat.lcm 4 6 = 12 := by decide

/-! ## 模運算與整除 -/

example : (2 ^ 10 : ℕ) % 7 = 2 := by norm_num

example : (12 : ℕ) % 5 = 2 := by norm_num

theorem divides_demo (a b : ℕ) (h : a ∣ b) : ∃ c, b = a * c := by
  exact h

/-! ## 為自訂引理加上 `simp` 屬性 -/

theorem double_eq (n : ℕ) : 2 * n = n + n := Nat.two_mul n

example (n : ℕ) : 2 * n + 0 = n + n := by
  simp [double_eq]
