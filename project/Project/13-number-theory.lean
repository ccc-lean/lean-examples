import Mathlib

set_option linter.style.header false

/-!
# 13 - 數論：整除、最大公因數、質數

數論是 Lean 裡「被自動化得最徹底」的領域：`decide`、`norm_num`、`omega`
可以處理絕大多數的具體計算。
-/

#check Nat.dvd
#check Nat.gcd
#check Nat.Coprime
#check Nat.Prime
#check Nat.mod

/-! ## 整除 -/

example : (4 : ℕ) ∣ 12 := by decide
example : (5 : ℕ) ∣ 12 := by decide

theorem dvd_add (a b c : ℕ) (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b + c := by
  rcases h1 with ⟨m, hm⟩
  rcases h2 with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  omega

/-! ## 最大公因數 -/

example : Nat.gcd 12 18 = 6 := by decide
example : Nat.gcd 12 18 = Nat.gcd 18 12 := Nat.gcd_comm _ _

theorem gcd_dvd (a b : ℕ) : Nat.gcd a b ∣ a := Nat.gcd_dvd_left _ _

theorem gcd_dvd' (a b : ℕ) : Nat.gcd a b ∣ b := by
  simpa [Nat.gcd_comm] using Nat.gcd_dvd_left b a

/-! ## 互質 -/

#check Nat.Coprime.gcd_eq_one

example : Nat.Coprime 3 4 := ⟨by decide⟩
example : Nat.gcd 3 4 = 1 := by decide

/--
**歐幾里德引理**的推論：若 `a` 與 `b` 互質，且 `a ∣ c`、`b ∣ c`，則 `a * b ∣ c`。
-/
theorem coprime_mul_dvd (a b c : ℕ) (h : Nat.Coprime a b) (h1 : a ∣ c) (h2 : b ∣ c) :
    a * b ∣ c := by
  obtain ⟨q, hq⟩ := h2
  have h3 : a ∣ b * q := by rw [← hq]; exact h1
  have h4 : a ∣ q := h.dvd_mul_left.mp h3
  obtain ⟨r, hr⟩ := h4
  refine ⟨r, ?_⟩
  calc
    c = b * q := hq
    _ = b * (a * r) := by rw [hr]
    _ = a * b * r := by ring

/-! ## 模運算 -/

example : (2 ^ 10 : ℕ) % 7 = 2 := by norm_num
example : (17 : ℕ) % 5 = 2 := by norm_num

/-- 冪的模運算：`(a ^ b) % n = (a % n) ^ b % n`。 -/
theorem pow_mod_demo (a b n : ℕ) : a ^ b % n = (a % n) ^ b % n :=
  Nat.pow_mod a b n

/-! ## 質數 -/

#check Nat.prime_iff
#check Nat.Prime.one_lt
#check Nat.Prime.dvd_mul

example : Nat.Prime 7 := by decide
example : ¬ Nat.Prime 8 := by decide

/-- 大於 1 的質數除了 2 以外都是奇數。 -/
theorem prime_odd (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) : p % 2 = 1 := by
  have hne : ¬ Even p := by
    intro h
    exact h2 (Nat.Prime.even_iff hp).mp h
  have hmod : ¬ (p % 2 = 0) := by
    simpa [Nat.even_iff] using hne
  omega

/-- **歐幾里德引理**：質數整除乘積，則整除其中一個因子。 -/
theorem euclid_lemma (p m n : ℕ) (hp : Nat.Prime p) : p ∣ m * n ↔ p ∣ m ∨ p ∣ n :=
  hp.dvd_mul

/-! ## Mathlib 裡已經證明好的深定理 -/

#check exists_prime_lt_and_le_two_mul

/-- **伯特蘭質數定理**：對任何 `n > 1`，存在質數 `p` 滿足 `n < p ≤ 2n`。 -/
theorem bertrand (n : ℕ) (hn : n ≠ 0) : ∃ p, n < p ∧ p ≤ 2 * n ∧ Nat.Prime p :=
  exists_prime_lt_and_le_two_mul n hn

/-! ## `Nat.find`：在可判定搜尋中找最小值 -/

#check Nat.find

example : Nat.find (fun n => 3 ≤ n) = 3 := by decide
