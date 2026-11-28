import Mathlib

set_option linter.style.header false

/-!
# 05 - 數學歸納法

歸納法是 Lean 裡最重要的證明方法之一。Lean 有兩種歸納的觀點：

* **原語**：`Nat.rec`、`List.rec` —— 這是資料型別「如何被建構」的定義。
* **tactic**：`induction` —— 自動把原語套用到目標上。

另外還有：
* **強歸納法** `Nat.strong_induction_on`
* **良基遞迴** `termination_by` / `decreasing_by`
-/

/-! ## `induction` tactic：最常用的形式 -/

/-- 先自己定義一個遞迴函式，再用歸納法證明它的公式。 -/
def sumTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

theorem twice_sumTo (n : ℕ) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [sumTo]
      nlinarith [ih]

/-- 歸納到「存在性」的命題。 -/
theorem zero_or_succ (n : ℕ) : n = 0 ∨ ∃ m, n = m + 1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
      cases ih with
      | inl h => exact Or.inr ⟨k, by simp [h]⟩
      | inr h =>
          obtain ⟨m, hm⟩ := h
          exact Or.inr ⟨m + 1, by simp [hm]⟩

/-! ## `induction` 的 `with` / `case` 兩種語法 -/

theorem add_comm_nat (n m : ℕ) : n + m = m + n := by
  induction n with
  | zero => simp
  | succ k ih =>
      -- 歸納假設 ih : k + m = m + k，`omega` 會自動處理加法的結合律
      omega

/-! ## `generalizing`：把變數推回假設裡 -/

theorem add_comm_gen (n m : ℕ) : n + m = m + n := by
  induction n generalizing m with
  | zero => simp
  | succ k ih =>
      omega

/-! ## Term mode 的歸納法：`Nat.rec` -/

#check Nat.rec
#check Nat.recOn
#check Nat.strongRec

/--
`Nat.rec` 的型別：

```
Nat.rec : {motive : ℕ → Sort u} → motive 0 →
         (∀ n, motive n → motive n.succ) → ∀ n, motive n
```

也就是說：給定「0 的情形」與「歸納步驟」，就能得到所有自然數的結論。
-/
theorem add_zero_term (n : ℕ) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show Nat.succ k + 0 = Nat.succ k
      rw [Nat.add_zero]

/-! ## 對 `List` 歸納 -/

theorem list_map_length (l : List ℕ) : (l.map fun x => x + 1).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, List.length_cons]
      rw [ih]

theorem rev_involutive (l : List ℕ) : l.reverse.reverse = l := by
  exact List.reverse_reverse l

/-! ## 歸納到命題層級（對證明做歸納） -/

theorem exists_succ_add (n : ℕ) : ∃ m, n = m + 1 ∨ n = 0 := by
  induction n with
  | zero => exact ⟨0, Or.inr rfl⟩
  | succ k ih =>
      rcases ih with ⟨m, (hm | hm)⟩
      · exact ⟨m + 1, Or.inl (by omega)⟩
      · exact ⟨0, Or.inl (by omega)⟩

/-! ## 強歸納法 -/

/--
強歸納法假設「所有比 n 小的」情形都成立。
`Nat.strong_induction_on` 是它的 tactic 版本。
下面證明：每個自然數 n 都存在 k ≤ n 使得 k * k ≥ n。
-/
theorem strong_demo (n : ℕ) : ∃ k ≤ n, k * k ≥ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => exact ⟨0, by omega, by omega⟩
      | succ m =>
          cases m with
          | zero => exact ⟨1, by omega, by omega⟩
          | succ k =>
              -- 歸納假設可以用在「所有比 n 小的」自然數上
              obtain ⟨k', hk1, hk2⟩ := ih (k + 1) (by omega)
              refine ⟨k' + 1, by omega, ?_⟩
              calc
                (k' + 1) * (k' + 1) = k' * k' + 2 * k' + 1 := by ring
                _ ≥ (k + 1) + (2 * k' + 1) := Nat.add_le_add_right hk2 _
                _ ≥ k + 2 := by omega

/-! ## 良基遞迴：定義一個遞迴函式並證明它終止 -/

/--
`termination_by` 指定遞迴的「度量」，`decreasing_by` 證明度量嚴格遞減。
這是 Lean 中「歸納」的底層機制：`Nat.rec` 就是度量的特例。
-/
def digitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 10 + digitSum ((n + 1) / 10)
  termination_by n => n
  decreasing_by
    simp_wf
    omega

#eval digitSum 12345   -- 15

/-! ## `Acc`：良基關係的核心資料型 -/

#check Acc
#check WellFounded

/-! ## 對有限集合求和的歸納 -/

/--
`Finset.sum_range_succ` 說明「range (n+1) 的和 = range n 的和 + n」。
-/
theorem twice_sum_range_succ (n : ℕ) : 2 * (∑ k ∈ Finset.range (n + 1), k) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
      calc
        2 * (∑ x ∈ Finset.range ((k + 1) + 1), x)
            = 2 * ((∑ x ∈ Finset.range (k + 1), x) + (k + 1)) := by
              rw [Finset.sum_range_succ]
        _ = k * (k + 1) + 2 * (k + 1) := by nlinarith [ih]
        _ = (k + 1) * (k + 2) := by ring
