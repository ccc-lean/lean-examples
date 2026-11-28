import Mathlib

set_option linter.style.header false

/-!
# 07 - 有限集合 `Finset`

`Finset α` 是「不重複元素的集合」：`{1, 2, 3}`。

與 `Set` 的差別：
* `Set` 是 `α → Prop`，元素可能無限。
* `Finset` 是一個 list，只是保證元素不重複，因此可以談 `card`、`sum`、`product`。
-/

#check Finset
#check Finset.card
#check Finset.sum
#check Finset.product

/-! ## 基本操作 -/

example : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
example : (1 ∈ ({1, 2, 3} : Finset ℕ)) = true := by decide
example : (insert 4 ({1, 2, 3} : Finset ℕ)).card = 4 := by decide

#eval ({1, 2, 3} : Finset ℕ).sum
#eval ({1, 2, 3} : Finset ℕ).product
#eval ({1, 2, 3} : Finset ℕ).filter (fun n => n > 1)
#eval ({1, 2, 3} : Finset ℕ).image (fun n => n * 2)

/-! ## `Finset.induction`：對有限集合歸納 -/

/--
`Finset.induction` 的核心想法：任何有限集合都可以由「空集合」加入元素得到。
-/
theorem sum_insert_demo (s : Finset ℕ) (a : ℕ) (h : a ∉ s) :
    (insert a s).sum = s.sum + a := by
  rw [Finset.sum_insert h]

theorem card_insert_demo (s : Finset ℕ) (a : ℕ) (h : a ∉ s) :
    (insert a s).card = s.card + 1 := by
  simp [h]

/-- 用 `Finset.induction` 證明「每個元素都不超過總和」。 -/
theorem card_le_sum_of_one_le (s : Finset ℕ) (h : ∀ a ∈ s, 1 ≤ a) :
    s.card ≤ s.sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have h1 : 1 ≤ a := h a (Finset.mem_insert_self a s)
      omega

/-! ## `Finset.sum` 的基本引理 -/

#check Finset.sum_range
#check Finset.sum_range_succ
#check Finset.prod_range_succ
#check Finset.card_range
#check Finset.mem_range

example (n : ℕ) : (∑ k ∈ Finset.range n, k) ≤ n * n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      omega

example (n : ℕ) : (∏ k ∈ Finset.range n, (k + 1)) = n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ]
      omega

/-! ## `Finset.product` 與 `Finset.sum` 的其他引理 -/

#check Finset.sum_comm
#check Finset.prod_comm
#check Finset.sum_mul
#check Finset.sum_le_sum
#check Finset.card_le_card
#check Finset.disjoint_left
#check Finset.powerset
#check Finset.sum_congr

example (s t : Finset ℕ) : (s.prod t).card = s.card * t.card := by
  sorry

/-! ## `Finset` 與 `Set` 的轉換 -/

example (s : Finset ℕ) : (s : Set ℕ) = {x | x ∈ s} := by
  ext x
  simp

example : ((Finset.range 3 : Finset ℕ) : Set ℕ) = {0, 1, 2} := by
  ext x
  simp [Finset.mem_range]

/-! ## `decide` 與可判定的有限結構 -/

example : ({1, 2, 3} : Finset ℕ) ≠ ({1, 2} : Finset ℕ) := by decide

example : (Finset.range 10).card = 10 := by decide

/-! ## 區間與 `univ` -/

example : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by
  ext x
  simp [Finset.mem_Icc]

example : (Finset.univ : Finset Fin 3).card = 3 := by decide

/-! ## `Finset.max'` / `Finset.min'` -/

example : (Finset.range 5).max' = some 4 := by decide

example (s : Finset ℕ) (h : s.Nonempty) : s.max' ∈ s := Finset.max'_mem s h

/-! ## `attach`：把元素重新標記 -/

example (s : Finset ℕ) : (s.attach.sum) = s.sum := by
  simp [Finset.sum_attach]

/-! ## `Finset.filter` -/

example (s : Finset ℕ) (a : ℕ) (h : a ∈ s) (h2 : 3 ≤ a) : a ∈ s.filter (fun x => 3 ≤ x) := by
  simp [h, h2]

/-! ## `Finset.biUnion` -/

example (s : Finset (Finset ℕ)) : s.biUnion id = s.biUnion id := rfl
