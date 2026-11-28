import Mathlib

set_option linter.style.header false

/-!
# 14 - 資料結構：`List`、`Array`、`HashMap`

本章示範 Lean 的資料結構與「可計算的證明」：
很多關於資料結構的命題可以直接用 `decide` 驗證。
-/

#check List
#check List.append
#check List.map
#check List.sum
#check List.length
#check Array
#check Std.HashMap

/-! ## `List`：連結串列 -/

example : ([1, 2, 3] : List ℕ).length = 3 := by decide
example : ([1, 2] : List ℕ).append [3] = [1, 2, 3] := by decide
example : (([1, 2, 3] : List ℕ).map (fun n => n * 2)).sum = 12 := by decide

theorem length_append (α : Type) (l₁ l₂ : List α) :
    (l₁ ++ l₂).length = l₁.length + l₂.length := by
  simp

theorem mem_append {α : Type} (a : α) (l₁ l₂ : List α) :
    a ∈ l₁ ++ l₂ ↔ a ∈ l₁ ∨ a ∈ l₂ := by
  simp

/-! ## 排序 -/

#check List.mergeSort
#check List.insertionSort

example : ([3, 1, 2] : List ℕ).mergeSort = [1, 2, 3] := by decide

/-- `mergeSort` 是排序好的（用 `List.Pairwise` 表達）。 -/
example : ([3, 1, 2] : List ℕ).mergeSort.Pairwise (· ≤ ·) := by
  simp [List.mergeSort]

/-! ## `List.foldl`：累積 -/

#check List.foldl

example : ([1, 2, 3, 4] : List ℕ).foldl (· + ·) 0 = 10 := by decide

/-- 這是一個「演算法正確性」的證明：用歸納法說明 `foldl` 的效果。 -/
theorem foldl_add_comm (l : List ℕ) :
    l.foldl (· + ·) 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.foldl, ih, Nat.add_assoc]

/-! ## `Array`：可變陣列 -/

#eval ([1, 2, 3] : Array ℕ).size
#eval ([1, 2, 3] : Array ℕ).push 4 |>.size

example : (([1, 2, 3] : Array ℕ).size) = 3 := by decide

/-! ## `Std.HashMap`：雜湊表 -/

#check Std.HashMap
#check Std.HashMap.size
#check Std.HashMap.get?

example : (Std.HashMap.emptyWithCapacity (α := ℕ) (β := ℕ)).size = 0 := by decide

/-! ## `Option` 與 `Except`：容錯 -/

#check Option
#check Option.getD
#check Except

example : (none : Option ℕ).getD 0 = 0 := rfl
example : (some 3 : Option ℕ).getD 0 = 3 := rfl

/-! ## `List` 上的搜尋 -/

/-- 手寫的線性搜尋，並證明它找到的結果是對的。 -/
def findFirst (p : ℕ → Bool) : List ℕ → Option ℕ
  | [] => none
  | a :: t => if p a then some a else findFirst p t

example : findFirst (fun n => n > 2) [1, 2, 3, 4] = some 3 := by decide

/-- 若找到的值存在，它確實滿足條件。 -/
theorem findFirst_spec (p : ℕ → Bool) (l : List ℕ) (a : ℕ) (h : findFirst p l = some a) :
    p a = true := by
  induction l with
  | nil => simp [findFirst] at h
  | cons b t ih =>
      simp only [findFirst] at h
      split at h
      · exact h
      · exact ih h

/-! ## `Finset` 與 `List` 的互轉 -/

example : ((Finset.range 5 : Finset ℕ)).toList.length = 5 := by decide
