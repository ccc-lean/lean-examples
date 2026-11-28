import Mathlib

set_option linter.style.header false

/-!
# 06 - 集合論

在 Lean 裡「集合」就是一個 `α → Prop` 的函式：

```
Set α := α → Prop
```

`a ∈ s` 就是 `s a`。這個定義非常「型別安全」：集合只能是同型別的元素所成的。
-/

#check Set
#check Set.Subset
#check Set.ext

/-- 用集合建構子定義集合。 -/
def evens : Set ℕ := {n | n % 2 = 0}

def multiplesOfThree : Set ℕ := {n | ∃ k, n = 3 * k}

/-! ## 集合的運算 -/

#check Set.univ
#check Set.insert
#check Set.singleton
#check Set.union
#check Set.inter
#check Set.compl
#check Set.diff
#check Set.powerset
#check Set.image
#check Set.preimage

example (s : Set ℕ) : s ∩ s = s := by
  ext x
  simp

example (s t : Set ℕ) : s ∩ t ⊆ s := by
  intro x hx
  exact hx.1

/-! ## `ext`：集合的外延性 tactic -/

/--
要證明兩個集合相等，就要證明它們的元素一樣。
`ext` 會自動把目標變成 `∀ x, x ∈ s ↔ x ∈ t`。
-/
theorem evens_eq (n : ℕ) : n ∈ evens ↔ n % 2 = 0 := by
  rfl

theorem evens_inter_evens (n : ℕ) : n ∈ evens ∩ evens ↔ n % 2 = 0 := by
  simp [evens]

/-! ## 元素與子集 -/

example (a : ℕ) : a ∈ Set.singleton a := by
  simp [Set.singleton]

example (s : Set ℕ) (a : ℕ) (h : a ∈ s) : a ∈ s ∪ Set.singleton a := by
  simp [h]

example (s t : Set ℕ) (h : s ⊆ t) (a : ℕ) (ha : a ∈ s) : a ∈ t := h ha

/-! ## `Set.image` / `Set.preimage` -/

example (s : Set ℕ) (f : ℕ → ℕ) : s.image f = {y | ∃ x ∈ s, f x = y} := by
  ext y
  simp

/-! ## 集合上的量詞 -/

example (s : Set ℕ) (P : ℕ → Prop) : (∀ n, n ∈ s → P n) → ∀ n, n ∈ s → P n := by
  intro h
  exact h

/-! ## `SetLike`：把集合論寫成抽象的介面 -/

#check SetLike
#check SetLike.coe

/--
`SetLike A B` 是「一類由 `A` 的元素組成、嵌在 `B` 裡的集合」的抽象介面。
`Finset` 與 `Set` 都是它的實例。
-/
example (s : Finset ℕ) : s ∈ Set.powerset (s : Set ℕ) := by
  simp

/-! ## 冪集 -/

example (s : Set ℕ) (t : Set ℕ) (h : t ⊆ s) : t ∈ Set.powerset s := by
  exact h

/-! ## 集合的交集/聯集與分配律 -/

example (s t u : Set ℕ) : (s ∩ t) ∪ u = (s ∪ u) ∩ (t ∪ u) := by
  ext x
  simp [or_and_right, and_or_left]

/-! ## `Set.Nonempty`：集合非空 -/

#check Set.nonempty_def

example : (Set.univ : Set ℕ).Nonempty := by
  exact ⟨0, Set.mem_univ _⟩

/-! ## 有限集合：先轉成 `Finset` 再談 `card` -/

example : ((Finset.range 3 : Finset ℕ) : Set ℕ) = {0, 1, 2} := by
  ext x
  simp [Finset.mem_range]

/-! ## 冪集與笛卡兒積 -/

#check Set.prod

example (s t : Set ℕ) : s.prod t = {p | p.1 ∈ s ∧ p.2 ∈ t} := by
  ext p
  rfl
