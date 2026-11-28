import Mathlib

set_option linter.style.header false

/-!
# 02 - Term mode：用「項」寫證明

Lean 有兩種證明風格：

* **term mode**：證明就是一個普通運算式，`theorem foo : P := proofTerm`
* **tactic mode**：`theorem foo : P := by tactic1 tactic2 ...`

term mode 的好處是每一步都精確可控，也更容易看出「證明其實就是資料」。
-/

/-! ## `Eq` 的基本組合子 -/

#check Eq.refl     -- Eq.refl : ∀ {α} (a : α), a = a
#check Eq.trans    -- Eq.trans : a = b → b = c → a = c
#check Eq.symm     -- Eq.symm : a = b → b = a
#check congrArg    -- congrArg : (f : α → β) → a₁ = a₂ → f a₁ = f a₂
#check congr       -- congr : a₁ = a₂ → b₁ = b₂ → f a₁ b₁ = f a₂ b₂

-- `rfl` 就是 `Eq.refl`
theorem two_plus_two : 2 + 2 = 4 := rfl

-- 手動組合
theorem nat_add_zero_demo (n : ℕ) : n + 0 = n := by
  rw [Nat.add_zero]

-- `congrArg`：把等式套到函式上
theorem double_is_twice (n : ℕ) : 2 * n = n + n := by
  rw [Nat.two_mul]

/-! ## 證明本身可以拿來當引數 -/

theorem four_is_four : (2 : ℕ) + 2 = 4 := two_plus_two

-- 「證明的無關性」(proof irrelevance)：同一個命題的所有證明彼此相等
example (h1 h2 : 2 + 2 = 4) : h1 = h2 := Subsingleton.elim _ _

/-! ## 蘊含式：`→` 是函式的型別 -/

/--
`P → Q` 就是函式型別 `P → Q`，所以「證明蘊含」就是「構造一個函式」。
-/
theorem two_is_even_of_two_is_two (h : 2 + 2 = 4) : 2 + 2 = 4 := h

-- term mode 裡可以用 lambda 來證明蘊含
theorem imp_id : ∀ (P : Prop), P → P := fun _ P => P

-- `intro`/`exact` 是 tactic 版的 lambda
theorem imp_id' : ∀ (P : Prop), P → P := by
  intro _ P
  exact P

/-! ## `Iff`：當且僅當 -/

#check Iff.intro
#check Iff.mp   -- P → (P ↔ Q) → Q   （取「必要性」）
#check Iff.mpr   -- P → (Q ↔ P) → Q   （取「充分性」）

theorem iff_refl (P : Prop) : P ↔ P := Iff.intro (fun h => h) (fun h => h)

theorem not_iff_not_of_iff {P Q : Prop} (h : P ↔ Q) : ¬P ↔ ¬Q :=
  Iff.intro
    (fun hn => fun hq => hn (h.mpr hq))
    (fun hn => fun hp => hn (h.mp hp))

/-! ## 合取與析取 -/

#check And.intro
#check Or.inl
#check Or.inr
#check Exists.intro

theorem and_comm_demo (P Q : Prop) (h : P ∧ Q) : Q ∧ P := And.intro h.2 h.1

theorem or_intro_left (P Q : Prop) (h : P) : P ∨ Q := Or.inl h

/-! ## 依賴匹配：對證明做 `match` -/

/--
在 term mode 中，`cases` 對應的是 `match` + 依賴消去。
這個例子把一個「存在」的證明拆開來用。
-/
theorem exists_swap {α : Type} {p : α → Prop} (h : ∃ x, p x) : ∃ x, p x := by
  exact h

-- 用 `match` 手工做「取出存在」的運算
theorem exists_extract {α : Type} {p : α → Prop} (h : ∃ x, p x) : True := by
  match h with
  | ⟨x, hx⟩ => trivial

/-! ## 泛型引理（polymorphism）：`{α}` 是隱式引數 -/

theorem identity_id {α : Type} (a : α) : a = a := rfl

-- 呼叫時 Lean 會自動推斷 α
#check identity_id 5
#check identity_id "s"

/-! ## 函式外延性 `funext` -/

theorem congr_fun_demo {f g : ℕ → ℕ} (h : ∀ n, f n = g n) : f = g := by
  funext n
  exact h n

-- 證明兩個函式相等，就是證明它們對每個輸入都相等
theorem add_one_comm (a b : ℕ) : a + (b + 1) = a + b + 1 := by
  rw [Nat.add_assoc]

/-! ## `propext`：命題的外延性 -/

theorem propext_demo (P Q : Prop) (h : P ↔ Q) : P = Q := by
  exact propext h

/-! ## 決策性 (decidability)：可計算的命題 -/

#check decide
#check Decidable.em

-- 這個命題是可決定的，所以可以用 `decide` 直接算
example : (2 : ℕ) + 2 = 4 := by decide

-- 有些命題需要 `Classical`（不可判定的情況）
open Classical in
theorem classical_demo : ∀ (P : Prop), P ∨ ¬P := by
  exact fun P => Classical.em P
