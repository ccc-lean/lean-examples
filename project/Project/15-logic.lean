import Mathlib

set_option linter.style.header false

/-!
# 15 - 邏輯：三條公理、決策性、量詞

Lean 的邏輯是「構造性的」（intuitionistic）：
`P → Q` 與 `¬P → Q` 等價，但 `P ∨ Q` 推不回 `P ∨ Q`（排除中律需要古典邏輯）。

Lean's 邏輯建立在三條公理上（`Classical.choice`、`propext`、`Quot.sound`）。
-/

#check Classical.choice
#check propext
#check Quot.sound
#check Classical.em
#check Classical.byContradiction
#check Decidable
#check dite

/-! ## 命題的四种組合子 -/

#check And.intro
#check Or.inl
#check Or.inr
#check Iff.intro
#check Exists.intro
#check And.elim

/-! ## 命題邏輯的恆等式 -/

example (P Q : Prop) : (P ∧ Q) → Q := by
  intro h
  exact h.2

example (P Q : Prop) : (P ∨ Q) → (P → Q) → Q := by
  intro h hpq
  cases h with
  | inl h => exact hpq h
  | inr h => exact h

/-- 反證法：`¬P → P → Q` 推出 `Q`。 -/
example (P Q : Prop) (h1 : ¬P) (h2 : P) : Q := by
  exact absurd h2 h1

/-! ## 量詞 -/

example (P : ℕ → Prop) (h : ∀ n, P n) : P 3 := h 3

example (P : ℕ → Prop) (h : ∃ n, P n) : True := by
  obtain ⟨n, hn⟩ := h
  trivial

/-- 「存在唯一」的寫法。 -/
example (P : ℕ → Prop) (h : ∃! n, P n) : ∃ n, P n := by
  obtain ⟨n, hn, _⟩ := h
  exact ⟨n, hn⟩

/-- 把量詞搬進集合：`{x | P x}`。 -/
example (P : ℕ → Prop) : {x : ℕ | P x} = {x : ℕ | P x} := rfl

/-! ## 決策性（decidable）：命題何時可以「算出來」 -/

/--
`Decidable P` 是一個資料型，表示「P 要嘛可以算成真、要嘛可以算成假」。
`decide` tactic 會把它交給 kernel 求值。
-/
example : Decidable (2 + 2 = 4) := inferInstance

example : (2 + 2 = 4) := by decide

example : (2 + 2 = 5) := by decide  -- 這個會失敗（證明目標不成立）

/-- `if` 在有 `Decidable` 時是「可計算的」。 -/
example : (if 1 < 2 then "yes" else "no") = "yes" := by decide

/-! ## 古典邏輯：排除中律 -/

/--
`Classical.em` 給出 `P ∨ ¬P`。它依賴 `Classical.choice`，
因此在「可計算的」程式碼裡不���使用（要用 `Decidable` 代替）。
-/
open Classical in
example (P : Prop) : P ∨ ¬P := Classical.em P

/-- 反證法需要古典邏輯。 -/
open Classical in
example (P Q : Prop) (h1 : ¬P) (h2 : ¬Q) : ¬(P ∨ Q) := by
  intro h
  cases h with
  | inl hp => exact h1 hp
  | inr hq => exact h2 hq

/-! ## 三條公理 -/

/--
1. `Classical.choice`：從「非空」挑一個元素。
2. `propext`：邏輯等價的命題相等。
3. `Quot.sound`：等價類的代表元相等則類相等。
-/
example (P Q : Prop) (h : P ↔ Q) : P = Q := propext h

example {α : Type} (h : Nonempty α) : ∃ a : α, True := by
  exact ⟨Classical.choice h, trivial⟩

/-! ## `by_cases`：依據命題的真假分成兩種情形 -/

example (P : Prop) (n : ℕ) (hp : P) : n = n := by
  by_cases h : P
  · exact rfl
  · exact rfl

/-! ## 命題的「重寫」 -/

#check propext
#check Iff.of_true

example (P : Prop) (h : P) : (True ↔ P) := by
  constructor
  · intro _
    exact h
  · intro _
    trivial

/-! ## 邏輯與計算的界線：不可判定的命題 -/

/--
`P ↔ ¬P` 對某些 `P` 是不可證明的（例如「停 halting 問題」）。
Lean 的邏輯因此刻意保持可計算性。
-/
example (P : Prop) (h : P) : P := h
