import Mathlib

set_option linter.style.header false

/-!
# 08 - 函式與關係

本章示範：
* `Function.Injective` / `Surjective` / `Bijective` / `LeftInverse` / `RightInverse`
* `Relation` 與 `Relation.ReflTransGen`（遞迴關係的閉包）
* `Setoid` / `Equivalence`（等價關係）
* 單調性 `Monotone`
-/

#check Function.Injective
#check Function.Surjective
#check Function.Bijective
#check Function.LeftInverse
#check Function.RightInverse
#check Function.invFun

/-! ## 單射與滿射 -/

theorem inj_add (a b c : ℕ) (h : a + c = b + c) : a = b := by
  omega

theorem surj_succ (n : ℕ) : ∃ m, m + 1 = n + 1 := ⟨n, rfl⟩

/-- 對一切輸入都成立的等式，會讓函式相等（`funext`）。 -/
theorem funext_demo (f g : ℕ → ℕ) (h : ∀ n, f n = g n) : f = g := by
  funext n
  exact h n

/-! ## `Function.invFun`：雙射的逆函式 -/

example (f : ℕ → ℕ) (hf : Function.Bijective f) : Function.LeftInverse f.invFun hf.surjective := by
  intro n
  exact hf.left_inv n

/-! ## `Relation`：型別化的二元關係 -/

#check Relation
#check Relation.ReflTransGen
#check Relation.ReflTransGen.head
#check Relation.ReflTransGen.tail

/--
`Relation.ReflTransGen r a b` 表示「從 a 經過有限步 r 走到 b」。
這是「歸納」的另一種應用：把「可達性」定義成歸納生成的關係。
-/
theorem rtf_trans {α : Type} {r : α → α → Prop} {a b c : α}
    (hab : Relation.ReflTransGen r a b) (hbc : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c :=
  Relation.ReflTransGen.trans hab hbc

/-- 恆等關係的閉包就是相等。 -/
theorem rtf_refl_eq {α : Type} (a : α) : Relation.ReflTransGen (fun x y : α => x = y) a a := by
  exact Relation.ReflTransGen.refl

/-! ## `Setoid` / `Equivalence`：等價關係 -/

#check Setoid
#check Equivalence
#check Setoid.isEqv

example : Setoid ℕ (fun a b => a = b) := ⟨fun a b => by omega⟩

/-! ## 單調性 -/

#check Monotone
#check MonotoneOn
#check monotone_nat_add

example : Monotone (fun n : ℕ => n + 1) := by
  intro a b h
  omega

/-! ## 函式的合成與外延 -/

theorem comp_apply (f g : ℕ → ℕ) (n : ℕ) : (f ∘ g) n = f (g n) := rfl

/-! ## 用 `funext` 證明函式的代數恆等式 -/

theorem add_one_twice (n : ℕ) : (n + 1) + 1 = n + 2 := by
  omega
