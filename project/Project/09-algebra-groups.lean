import Mathlib

set_option linter.style.header false

/-!
# 09 - 代數：群、子群、同態

Lean 的代數是「型別類別（type class）」：把結構（群、環、模）寫成類別，
於是所有定理都以「對任意群都成立」的方式被證明一次。
-/

#check Monoid
#check Group
#check CommGroup
#check AddCommGroup
#check MonoidHom
#check Subgroup

/-! ## 群的基本定律 -/

example {G : Type} [Group G] (a b : G) : a * b * a⁻¹ = b := by
  group

example {G : Type} [CommGroup G] (a b : G) : a * b = b * a := by
  simp [mul_comm]

example {G : Type} [Group G] (a : G) : a * a⁻¹ = 1 := by
  simp

/-! ## `MonoidHom`：保持乘法結構的映射 -/

#check MonoidHom.map_mul
#check MonoidHom.map_one
#check MonoidHom.coe_mk

/-- 把自然數加法群映到整數加法群。 -/
def natToInt : MonoidHom ℕ ℤ := MonoidHom.mk (fun n => (n : ℤ)) (by intro a b; simp)

example (n : ℕ) : natToInt n = (n : ℤ) := rfl

example (a b : ℕ) : natToInt (a + b) = natToInt a + natToInt b := by
  simp [natToInt]

/-! ## `ZMod`：模 n 的整數環 -/

#check ZMod
#check ZMod.natCast_self
#check ZMod.val_eq_zero

example (n : ℕ) : (n : ZMod n) = 0 := by
  exact ZMod.natCast_self n

example (n : ℕ) (h : 1 < n) : (1 : ZMod n) ≠ 0 := by
  intro hz
  have := ZMod.val_eq_zero.mp hz
  simp at this

/-! ## `Subgroup`：子群 -/

/--
`Subgroup G` 是一個群 `G` 的子群，本身也是群。
-/
example (G : Type) [Group G] : Subgroup G := Subgroup.univ

example (G : Type) [Group G] (s : Subgroup G) : s ∈ s := by
  exact s.property

/-! ## 冪與逆的互動 -/

example {G : Type} [Group G] (a : G) (n : ℕ) : a ^ (n + 1) = a ^ n * a := by
  rw [pow_succ]

example {G : Type} [Group G] (a : G) : a⁻¹ * a = 1 := by
  simp

/-! ## 交換律與結合律是「類別的成員」 -/

/--
`CommGroup` 的作用是：所有定理只假設「乘法可交換」，
因此可以直接用 `simp` 的 `[mul_comm]` 化簡。
-/
example {G : Type} [CommGroup G] (a b c : G) : (a * b) * c = a * (b * c) := by
  simp [mul_assoc]

/-! ## `Nat.gcd` 與 `Nat.Coprime` 的群/環觀點 -/

#check Nat.gcd
#check Nat.Coprime

example : Nat.gcd 12 18 = 6 := by decide

example : Nat.Coprime 3 4 := by
  exact ⟨by decide⟩
