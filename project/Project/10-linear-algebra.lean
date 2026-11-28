import Mathlib

set_option linter.style.header false

/-!
# 10 - 線性代數：模、線性映射、矩陣

Lean 用 `Module R M` 表示「向量空間」：`M` 是 `R` 上的模。
`LinearMap` 是保持線性結構的映射，`LinearEquiv` 是可逆的線性映射。
-/

#check Module
#check LinearMap
#check LinearEquiv
#check Matrix
#check Pi.single

/-! ## `LinearMap` 的基本引理 -/

#check LinearMap.map_add
#check LinearMap.map_smul
#check LinearMap.ker
#check LinearMap.range

/-- 一個具體的線性映射：ℝ² → ℝ。 -/
def sumCoord : LinearMap ℝ (ℝ × ℝ) ℝ :=
  LinearMap.mk (fun v => v.1 + v.2) (by intro a b; simp) (by intro c v; simp)

example (v w : ℝ × ℝ) : sumCoord (v + w) = sumCoord v + sumCoord w := by
  simp [sumCoord]

example (c : ℝ) (v : ℝ × ℝ) : sumCoord (c • v) = c * sumCoord v := by
  simp [sumCoord]

/-! ## `Pi.single`：把一個座標「打開」 -/

example (i j : Fin 2) (h : i ≠ j) (x : ℝ) : Pi.single i x j = 0 := by
  simp [Pi.single_apply, h]

/-! ## 核與像 -/

example (v : ℝ × ℝ) (h : sumCoord v = 0) : sumCoord v = 0 := h

example : (sumCoord.ker : Set (ℝ × ℝ)) = {(x, y) | x + y = 0} := by
  ext v
  simp [sumCoord]

/-! ## `LinearEquiv`：可逆的線性映射 -/

example (M : Type) [AddCommMonoid M] [Module ℝ M] : LinearEquiv ℝ M M := LinearEquiv.refl _

example (e : LinearEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) : (e.symm ∘ e) = LinearEquiv.refl _ := by
  ext v
  rfl

/-! ## 矩陣 -/

#check Matrix.mul_apply
#check Matrix.one_apply

/-- 2×2 矩陣可以用 `!!` 記號建構。 -/
def m : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 2], ![3, 4]]

#eval m 0 1

example : m 0 1 = 2 := rfl

/-- 矩陣乘向量：`(A *ᵥ v) i = ∑ j, A i j * v j`。 -/
example : Matrix.mulVec m (1, 0) = (1, 3) := by
  simp [Matrix.mulVec, m]

/-! ## `Module.Basis`：基底 -/

#check Module.Basis

/--
基底是「模的每個元素都能唯一地寫成有限線性組合」的結構。
`Basis` 型別把「線性獨立」與「生成」打包在一起。
-/
example (M : Type) [AddCommMonoid M] [Module ℝ M] (b : Module.Basis ℝ M (Fin 1 → M)) :
    Module.Basis ℝ M (Fin 1 → M) := b

/-! ## 線性映射的合成 -/

example (f g : ℝ → ℝ) (h : ∀ x, f x = g x) : (f ∘ g) = (g ∘ f) := by
  funext x
  rw [h]
