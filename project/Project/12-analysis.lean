import Mathlib

set_option linter.style.header false

/-!
# 12 - 分析：極限、連續、介值定理

「極限」在 Lean 裡用濾（filter）語言表達：

```
Tendsto f l L : 對 l 的每個 neighborhood U，f ⁻¹' U 在 l 中是 eventually 的
```
-/

#check Filter.Tendsto
#check tendsto_nhds
#check tendsto_id
#check tendsto_const_nhds
#check Continuous.tendsto
#check Monotone
#check MonotoneOn
#check IsComplete
#check CauchySeq

/-! ## 極限的基本形狀 -/

/-- 恆等函式的極限是它自己。 -/
example (l : Filter ℝ) : Tendsto id l l := tendsto_id

/-- 常數函數的極限是那個常數。 -/
example (a : ℝ) : Tendsto (fun _ : ℝ => a) (𝓝 a) (𝓝 a) := tendsto_const_nhds

/-! ## 連續性與極限 -/

/--
連續性可以說是「在每一點都可以交換極限與取值」。
-/
example (a : ℝ) : Tendsto (fun x : ℝ => x + 1) (𝓝 a) (𝓝 (a + 1)) := by
  fun_prop

example (a : ℝ) : Tendsto (fun x : ℝ => 2 * x) (𝓝 a) (𝓝 (2 * a)) := by
  fun_prop

/-! ## 單調性 -/

example : Monotone (fun n : ℕ => n * 2) := by
  intro a b h
  omega

example : MonotoneOn (fun x : ℝ => x ^ 2) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  nlinarith [sq_nonneg (x + y), mul_self_le_mul_self hxy hx.2 hy.2]

/-! ## 中值定理 / 介值定理 -/

#check intermediate_value_Icc

/--
**介值定理**：連續函數在區間上會取到端點值之間的每個值。
-/
theorem intermediate_value {a b v : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (h1 : f a ≤ v) (h2 : v ≤ f b) :
    v ∈ f '' Set.Icc a b :=
  intermediate_value_Icc hab hf h1 h2

/-! ## 極值定理（緊緻性 + 連續性） -/

/--
連續函數在緊密集上取得最小值。
-/
theorem extreme_value_min (s : Set ℝ) (hs : IsCompact s) (hne : s.Nonempty)
    (f : ℝ → ℝ) (hf : ContinuousOn f s) : ∃ x ∈ s, IsMinOn f s x :=
  hs.exists_isMinOn hne hf

/-! ## 完备性：Cauchy 序列與極限 -/

example (K : Type) [CompleteSpace K] : IsComplete (Set.univ : Set K) :=
  isComplete_univ

/-! ## `Filter.Eventually`：最終性 -/

example (l : Filter ℝ) (f : ℝ → ℝ) (h : Tendsto f l (𝓝 0)) : Tendsto f l (𝓝 0) := h
