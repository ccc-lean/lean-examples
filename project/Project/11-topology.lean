import Mathlib

set_option linter.style.header false

/-!
# 11 - 拓撲學：開集、閉集、連續、緊密

拓撲學的資料是「開集」；連續性則是「逆像開集仍是開集」。
-/

#check TopologicalSpace
#check IsOpen
#check IsClosed
#check Continuous
#check ContinuousAt
#check ContinuousOn
#check MetricSpace
#check IsCompact
#check Dense
#check closure
#check interior

/-! ## 開集與閉集的基本性質 -/

example : IsOpen (Set.univ : Set ℝ) := isOpen_univ
example : IsClosed (Set.univ : Set ℝ) := isClosed_univ
example : IsOpen ((0 : ℝ)..(1 : ℝ)) := isOpen_Ioo
example : IsClosed (Set.Icc (0 : ℝ) 1) := isClosed_Icc

example (s t : Set ℝ) (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∪ t) := hs.union ht
example (s t : Set ℝ) (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∩ t) := hs.inter ht

/-! ## 度量空間：球與開球 -/

example : IsOpen (Metric.ball 0 1 : Set ℝ) := Metric.isOpen_ball

example (x : ℝ) : x ∈ Metric.ball x 1 := by
  rw [Metric.mem_ball]
  simp

/-! ## 連續性 -/

/--
`fun_prop` 是 Mathlib 新的「函式性質」tactic：它會把 `Continuous f` 拆解成
`ContinuousAt` 並用子目標的連續性組合起來。
-/
example : Continuous (fun x : ℝ => x + 1) := by
  fun_prop

example (a : ℝ) : ContinuousAt (fun x : ℝ => 2 * x) a := by
  fun_prop

example : Continuous (fun x : ℝ => x ^ 2) := by
  fun_prop

/-- 連續函式的合成仍然連續。 -/
example : Continuous (fun x : ℝ => (x + 1) ^ 2) := by
  fun_prop

/-! ## 閉包與內部 -/

example (s : Set ℝ) : closure (closure s) = closure s := closure_closure

example (s : Set ℝ) : interior s ⊆ s := by
  intro x hx
  exact interior_subset hx

/-! ## 稠密（dense）：每個開集都與它相交 -/

example : Dense (Set.univ : Set ℝ) := by
  intro x
  simp [closure_univ]  -- univ 的閉包就是 univ

/-! ## 緊密性（compactness）：有界閉集 -/

#check IsCompact.image_of_continuousOn

/--
極值定理：連續函數在緊密集上會取得最大值。
-/
theorem extreme_value (s : Set ℝ) (hs : IsCompact s) (hne : s.Nonempty)
    (f : ℝ → ℝ) (hf : ContinuousOn f s) : ∃ x ∈ s, IsMaxOn f s x :=
  hs.exists_isMaxOn hne hf
