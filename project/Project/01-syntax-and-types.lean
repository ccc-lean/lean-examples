import Mathlib

set_option linter.style.header false

/-!
# 01 - Lean 的語法與型別系統

本檔示範 Lean 裡「型別導論」的基礎觀念：

* 每一個項（term）都有型別，`#check` 可以印出來。
* 內建型別：`Nat` `Int` `Rat` `Real` `Complex` `Bool` `String` `List` `Prod` `Sum`。
* `structure` 定義記錄，`inductive` 定義代數資料型。
* 依賴型別（dependent types）：型別本身可以依賴值。
-/

/-! ## 內建數字型別 -/

#check (0 : ℕ)        -- 自然數
#check (0 : ℤ)        -- 整數
#check (0 : ℚ)        -- 有理數
#check (0 : ℝ)        -- 實數
#check (0 : ℂ)        -- 複數
#check true           -- Bool
#check "hi"           -- String

-- 數字之間的提升（coercion）是自動的
example : ℕ := (0 : ℕ)
example : ℤ := (0 : ℕ)
example : ℚ := (0 : ℤ)
example : ℝ := (0 : ℚ)

-- 但反過來不行：`ℕ` 不能自動變成 `ℤ`
-- example : ℕ := (0 : ℤ)  -- 會報錯：type mismatch

/-! ## 函式：Lean 的函式是「接受一個值，回傳一個值」 -/

#check fun (n : ℕ) => n + 1
#check fun (n : ℕ) (m : ℕ) => n + m
#check Nat.succ

-- 具名函式與 `where` / 樣式匹配
def double (n : ℕ) : ℕ := 2 * n

def greet (name : String) : String :=
  "Hello, " ++ name ++ "!"

#eval double 21     -- 42
#eval greet "Lean"  -- Hello, Lean!

/-! ## `let` 與 `match`：程式流程在 term 裡 -/

-- `let` 綁定中間結果
def hypotenuseSquared (a b : ℝ) : ℝ :=
  let c2 := a ^ 2 + b ^ 2
  c2

example (x : ℕ) : ℕ :=
  let y := x + 1
  let z := y * 2
  z

-- `match` 對 `inductive` 型別做分支
def describe : Nat → String
  | 0 => "zero"
  | 1 => "one"
  | _ => "many"

#eval describe 0
#eval describe 7

/-! ## `structure`：記錄型別 -/

/-- 一個有名字與分數的結構 -/
structure Person where
  name : String
  age  : ℕ
  deriving DecidableEq, Repr

def bob : Person := { name := "Bob", age := 30 }

#eval bob.name            -- "Bob"
#eval bob.age             -- 30
#eval { bob with age := 31 }   -- 記錄更新語法

example : bob.age = 30 := rfl
example : bob = { name := "Bob", age := 30 } := rfl

/-- 依賴型別：`width` 的型別依賴 `kind` 的值 -/
inductive Shape where
  | circle (r : ℝ)
  | rect (w h : ℝ)

def Shape.area : Shape → ℝ
  | .circle r => 3 * r * r
  | .rect w h => w * h

#eval Shape.area (.rect 3 4)   -- 12

/-- 依賴型別的經典例子：長度為 `n` 的向量 -/
def Vec (α : Type) (n : ℕ) : Type := Fin n → α

#check Vec ℝ 3   -- Fin 3 → ℝ

/-! ## 關鍵觀念：型別是「集合」，定理是「元素的型別」 -/

-- 一個命題 `P` 就是 `Prop` 的一個元素
#check (2 + 2 = 4 : Prop)
#check @Eq          -- Eq.{u} : α → α → Prop
#check @Iff         -- Iff : Prop → Prop → Prop
#check @And         -- And : Prop → Prop → Prop
