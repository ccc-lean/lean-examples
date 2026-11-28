-- 具名定理，之後可以被引用
theorem onePlusOne : 1 + 1 = 2 := rfl

-- #check 顯示項的型別（像 Rust 中看 signature）
#check onePlusOne      -- onePlusOne : 1 + 1 = 2
#check Nat.add_comm    -- Nat.add_comm (n k : ℕ) : n + k = k + n
#check fun (n : Nat) => n + 1   -- fun n => n + 1 : ℕ → ℕ

-- #eval 執行純運算（相當於 Rust 的 println! 除錯）
#eval 2 ^ 10           -- 1024
#eval "hello".length   -- 5
