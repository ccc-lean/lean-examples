import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

theorem pythagorean_trig (A B a b c : ℝ)
    (h_ang : A + B = π / 2)
    (ha : a = c * sin A)
    (hb : b = c * sin B) :
    a ^ 2 + b ^ 2 = c ^ 2 := by
  have hB : B = π / 2 - A := by linarith
  have h_sin_cos : sin B = cos A := by
    rw [hB, sin_pi_div_two_sub]
  have h_sq : (sin A) ^ 2 + (cos A) ^ 2 = 1 := sin_sq_add_cos_sq A
  rw [ha, hb, h_sin_cos]
  calc
    (c * sin A) ^ 2 + (c * cos A) ^ 2
        = c ^ 2 * ((sin A) ^ 2 + (cos A) ^ 2) := by ring
    _ = c ^ 2 * 1 := by rw [h_sq]
    _ = c ^ 2 := by ring
