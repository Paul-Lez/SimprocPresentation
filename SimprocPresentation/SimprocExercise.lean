import Mathlib

def revRange : Nat → List Nat
  | 0     => []
  | n + 1 => n :: revRange n

/-
example : revRange 0 = [] := by simp [???]
example : revRange 2 = [1, 0] := by simp [???]
example : revRange 5 = [4, 3, 2, 1, 0] := by simp [???]
-/
