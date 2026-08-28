import Mathlib.Tactic

example (n : ℕ) : 0 < n + 1 := by
  positivity
