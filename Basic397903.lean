import Mathlib.Data.Nat.Prime.Basic

namespace A397903

def Allowed (q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23

def Triple (n : ℕ) : Prop :=
  ∃ a b c : ℕ, Allowed a ∧ Allowed b ∧ Allowed c ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b+c=n

def Coverage (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b → n % 2 = 0 →
    ∃ p q : ℕ, Allowed p ∧ Allowed q ∧ p ≠ q ∧ p+q=n

theorem Coverage.join {a b c : ℕ} (h : Coverage a b) (h' : Coverage b c) : Coverage a c := by
  intro n ha hc he
  by_cases hnb : n < b
  · exact h n ha hnb he
  · exact h' n (by omega) hc he

end A397903
