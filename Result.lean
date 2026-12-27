import Conditional397903
import GoldbachOpenAI

namespace OMA.S_oeis_a397903

theorem main : ∀ p : ℕ, p.Prime → 23 < p →
    ∃ s : Finset ℕ, (s.card = 2 ∨ s.card = 3) ∧ s.sum id = p ∧
      ∀ q ∈ s, RecursivePrime q := by
  exact A397903.ofRH GoldbachOpenAI.rh GoldbachOpenAI.grh

#print axioms GoldbachOpenAI.rh
#print axioms GoldbachOpenAI.grh
#print axioms OMA.S_oeis_a397903.main
#check OMA.S_oeis_a397903.main

end OMA.S_oeis_a397903
