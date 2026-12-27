import Statement397903
import Basic397903

/- The reduction to primes outside {11,13,23} follows the idea of
   jh005479-sudo in oeis-a397903.R1 (open-math-agents PR 163299).
   Here only the forward construction is needed. -/

namespace A397903
open OMA.S_oeis_a397903

private theorem smallAllowed {p : ℕ} (hp : Allowed p) (h : p ≤ 23) : RecursivePrime p := by
  have h5 : RecursivePrime 5 := by
    refine .ofSum {2,3} (by decide) (by decide) (by decide) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro q (rfl|rfl)
    · exact .two
    · exact .three
  have h7 : RecursivePrime 7 := by
    refine .ofSum {2,5} (by decide) (by decide) (by decide) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro q (rfl|rfl)
    · exact .two
    · exact h5
  have h17 : RecursivePrime 17 := by
    refine .ofSum {2,3,5,7} (by decide) (by decide) (by decide) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact .two
    · exact .three
    · exact h5
    · exact h7
  have h19 : RecursivePrime 19 := by
    refine .ofSum {2,17} (by decide) (by decide) (by decide) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro q (rfl|rfl)
    · exact .two
    · exact h17
  have test : ∀ q : Fin 24, Allowed (q:ℕ) →
      (q:ℕ)=2 ∨ (q:ℕ)=3 ∨ (q:ℕ)=5 ∨ (q:ℕ)=7 ∨ (q:ℕ)=17 ∨ (q:ℕ)=19 := by
    unfold Allowed
    decide +kernel
  have hq : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=17 ∨ p=19 := test ⟨p,by omega⟩ hp
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .two
  · exact .three
  · exact h5
  · exact h7
  · exact h17
  · exact h19

private theorem toFinset {p : ℕ} (ht : Triple p)
    (ih : ∀ q < p, Allowed q → RecursivePrime q) :
    ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧ ∀ q ∈ s, RecursivePrime q := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,he⟩ := ht
  refine ⟨{a,b,c},by simp [hab,hac,hbc],?_,?_⟩
  · simp [hab,hac,hbc,add_assoc] at he ⊢
    exact he
  · have a2 := ha.1.two_le
    have b2 := hb.1.two_le
    have c2 := hc.1.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro q (rfl|rfl|rfl)
    · exact ih _ (by omega) ha
    · exact ih _ (by omega) hb
    · exact ih _ (by omega) hc

theorem recover (h : ∀ p : ℕ, p.Prime → 23 < p → Triple p) :
    ∀ p : ℕ, p.Prime → 23 < p →
      ∃ s : Finset ℕ, (s.card = 2 ∨ s.card = 3) ∧ s.sum id = p ∧
        ∀ q ∈ s, RecursivePrime q := by
  have aux (p : ℕ) (hp : Allowed p) : RecursivePrime p := by
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      by_cases hl : 23 < p
      · obtain ⟨s,hs,he,hq⟩ := toFinset (h p hp.1 hl) ih
        exact .ofSum s hp.1 (by omega) he hq
      · exact smallAllowed hp (by omega)
  intro p hp hl
  obtain ⟨s,hs,he,hq⟩ := toFinset (h p hp hl) (fun q _ => aux q)
  exact ⟨s,Or.inr hs,he,hq⟩

#print axioms recover
end A397903
