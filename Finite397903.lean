import LowWindow
import Window0
import Window1
import Window2
import Window3

namespace A397903
open SmallGoldbach.Grid SmallGoldbach.Grid.MiniRows

theorem windowHigh : Coverage 4194310 547356678 :=
  (shard0.join shard1).join (shard2.join shard3)

/-- The anchor is larger than the sum of both remaining primes. -/
theorem fromWindow {l u n p : ℕ} (window : Coverage l u)
    (ho : n%2=1) (hp : p.Prime) (hpo : p%2=1) (hp23 : 23<p)
    (h₁ : p+l ≤ n) (h₂ : n < p+u) (h₃ : n < 2*p) : Triple n := by
  obtain ⟨q,r,hq,hr,hqr,h⟩ := window (n-p) (by omega) (by omega) (by omega)
  exact ⟨p,q,r,⟨hp,by omega,by omega,by omega⟩,hq,hr,by omega,by omega,hqr,by omega⟩

/-- A list of anchors covers [a,b). The step ends just before either
    the sum becomes too large for this window or the anchor may repeat. -/
noncomputable def chain (M l u b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (b ≤ a)
  | a, p::ps =>
    decide (23 < p ∧ p%2=1 ∧ p < 40501*40501 ∧ ((p<40501 ∧ safeBits.testBit ((p-3)/2)=true) ∨ Nat.gcd M p=1) ∧ p+l ≤ a)
      && chain M l u b (min (2*p) (p+u)) ps

theorem chain_sound {l u a b : ℕ} (window : Coverage l u) (ps : List ℕ)
    (hc : chain modulus l u b a ps = true) :
    ∀ n : ℕ, n%2=1 → a ≤ n → n < b → Triple n := by
  induction ps generalizing a with
  | nil =>
    rw [chain, decide_eq_true_eq] at hc
    intro n _ _ _
    omega
  | cons p ps ih =>
    intro n ho hn hu
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h23,hpo,hsq,hg,hlo⟩,hs⟩ := hc
    by_cases h : n < min (2*p) (p+u)
    · have hp : p.Prime := by
        rcases hg with hg|hg
        · have ht := safeTable ((p-3)/2) (by omega) hg.2
          rw [show 3 + 2*((p-3)/2) = p by omega] at ht
          exact ht.1
        have ht := prime_of_product basis (n := p) (by omega) hpo hsq (Nat.dvd_refl p) hg
        refine Nat.prime_def_le_sqrt.mpr ⟨ht.1, ?_⟩
        intro d hd hle
        exact ht.2 d hd (Nat.le_sqrt.mp hle)
      exact fromWindow window ho hp hpo h23 (by omega) (by omega) (by omega)
    · exact ih hs n ho (by omega) hu

theorem firstChain : ∀ n : ℕ, n%2=1 → 69 ≤ n → n < 9678691 → Triple n :=
  chain_sound windowLow
    [37,41,47,61,89,139,241,449,863,1693,3347,6661,13267,26501,52967,105899,
     211747,423461,846877,1693711,3387353,5484469,7581533] (by decide +kernel)

theorem secondChain : ∀ n : ℕ, n%2=1 → 9678691 ≤ n → n < 1100000000 → Triple n :=
  chain_sound windowHigh
    [5484379,6774433,9354547,14514781,24835243,45476143,86757973,169321631,
     334448941,664703569] (by decide +kernel)

theorem firstPrimes {p : ℕ} (hp : p.Prime) (hl : 23 < p) (hu : p < 69) : Triple p := by
  have test : ∀ k : Fin 69, (k:ℕ).Prime → 23 < (k:ℕ) →
      (k:ℕ) = 29 ∨ (k:ℕ) = 31 ∨ (k:ℕ) = 37 ∨ (k:ℕ) = 41 ∨ (k:ℕ) = 43 ∨
      (k:ℕ) = 47 ∨ (k:ℕ) = 53 ∨ (k:ℕ) = 59 ∨ (k:ℕ) = 61 ∨ (k:ℕ) = 67 := by
    decide +kernel
  have h : p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨
      p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 := test ⟨p,hu⟩ hp hl
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨5,7,17,by unfold Allowed; decide⟩
  · exact ⟨5,7,19,by unfold Allowed; decide⟩
  · exact ⟨3,5,29,by unfold Allowed; decide⟩
  · exact ⟨5,17,19,by unfold Allowed; decide⟩
  · exact ⟨7,17,19,by unfold Allowed; decide⟩
  · exact ⟨3,7,37,by unfold Allowed; decide⟩
  · exact ⟨7,17,29,by unfold Allowed; decide⟩
  · exact ⟨5,17,37,by unfold Allowed; decide⟩
  · exact ⟨7,17,37,by unfold Allowed; decide⟩
  · exact ⟨17,19,31,by unfold Allowed; decide⟩

theorem finiteSegment {p : ℕ} (hp : p.Prime) (hl : 23 < p) (ho : p%2=1)
    (hu : p < 1100000000) : Triple p := by
  by_cases h : p < 69
  · exact firstPrimes hp hl h
  by_cases h' : p < 9678691
  · exact firstChain p ho (by omega) h'
  · exact secondChain p ho (by omega) hu

#print axioms finiteSegment
end A397903
