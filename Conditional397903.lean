import Fourier397903
import OneGap
import SharpWave

namespace A397903
open OMA.S_oeis_a397903

theorem ofRH (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    ∀ p : ℕ, p.Prime → 23 < p →
      ∃ s : Finset ℕ, (s.card = 2 ∨ s.card = 3) ∧ s.sum id = p ∧
        ∀ q ∈ s, RecursivePrime q :=
  assemble (SmallGoldbach.OneGap.prime_below rh)
    (fromWaves (GoldbachEnergy.sharp_wave_error rh grh))

#print axioms ofRH
end A397903
