/- The square-root comparison and the nonprime part of the numerical estimate
   adapt OneGap.lean and SharpIntegral.lean by Elliot Glazer and contributors,
   ternary-goldbach bfc85f92f9b4bb369dd488316342444b3da4a666.
   Apache-2.0. See Glazer/LICENSE, Glazer/NOTICE and Glazer/THIRD_PARTY. -/
import Finite397903
import Recovery
import RestrictedCoefficient
import SharpCutoff
import SharpNumerics

namespace A397903

open Real GoldbachEnergy TernaryGoldbach.Helfgott OMA.S_oeis_a397903

def Nearby : Prop :=
  ∀ {x : ℝ}, 10^9 ≤ x → x ≤ 132000000000000 →
    ∃ p : ℕ, p.Prime ∧ x - 46.46 * √x < p ∧ (p:ℝ) ≤ x

def WeightedLower : Prop :=
  ∀ {N : ℕ}, Odd N → 132000000000000 ≤ N →
    0.00285*(N:ℝ)^2 < tri (amp N) (amp N) (amp N) N

theorem intermediate (gap : Nearby) {n : ℕ} (ho : n%2=1)
    (hl : 1100000000 ≤ n) (hu : n ≤ 132000000000000) : Triple n := by
  let x : ℕ := n - 4194310
  have hxl : 10^9 ≤ x := by dsimp [x]; omega
  have hxu : x ≤ 132000000000000 := by dsimp [x]; omega
  have hhi : (x:ℝ) ≤ 132000000000000 := by exact_mod_cast hxu
  obtain ⟨p, hp, hleft, hright⟩ := gap (by exact_mod_cast hxl) hhi
  have hs : √(x : ℝ) ≤ 11490000 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith only [hhi]
  have h1 : p ≤ x := by exact_mod_cast hright
  have h2 : x + 4194310 < p + 547356678 := by
    exact_mod_cast (show (x:ℝ) + 4194310 < (p:ℝ) + 547356678 from by
      linarith only [hs,hleft])
  have h3 : p + 4194310 ≤ n := by dsimp [x] at h1; omega
  have h4 : n < p + 547356678 := by dsimp [x] at h2; omega
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact fromWindow windowHigh ho hp hpo (by omega) h3 h4 (by omega)

theorem losses {N : ℕ} (hn : 132000000000000 ≤ N) :
    12 * (N:ℝ) * √(N:ℝ) * Real.log N^2 + 12*((N:ℝ)+1)*Real.log N^3 ≤
    0.0022*(N:ℝ)^2 := by
  have hr0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hx : 132000000000000 ≤ (N:ℝ) := by exact_mod_cast hn
  have hl := log_132e12 hx
  have h1 := sharper_log_fourth hr hl
  have hsq : 12*Real.log N^2 ≤ 0.0012*√(N:ℝ) := by
    have h2 : (32.5:ℝ)^2 ≤ (Real.log N)^2 := pow_le_pow_left₀ (by norm_num) hl _
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.log N))
    nlinarith only [h1,h3,sq_nonneg (Real.log N)]
  have hbound : 12 * (N:ℝ) * √(N:ℝ) * Real.log N^2 ≤ 0.0012 * (N:ℝ)^2 := by
    have tmp := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr0.le (Real.sqrt_nonneg (N:ℝ)))
    calc _ = ((N:ℝ)*√(N:ℝ))*(12*Real.log N^2) := by ring
         _ ≤ _ := tmp
         _ = _ := by nlinarith only [congrArg (fun y : ℝ => (N:ℝ) * y) (Real.sq_sqrt hr0.le)]
  have hfour : 24 * Real.log N^3 ≤ 0.001 * (N:ℝ) := by
    have hs : 10000 ≤ √(N:ℝ) := by
      rw [Real.le_sqrt (by norm_num) hr0.le]
      linarith only [hx]
    have hs' := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (N:ℝ))
    have hlog := mul_le_mul_of_nonneg_right (show 1 ≤ Real.log N by linarith only [hl])
      (pow_nonneg (Real.log_nonneg hr.le) 3)
    nlinarith only [hlog,h1,hs',Real.sq_sqrt hr0.le,Real.sqrt_nonneg (N:ℝ)]
  have hcards := mul_le_mul_of_nonneg_right
    (show 12*((N:ℝ)+1) ≤ 24*N by linarith only [hr]) (pow_nonneg (Real.log_nonneg hr.le) 3)
  nlinarith only [hbound,hcards,mul_le_mul_of_nonneg_left hfour hr0.le]

theorem large (hl : WeightedLower) {N : ℕ} (ho : Odd N)
    (hn : 132000000000000 ≤ N) : Triple N := by
  by_contra h
  have hb := (small_restricted hn h).trans (losses hn)
  linarith only [hl ho hn,hb,sq_nonneg (N:ℝ)]

theorem assemble (gap : Nearby) (hlower : WeightedLower) :
    ∀ p : ℕ, p.Prime → 23 < p →
      ∃ s : Finset ℕ, (s.card = 2 ∨ s.card = 3) ∧ s.sum id = p ∧
        ∀ q ∈ s, RecursivePrime q := by
  apply recover
  intro p hp hl
  have ho := hp.odd_of_ne_two (by omega)
  by_cases h : p < 1100000000
  · exact finiteSegment hp hl (Nat.odd_iff.mp ho) h
  by_cases h' : p < 132000000000000
  · exact intermediate gap (Nat.odd_iff.mp ho) (by omega) h'.le
  · exact large hlower ho (by omega)

#print axioms assemble
end A397903
