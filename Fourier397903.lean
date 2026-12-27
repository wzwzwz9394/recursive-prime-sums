/- Adapted from SharpIntegral.lean and SharpFourier.lean by Elliot Glazer
   and contributors, ternary-goldbach bfc85f92f9b4bb369dd488316342444b3da4a666.
   Apache-2.0. See Glazer/LICENSE, Glazer/NOTICE and Glazer/THIRD_PARTY.
   Here we retain the quantitative main term before subtracting the
   contribution from inadmissible triples. -/
import Assembly
import SharpFourier

namespace A397903
open MeasureTheory Real TernaryGoldbach TernaryGoldbach.Helfgott GoldbachEnergy

private theorem fromIntegrals {N : ℕ} (hn : 132000000000000 ≤ N)
    (hen : EnergyBound N) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioc 0 1)
    (hminor : ∀ α ∈ E, ‖wave N α‖ ≤ 0.43*N/Real.log N)
    (hmajor : 0.22*(N:ℝ)^2 < (∫ x in Set.Ioc (0:ℝ) 1 \ E, integrand N x).re) :
    0.00285*(N:ℝ)^2 < tri (amp N) (amp N) (amp N) N := by
  have hn0 : 0 < N := by omega
  have hr0 : 0 < (N:ℝ) := by exact_mod_cast hn0
  have hr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hcint : Continuous (integrand N) :=
    ((continuous_wave N hr0).pow 3).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
  have his : IntegrableOn (integrand N) (Set.Ioc (0:ℝ) 1) volume := hcint.integrableOn_Ioc
  rw [setIntegral_sdiff hE his hsub, Complex.sub_re] at hmajor
  have hm : ‖∫ x in E, integrand N x‖ ≤ (0.43*0.505) * (N:ℝ)^2 := by
    simpa only [integrand, neg_mul] using
      uniform_minor_integral (by norm_num : (0:ℝ) ≤ 0.43) hr hen hE hsub hminor
  have hlow := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hm)
  rw [← coefficient N hn0]
  linarith only [hlow,hmajor]

theorem fromWaves
    (hall : ∀ {X : ℝ}, 1 ≤ X → 31 ≤ Real.log X → SharpWaveAt X) :
    WeightedLower := by
  intro N ho hn
  have hr : 132000000000000 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 1 < (N:ℝ) := by linarith
  have hl := log_132e12 hr
  have hl' : 31 ≤ Real.log ((N:ℝ)/2) := by
    rw [Real.log_div (by linarith) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hw := hall hp.le (by linarith)
  have hen := energy_of_uniform hr hl hw (hall (by linarith) hl')
  exact fromIntegrals hn hen (measurable_minorArcs N) Set.sdiff_subset
    (sharper_minor hp hl hw) (uniform_major_lower ho hn hw hen)

#print axioms fromWaves
end A397903
