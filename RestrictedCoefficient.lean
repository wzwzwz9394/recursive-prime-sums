/- Adapted from Coefficient.lean by Elliot Glazer and contributors,
ternary-goldbach bfc85f92f9b4bb369dd488316342444b3da4a666.
Apache-2.0. See Glazer/LICENSE, Glazer/NOTICE and Glazer/THIRD_PARTY.
This variant bounds the additional forbidden coincidences and prime values. -/
import BadPairs
import Coefficient

open GoldbachEnergy TernaryGoldbach TernaryGoldbach.Helfgott Real Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace A397903

private noncomputable def bad (n : ℕ) : ℝ := if n.Prime then 0 else Λ n
private theorem bad_nonneg (n : ℕ) : 0 ≤ bad n := by unfold bad; split <;> positivity

private theorem bad_sum (N : ℕ) :
    ∑ n ∈ range (N+1), bad n = Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter,
    Nat.range_succ_eq_Icc_zero, ← Finset.Ioc_insert_left (Nat.zero_le N), sum_insert (by simp)]
  simp [bad, Finset.mem_Ioc, ite_not]

private theorem all_sum (N : ℕ) :
    ∑ n ∈ range (N+1), Λ n = Chebyshev.psi N := by
  simp [Chebyshev.psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]

theorem small_restricted {N : ℕ} (hN : 132000000000000 ≤ N) (h : ¬Triple N) :
    tri (amp N) (amp N) (amp N) N ≤
      12 * (N:ℝ) * √(N:ℝ) * Real.log N^2 + 12*((N:ℝ)+1)*Real.log N^3 := by
  classical
  let f := fun n : ℕ => (Λ n : ℝ)
  have hf (n : ℕ) : 0 ≤ f n := vonMangoldt_nonneg
  have ha (n : ℕ) : amp N n ≤ f n := by
    apply mul_le_of_le_one_right (hf n)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have ha0 (n : ℕ) : 0 ≤ amp N n := mul_nonneg (hf _) (exp_pos _).le
  have hNat : 1 ≤ N := by omega
  have hR : 1 ≤ (N:ℝ) := by exact_mod_cast hNat
  have hnR : (132000000000000:ℝ) ≤ N := by exact_mod_cast hN
  have hL := Real.log_nonneg hR
  have hup (n : ℕ) (hn : n ≤ N) : f n ≤ Real.log N := vonMangoldt_le_log_of_le hNat hn
  have hB : 0 ≤ Real.log N^3 := pow_nonneg hL _
  have hp (i j k : ℕ) (hs : i+j+k=N) :
      amp N i*amp N j*amp N k ≤
      bad i*f j*f k + f i*bad j*f k + f i*f j*bad k + charge N (Real.log N^3) i j := by
    have b4 := charge_nonneg hB N i j
    have hprod := mul_le_mul (mul_le_mul (ha i) (ha j) (ha0 j) (hf i)) (ha k) (ha0 k)
      (mul_nonneg (hf i) (hf j))
    have b1 := mul_nonneg (mul_nonneg (bad_nonneg i) (hf j)) (hf k)
    have b2 := mul_nonneg (mul_nonneg (hf i) (bad_nonneg j)) (hf k)
    have b3 := mul_nonneg (mul_nonneg (hf i) (hf j)) (bad_nonneg k)
    refine hprod.trans ?_
    by_cases hi : i.Prime
    · by_cases hj : j.Prime
      · by_cases hk : k.Prime
        · have hc : charge N (Real.log N^3) i j = Real.log N^3 :=
            if_pos (badPairs_mem h hs hi hj hk)
          have hb := mul_le_mul (mul_le_mul (hup i (by omega)) (hup j (by omega)) (hf j) hL)
            (hup k (by omega)) (hf k) (mul_nonneg hL hL)
          rw [hc]
          nlinarith only [hb,b1,b2,b3]
        · simp only [bad, hk, if_false, f] at *; linarith
      · simp only [bad, hj, if_false, f] at *; linarith
    · simp only [bad, hi, if_false, f] at *; linarith
  have hcharge := charge_bound N hB
  have hu : tri (amp N) (amp N) (amp N) N ≤
      tri bad f f N + tri f bad f N + tri f f bad N +
      (∑ i ∈ range (N+1), ∑ j ∈ range (N+1), ∑ k ∈ range (N+1),
        if i+j+k=N then charge N (Real.log N^3) i j else 0) := by
    unfold tri
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    by_cases hs : i+j+k=N
    · simp only [hs, if_true]
      exact hp i j k hs
    · simp [hs]
  have h1 := tri_le bad_nonneg hf hf hup
  have h2 := tri_le hf bad_nonneg hf hup
  rw [tri_swap23 f f bad] at hu
  rw [bad_sum, show (∑ n ∈ range (N+1), f n) = Chebyshev.psi N from all_sum N] at h1 h2
  have hb := Chebyshev.psi_sub_theta_le hR
  have hall : Chebyshev.psi N ≤ 2*(N:ℝ) := by linarith [psi_affine (show 0 ≤ (N:ℝ) by positivity)]
  have hb0 : 0 ≤ 2*√(N:ℝ)*Real.log N := by positivity
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul hb hall (Chebyshev.psi_nonneg _) hb0) hL
  rw [mul_comm (Chebyshev.psi N) (Chebyshev.psi N - Chebyshev.theta N)] at h2
  linarith only [hu,h1,h2,hr,hcharge]

end A397903
