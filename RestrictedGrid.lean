/- Adapted from Elliot Glazer and contributors, ternary-goldbach
at bfc85f92f9b4bb369dd488316342444b3da4a666 (Apache-2.0).
See Glazer/LICENSE, Glazer/NOTICE and Glazer/THIRD_PARTY.
Modified to exclude 11, 13, 23 and equal summands. -/
import MiniRowsSource
import Basic397903

namespace A397903
open SmallGoldbach.Grid SmallGoldbach.Grid.MiniRows

private theorem trial_prime {n : ℕ} (h : TrialPrime n) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hle
  exact h.2 d hd (Nat.le_sqrt.mp hle)

/-- The entries 4, 5 and 10 correspond to 11, 13 and 23. -/
noncomputable def safeBits : Nat := bits &&& ((2^1311034-1)-1072)

theorem safeTable (i : Nat) (hi : i < 1311034)
    (hb : safeBits.testBit i = true) : Allowed (3 + 2*i) := by
  rw [safeBits, Nat.testBit_and, Bool.and_eq_true] at hb
  have hh := hb.2
  have h4 : i ≠ 4 := by rintro rfl; revert hh; decide +kernel
  have h5 : i ≠ 5 := by rintro rfl; revert hh; decide +kernel
  have h10 : i ≠ 10 := by rintro rfl; revert hh; decide +kernel
  exact ⟨trial_prime (table i hi hb.1), by omega, by omega, by omega⟩

private theorem witness {S p i : Nat} (h : (cluster S).testBit i = true) :
    ∃ u : Nat, u ≤ 315 ∧ S.testBit (i+u) = true ∧ (p-2*u) ∣ quartet p := by
  simp only [cluster, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
  rcases h with (h|h)|(h|h)
  · exact ⟨0, by decide, h, Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)⟩
  · exact ⟨105, by decide, by rw [Nat.add_comm]; exact h,
      Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)⟩
  · exact ⟨210, by decide, by rw [Nat.add_comm]; exact h,
      Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)⟩
  · exact ⟨315, by decide, by rw [show i+315 = 105+(210+i) by omega]; exact h,
      Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)⟩

private theorem mask_witness {S n k code j : Nat}
    (h : (masks (cluster S) k code).testBit j = true) :
    ∃ v : Nat, v < 262459 ∧ S.testBit (j+v) = true ∧
      (n-3-2*v) ∣ products n k code := by
  induction k generalizing code with
  | zero => simp [masks] at h
  | succ k ih =>
    rw [masks, Nat.testBit_or, Bool.or_eq_true] at h
    rw [products]
    rcases h with h|h
    · rw [Nat.testBit_shiftRight] at h
      let b := code % 262144
      obtain ⟨u,hu,hb,hd⟩ := witness (p := n-3-2*b) h
      have hb' : b < 262144 := Nat.mod_lt _ (by decide)
      refine ⟨b+u, by omega, ?_, ?_⟩
      · rw [show j+(b+u) = code%262144+j+u by dsimp [b]; omega]
        exact hb
      · rw [show n-3-2*(b+u) = n-3-2*b-2*u by omega]
        exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
    · obtain ⟨v,hv,hb,hd⟩ := ih h
      exact ⟨v,hv,hb,Nat.dvd_trans hd (Nat.dvd_mul_left _ _)⟩

theorem restrictedRow {M D w n k code : Nat}
    (hm : TrialDivisors M D)
    (hw : w + 262458 ≤ 1311034) (hn : 4194310 ≤ n)
    (hp : n ≤ (D+1)*(D+1)) (he : n % 2 = 0)
    (hc : row (cluster safeBits) M w n k code = true) : Coverage n (n+2*w) := by
  intro x ha hb hx
  rw [row, Bool.and_eq_true] at hc
  let j := (x-n)/2
  have hj : j < w := by dsimp [j]; omega
  obtain ⟨v,hv,hbit,hd⟩ := mask_witness (n := n) (bit_full (of_decide_eq_true hc.2) hj)
  have hq := safeTable _ (by omega) hbit
  have ht := prime_of_product hm (by omega) (by omega) (by omega) hd (of_decide_eq_true hc.1)
  exact ⟨_,_,⟨trial_prime ht, by omega, by omega, by omega⟩,hq,by omega,by dsimp [j]; omega⟩

theorem restrictedRows {M D w n : Nat}
    (hm : TrialDivisors M D)
    (rs : List (Nat × Nat)) (hw : w + 262458 ≤ 1311034) (hn : 4194310 ≤ n)
    (hp : n+rs.length*(2*w) ≤ (D+1)*(D+1)) (he : n % 2 = 0)
    (hc : rows (cluster safeBits) M w n rs = true) : Coverage n (n+rs.length*(2*w)) := by
  induction rs generalizing n with
  | nil =>
    intro x ha hb hx
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hb
    omega
  | cons r rs ih =>
    rcases r with ⟨k,c⟩
    rw [rows, Bool.and_eq_true] at hc
    rw [List.length_cons, Nat.succ_mul rs.length (2*w)] at hp ⊢
    rw [show n+(rs.length*(2*w)+2*w) = n+2*w+rs.length*(2*w) by omega]
    exact Coverage.join (restrictedRow hm hw hn (by omega) he hc.1)
      (ih (by omega) (by omega) (by omega) hc.2)


/-- In the first row we retain only bit pairs with the first index strictly smaller. -/
def lowMasks (S : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, code =>
    let a := code % 65536
    ((S >>> (a+1)) <<< (2*a+1)) ||| lowMasks S k (code >>> 16)

private theorem lowWitness {S k code j : Nat} (ha : allMarked S k code = true)
    (hm : (lowMasks S k code).testBit j = true) :
    ∃ s : Nat, 2*s < j ∧ S.testBit s = true ∧ S.testBit (j-s) = true := by
  induction k generalizing code with
  | zero => simp [lowMasks] at hm
  | succ k ih =>
    rw [allMarked, Bool.and_eq_true] at ha
    simp only [lowMasks, Nat.testBit_or, Bool.or_eq_true] at hm
    rcases hm with h|h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_shiftRight] at h
      refine ⟨code%65536, by omega, ha.1, ?_⟩
      rw [show j-code%65536 = (code%65536+1)+(j-(2*(code%65536)+1)) by omega]
      exact h.2
    · exact ih ha.2 h

theorem restrictedLow {k code w : Nat} (hw : w ≤ 1311034)
    (ha : allMarked safeBits k code = true)
    (hc : (lowMasks safeBits k code ||| (2^13-1)) &&& (2^w-1) = 2^w-1) :
    Coverage 32 (6+2*w) := by
  intro n hl hu he
  have hj : (n-6)/2 < w := by omega
  have hf := bit_full (w := w) (X := lowMasks safeBits k code ||| (2^13-1)) hc hj
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hf
  obtain ⟨s,hj',ha',hb'⟩ := lowWitness ha (hf.resolve_right (by omega))
  exact ⟨_,_,safeTable _ (by omega) ha',safeTable _ (by omega) hb',by omega, by omega⟩

end A397903
