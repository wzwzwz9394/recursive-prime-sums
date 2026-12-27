import Basic397903
import TernaryGoldbach.Helfgott.NonPrime

/- We charge each forbidden triple once to a pair (i,j), with k determined by
   i+j+k=N.  Nine lines account for the three forbidden values, and the other
   three lines for equality of two summands. -/

namespace A397903
open Finset

def threeLines (N : ℕ) (f g h : ℕ → ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (range (N+1)).image f ∪ (range (N+1)).image g ∪ (range (N+1)).image h

theorem threeLines_bound (N : ℕ) (f g h : ℕ → ℕ × ℕ) :
    (threeLines N f g h).card ≤ 3*(N+1) := by
  let R := range (N+1)
  have A (k : ℕ → ℕ × ℕ) : (R.image k).card ≤ N+1 :=
    card_image_le.trans (card_range (N+1)).le
  have B := card_union_le (R.image f) (R.image g)
  have C := card_union_le (R.image f ∪ R.image g) (R.image h)
  change (R.image f ∪ R.image g ∪ R.image h).card ≤ _
  have := A f
  have := A g
  have := A h
  omega

def blacklist (N z : ℕ) : Finset (ℕ × ℕ) :=
  threeLines N (fun t => (z,t)) (fun t => (t,z)) (fun t => (t,N-t-z))

def diagonals (N : ℕ) : Finset (ℕ × ℕ) :=
  threeLines N (fun t => (t,t)) (fun t => (t,N-2*t)) (fun t => (N-2*t,t))

def badPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  diagonals N ∪ blacklist N 11 ∪ blacklist N 13 ∪ blacklist N 23

theorem badPairs_bound (N : ℕ) : (badPairs N).card ≤ 12*(N+1) := by
  have D : (diagonals N).card ≤ 3*(N+1) := threeLines_bound N _ _ _
  have F : ∀ z, (blacklist N z).card ≤ 3*(N+1) := fun z => threeLines_bound N _ _ _
  have := F 11
  have := F 13
  have := F 23
  have := card_union_le (diagonals N) (blacklist N 11)
  have := card_union_le (diagonals N ∪ blacklist N 11) (blacklist N 13)
  have := card_union_le (diagonals N ∪ blacklist N 11 ∪ blacklist N 13) (blacklist N 23)
  unfold badPairs
  omega

theorem badPairs_mem {N i j k : ℕ} (h : ¬Triple N) (hs : i+j+k=N)
    (hi : i.Prime) (hj : j.Prime) (hk : k.Prime) : (i,j) ∈ badPairs N := by
  have D (hf : i=j ∨ i=k ∨ j=k) : (i,j) ∈ diagonals N := by
    simp only [diagonals, threeLines, mem_union, mem_image, mem_range, Prod.mk.injEq]
    rcases hf with e|e|e
    · exact Or.inl (Or.inl ⟨i,by omega,rfl,e⟩)
    · exact Or.inl (Or.inr ⟨i,by omega,rfl,by omega⟩)
    · exact Or.inr ⟨j,by omega,by omega,rfl⟩
  have F (z : ℕ) (hf : i=z ∨ j=z ∨ k=z) : (i,j) ∈ blacklist N z := by
    simp only [blacklist, threeLines, mem_union, mem_image, mem_range, Prod.mk.injEq]
    rcases hf with e|e|e
    · exact Or.inl (Or.inl ⟨j,by omega,e.symm,rfl⟩)
    · exact Or.inl (Or.inr ⟨i,by omega,rfl,e.symm⟩)
    · exact Or.inr ⟨i,by omega,rfl,by omega⟩
  simp only [badPairs, mem_union]
  by_cases a : i=11 ∨ j=11 ∨ k=11
  · exact Or.inl (Or.inl (Or.inr (F _ a)))
  by_cases b : i=13 ∨ j=13 ∨ k=13
  · exact Or.inl (Or.inr (F _ b))
  by_cases c : i=23 ∨ j=23 ∨ k=23
  · exact Or.inr (F _ c)
  refine Or.inl (Or.inl (Or.inl (D ?_)))
  by_contra e
  exact h ⟨i,j,k,⟨hi,by omega,by omega,by omega⟩,⟨hj,by omega,by omega,by omega⟩,
    ⟨hk,by omega,by omega,by omega⟩,by omega,by omega,by omega,hs⟩

noncomputable def charge (N : ℕ) (B : ℝ) (i j : ℕ) :=
  if (i,j) ∈ badPairs N then B else (0:ℝ)

theorem charge_nonneg {B : ℝ} (hB : 0 ≤ B) (N i j : ℕ) : 0 ≤ charge N B i j := by
  unfold charge
  split <;> simp [hB]

theorem charge_bound (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (∑ i ∈ range (N+1), ∑ j ∈ range (N+1), ∑ k ∈ range (N+1),
      if i+j+k=N then charge N B i j else 0) ≤ 12*((N:ℝ)+1)*B := by
  let R := range (N+1)
  calc
    _ ≤ ∑ i ∈ R, ∑ j ∈ R, charge N B i j := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← sum_filter, sum_const]
      refine le_trans ?_ (one_nsmul (charge N B i j)).le
      refine nsmul_le_nsmul_left (charge_nonneg hB N i j) ?_
      refine card_le_one.2 fun a ha b hb => ?_
      rw [mem_filter] at ha hb
      omega
    _ = ∑ p ∈ R ×ˢ R, if p ∈ badPairs N then B else 0 := by
      rw [sum_product]
      rfl
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have inc : ((R ×ˢ R).filter (· ∈ badPairs N)) ⊆ badPairs N :=
        fun _ hp => (mem_filter.mp hp).2
      have bound := (card_le_card inc).trans (badPairs_bound N)
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast bound

end A397903
