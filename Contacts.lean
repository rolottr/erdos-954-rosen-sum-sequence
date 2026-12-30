import Upstream

/-!
Contact identities for the positive-index convention in Erdős 954.
See also alpalbayrak91-boop (formal-conjectures PR 8324) for monotonicity and
the lower bound, and Dominik-O22 (Rosen954/Base) for equality at a term.
-/
open Finset
namespace Erdos954.Contacts

noncomputable def pairs (m x : ℕ) :=
  ((range (m + 1) ×ˢ range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x)

theorem mem {i j m x : ℕ} :
    (i, j) ∈ pairs m x ↔ i ≤ j ∧ 1 ≤ j ∧ j ≤ m ∧ rosen i + rosen j ≤ x := by
  simp only [pairs, mem_filter, mem_product, mem_range]
  omega

theorem mono {m n x y : ℕ} (hm : m ≤ n) (hx : x ≤ y) :
    pairs m x ⊆ pairs n y := by
  rintro ⟨i,j⟩ h
  rw [mem] at h ⊢
  omega

theorem stable {k i : ℕ} (hi : i ≤ k + 1) : rosenAux k i = rosen i := by
  induction k with
  | zero =>
    interval_cases i <;> rfl
  | succ k ih =>
    simp only [rosenAux]
    split
    · subst i
      unfold rosen
      simp only [rosenAux, show k + 2 ≠ k + 1 + 2 by omega, ↓reduceIte]
    · exact ih (by omega)

theorem minimum (k : ℕ) :
    IsLeast {x : ℕ | (pairs k x).card < x} (rosen (k + 1)) := by
  cases k with
  | zero =>
    rw [rosen_one]
    refine ⟨?_, fun b hb => ?_⟩
    · have h : pairs 0 1 = ∅ := by
        ext ⟨i,j⟩
        simp only [mem, notMem_empty, iff_false]
        omega
      change (pairs 0 1).card < 1
      simp [h]
    · change (pairs 0 b).card < b at hb
      omega
  | succ k =>
    have eq : rosen (k + 2) = sInf {x : ℕ | (pairs (k+1) x).card < x} := by
      unfold rosen
      simp only [rosenAux, show k + 2 ≠ k + 1 + 2 by omega, ↓reduceIte]
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, pairCount, pairs]
      have h := Finset.filter_congr (s := range (k + 1 + 1) ×ˢ range (k + 1 + 1))
        (p := fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosenAux k p.1 + rosenAux k p.2 ≤ x)
        (q := fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x)
        (by
          rintro ⟨i,j⟩ hij
          simp only [mem_product, mem_range] at hij
          rw [stable (by omega), stable (by omega)])
      rw [h]
    rw [show rosen (k.succ + 1) = _ from eq]
    refine ⟨Nat.sInf_mem ?_, fun _ hb => Nat.sInf_le hb⟩
    let B := range (k+1+1) ×ˢ range (k+1+1)
    exact ⟨B.card + 1, Nat.lt_succ_of_le (card_le_card (filter_subset _ B))⟩

theorem before {k x : ℕ} (hx : x < rosen (k + 1)) : x ≤ (pairs k x).card :=
  le_of_not_gt fun h => hx.not_ge ((minimum k).2 h)

theorem flat (k : ℕ) :
    (pairs k (rosen (k + 1) - 1)).card = rosen (k + 1) - 1 ∧
    pairs k (rosen (k + 1) - 1) = pairs k (rosen (k + 1)) := by
  have h : (pairs k (rosen (k+1))).card < rosen (k+1) := (minimum k).1
  have h₁ := before (k := k) (x := rosen (k+1) - 1) (by omega)
  have h₂ := mono (m := k) le_rfl (Nat.sub_le (rosen (k+1)) 1)
  have h₃ := card_le_card h₂
  exact ⟨by omega, eq_of_subset_of_card_le h₂ (by omega)⟩

theorem insert_le (k : ℕ) :
    rosen (k+1) ≤ (pairs (k+1) (rosen (k+1))).card := by
  have hs : insert (0,k+1) (pairs k (rosen (k+1))) ⊆ pairs (k+1) (rosen (k+1)) := by
    apply insert_subset
    · simp [mem, rosen_zero]
    · exact mono (Nat.le_succ _) le_rfl
  have h := card_le_card hs
  rw [card_insert_of_notMem (by simp [mem]), ← (flat k).2, (flat k).1] at h
  omega

theorem strict : StrictMono rosen := by
  apply strictMono_nat_of_lt_succ
  rintro (_|k)
  · rw [rosen_zero, rosen_one]
    decide
  have h : (pairs (k+1) (rosen (k+1+1))).card < rosen (k+1+1) := (minimum (k+1)).1
  rcases lt_trichotomy (rosen (k+1+1)) (rosen (k+1)) with ht|he|ht
  · have := (before ht).trans (card_le_card (mono (Nat.le_succ k) le_rfl))
    exact (h.not_ge this).elim
  · rw [he] at h
    exact False.elim (h.not_ge (insert_le k))
  · exact ht

theorem lower (x : ℕ) : x ≤ solutionCount x := by
  have h : x + 1 ≤ rosen (x+1) := strict.id_le _
  exact before h

theorem full {x i j : ℕ} :
    (i,j) ∈ pairs x x ↔ i ≤ j ∧ 1 ≤ j ∧ rosen i + rosen j ≤ x := by
  have : j ≤ rosen j := strict.id_le _
  rw [mem]
  omega

theorem predecessor (k : ℕ) :
    pairs (rosen (k+1) - 1) (rosen (k+1) - 1) = pairs k (rosen (k+1) - 1) := by
  have h : k + 1 ≤ rosen (k+1) := strict.id_le _
  ext ⟨i,j⟩
  rw [full, mem]
  have h' : rosen j < rosen (k+1) ↔ j < k+1 := strict.lt_iff_lt
  omega

theorem contact_insert (k : ℕ) :
    pairs (rosen (k+1)) (rosen (k+1)) =
    insert (0,k+1) (pairs (rosen (k+1) - 1) (rosen (k+1) - 1)) := by
  rw [predecessor, (flat k).2]
  ext ⟨i,j⟩
  rw [full, mem_insert, Prod.mk.injEq, mem]
  have h : rosen j ≤ rosen (k+1) ↔ j ≤ k+1 := strict.le_iff_le
  have hz : rosen i ≤ rosen 0 ↔ i ≤ 0 := strict.le_iff_le
  rw [rosen_zero] at hz
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    by_cases hj : j = k+1
    · subst j
      exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr ⟨h₁,h₂,by omega,h₃⟩
  · rintro (⟨rfl,rfl⟩|h')
    · simp [rosen_zero]
    · exact ⟨h'.1,h'.2.1,h'.2.2.2⟩

theorem at_prev (k : ℕ) : solutionCount (rosen (k+1) - 1) = rosen (k+1) - 1 := by
  change (pairs _ _).card = _
  rw [predecessor, (flat k).1]

theorem at_term (k : ℕ) : solutionCount (rosen k) = rosen k := by
  cases k with
  | zero => rw [rosen_zero]; rfl
  | succ k =>
    have h : k + 1 ≤ rosen (k+1) := strict.id_le _
    change (pairs (rosen (k+1)) (rosen (k+1))).card = _
    rw [contact_insert, card_insert_of_notMem, predecessor, (flat k).1]
    · omega
    · rw [full, rosen_zero, zero_add]
      omega

theorem only_zero {i j k : ℕ} (hi : i ≤ j) (hj : 1 ≤ j)
    (hs : rosen i + rosen j = rosen (k+1)) : i = 0 ∧ j = k+1 := by
  have hm := (full (x := rosen (k+1))).mpr ⟨hi,hj,hs.le⟩
  rw [contact_insert, mem_insert, Prod.mk.injEq, full] at hm
  have h : k + 1 ≤ rosen (k+1) := strict.id_le _
  omega

theorem sum_free {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (k : ℕ) :
    rosen i + rosen j ≠ rosen k := by
  intro he
  cases k with
  | zero =>
    have : i ≤ rosen i := strict.id_le _
    rw [rosen_zero] at he
    omega
  | succ k =>
    rcases le_total i j with h|h
    · exact hi.ne' (only_zero h hj he).1
    · exact hj.ne' (only_zero h hi ((Nat.add_comm _ _).trans he)).1

noncomputable def window (l u : ℕ) := pairs u u \ pairs l l

theorem mem_window {i j l u : ℕ} :
    (i,j) ∈ window l u ↔ i ≤ j ∧ 1 ≤ j ∧ l < rosen i + rosen j ∧ rosen i + rosen j ≤ u := by
  rw [window, mem_sdiff, full, full]
  omega

theorem window_card {l u : ℕ} (h : l ≤ u) :
    (window l u).card = solutionCount u - solutionCount l :=
  card_sdiff_of_subset (mono h h)

theorem gap (k : ℕ) :
    (window (rosen k) (rosen (k+1) - 1)).card = rosen (k+1) - rosen k - 1 := by
  have : rosen k < rosen (k+1) := strict (Nat.lt_succ_self k)
  rw [window_card (by omega), at_prev, at_term]
  omega

end Erdos954.Contacts
