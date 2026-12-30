import Contacts

/-!
The triangular jump argument is credited to DavidS416 in Javi Lopez's
Rosen paper (see the EPAD submission h8s78e). Here we only need the
case of a span shorter than its left endpoint, for estimating series tails.
-/
open Finset
namespace Erdos954.Contacts

def triangle (m : ℕ) := (range m).sigma fun i => range (i+1)

lemma size_triangle (m : ℕ) : 2 * (triangle m).card = m*(m+1) := by
  simp only [triangle, card_sigma, card_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    nlinarith

lemma term_le (m : ℕ) : rosen m ≤ (triangle m).card := by
  cases m with
  | zero => rw [rosen_zero]; exact Nat.zero_le _
  | succ m =>
    have hcard : (insert (0,0) (pairs m (rosen (m+1)))).card ≤ (triangle (m+1)).card := by
      refine card_le_card_of_injOn (fun p => ⟨p.2,p.1⟩) ?_ ?_
      · rintro ⟨i,j⟩ hp
        simp only [coe_insert, Set.mem_insert_iff, Prod.mk.injEq, mem_coe, mem] at hp
        simp only [mem_coe, triangle, mem_sigma, mem_range]
        omega
      · rintro ⟨i,j⟩ _ ⟨u,v⟩ _ he
        have h₁ := congrArg Sigma.fst he
        have h₂ := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
        exact Prod.ext h₂ h₁
    rw [card_insert_of_notMem (by simp [mem]), ← (flat m).2, (flat m).1] at hcard
    omega

theorem local_jump (m k : ℕ) (h : rosen (k+m) - rosen k < rosen k) :
    (triangle m).card ≤ rosen (k+m) - rosen k := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    have hl := strict.monotone (Nat.le_add_right k m)
    rw [← at_term (k+m), ← at_term k, ← window_card hl]
    refine card_le_card_of_injOn (fun p => (p.2, k+m-p.1)) ?_ ?_
    · rintro ⟨i,j⟩ hp
      simp only [mem_coe, triangle, mem_sigma, mem_range] at hp
      have hk : k < k+m-i := by omega
      have hs := strict hk
      have hjm := strict.monotone (Nat.sub_le (k+m) i)
      have ht : rosen (k+m-i+i) = rosen (k+m) := by rw [Nat.sub_add_cancel (by omega)]
      have hg := ih i hp.1 (k+m-i) (by rw [ht]; omega)
      rw [ht] at hg
      have hj := (strict.monotone (show j ≤ i by omega)).trans ((term_le i).trans hg)
      have hji : j < k+m-i := strict.lt_iff_lt.mp (by omega)
      change (j, k+m-i) ∈ (↑(window (rosen k) (rosen (k+m))) : Set (ℕ × ℕ))
      rw [mem_coe, mem_window]
      exact ⟨hji.le, by omega, by omega, by omega⟩
    · rintro ⟨i,j⟩ hp ⟨u,v⟩ hq he
      simp only [mem_coe, triangle, mem_sigma, mem_range] at hp hq
      simp only [Prod.mk.injEq] at he
      obtain rfl : i = u := by omega
      obtain rfl : j = v := he.1
      rfl

theorem local_span (m k : ℕ) (h : rosen (k+m) - rosen k < rosen k) :
    m*(m+1) ≤ 2*(rosen (k+m) - rosen k) := by
  rw [← size_triangle]
  exact Nat.mul_le_mul_left _ (local_jump m k h)

end Erdos954.Contacts
