import Contacts

/-!
Adapted from Dominik-O22/erdos954-lean, commit 0f8896209e58391a9b209720db4155982dcc926e,
Rosen954/Base.lean and Rosen954/Cluster.lean (Apache-2.0, see LICENSE).
This excerpt substitutes the local Contacts proofs for the basic sequence
facts, omits the gap and clustering estimates, and retains the power series,
window and Parseval lemmas used by the radial comparison.
-/
open Erdos954 Finset
open scoped Classical

namespace Rosen954

/-- The set of terms, `0` included. -/
def A : Set ℕ := Set.range rosen

/-- The terms `≤ x`, `0` included. -/
noncomputable def S (x : ℕ) : Finset ℕ := (range (x + 1)).filter (· ∈ A)

/-- Unordered pairs of terms with positive larger entry and sum `≤ x`. -/
noncomputable def P (x : ℕ) : Finset (ℕ × ℕ) :=
  (S x ×ˢ S x).filter fun p => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x

lemma mem_S {x a : ℕ} : a ∈ S x ↔ a ≤ x ∧ a ∈ A := by
  simp [S]

lemma mem_P {x : ℕ} {p : ℕ × ℕ} :
    p ∈ P x ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x := by
  simp only [P, mem_filter, mem_product, mem_S]
  constructor
  · rintro ⟨⟨⟨_, h1⟩, _, h2⟩, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨by omega, h1⟩, by omega, h2⟩, h3, h4, h5⟩

lemma zero_mem : 0 ∈ A := ⟨0, rosen_zero⟩
lemma one_mem : 1 ∈ A := ⟨1, rosen_one⟩

lemma rosen_pos_iff {i : ℕ} : 1 ≤ rosen i ↔ 1 ≤ i := by
  have := Erdos954.Contacts.strict.lt_iff_lt (a := 0) (b := i)
  rw [rosen_zero] at this; omega

/-- `solutionCount` counts pairs of terms. -/
theorem solutionCount_eq (x : ℕ) : solutionCount x = (P x).card := by
  unfold solutionCount pairCount
  refine card_bij (fun p _ => (rosen p.1, rosen p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    obtain ⟨_, h1, h2, h3⟩ := hp
    exact mem_P.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, Erdos954.Contacts.strict.monotone h1, rosen_pos_iff.mpr h2, h3⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Erdos954.Contacts.strict.injective h.1) (Erdos954.Contacts.strict.injective h.2)
  · intro q hq
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, h1, h2, h3⟩ := mem_P.mp hq
    have hij : i ≤ j := Erdos954.Contacts.strict.le_iff_le.mp (by rw [hi, hj]; exact h1)
    have hj1 : 1 ≤ j := rosen_pos_iff.mp (by rw [hj]; exact h2)
    have hjx : j ≤ x := (Erdos954.Contacts.strict.le_apply (x := j)).trans (by omega)
    refine ⟨(i, j), ?_, by simp [hi, hj]⟩
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, by omega⟩, hij, hj1, by rw [hi, hj]; exact h3⟩

lemma P_mono {x y : ℕ} (h : x ≤ y) : P x ⊆ P y := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_P.mp hp
  exact mem_P.mpr ⟨h1, h2, h3, h4, h5.trans h⟩

theorem le_R (x : ℕ) : x ≤ (P x).card := by
  rw [← solutionCount_eq]
  exact Erdos954.Contacts.lower x

end Rosen954
open Finset MeasureTheory Complex Real
open scoped Classical

namespace Rosen954.Cluster

/-- Indicator of `A`. -/
noncomputable def fA (n : ℕ) : ℝ := if n ∈ A then 1 else 0

/-- Excess `R n - n`. -/
noncomputable def E (u : ℕ) : ℝ := ((P u).card : ℝ) - u

/-- Ordered pairs of terms with sum `≤ n`. -/
noncomputable def Q (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun p => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ≤ n

lemma mem_Q {n : ℕ} {p : ℕ × ℕ} : p ∈ Q n ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ≤ n := by
  simp only [Q, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h1, h2, h3⟩

/-- Self-sums `b + b ≤ n`, indexed by `b`. -/
noncomputable def Dg (n : ℕ) : Finset ℕ := (range (n / 2 + 1)).filter (· ∈ A)

/-- Coefficients of `f(z)^2`. -/
noncomputable def cc (m : ℕ) : ℝ := ∑ p ∈ antidiagonal m, fA p.1 * fA p.2

/-- Coefficients of `f(z^2)`. -/
noncomputable def dd (m : ℕ) : ℝ := if Even m then fA (m / 2) else 0

lemma sum_cc (n : ℕ) : ∑ m ∈ range (n + 1), cc m = (Q n).card := by
  unfold cc
  rw [sum_sigma']
  have : ∀ x ∈ (range (n + 1)).sigma (fun m => antidiagonal m),
      fA x.2.1 * fA x.2.2 = if x.2 ∈ Q n then (1 : ℝ) else 0 := by
    intro x hx
    simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
    simp only [mem_Q, fA]
    by_cases h1 : x.2.1 ∈ A <;> by_cases h2 : x.2.2 ∈ A <;> simp [h1, h2]
    omega
  rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine card_bij' (fun x _ => x.2) (fun p _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
    exact hx.2
  · intro p hp
    simp only [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal]
    have := mem_Q.mp hp
    exact ⟨⟨by omega, trivial⟩, hp⟩
  · intro x hx
    simp only [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨m, p⟩ := x
    simp only at hx ⊢
    obtain ⟨⟨_, h⟩, _⟩ := hx
    subst h; rfl
  · intro p _; rfl

lemma card_Dg (n : ℕ) : ((Dg n).card : ℝ) = ∑ b ∈ range (n / 2 + 1), fA b := by
  unfold Dg fA
  rw [sum_boole]

lemma sum_dd (n : ℕ) : ∑ m ∈ range (n + 1), dd m = (Dg n).card := by
  rw [card_Dg]
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    rw [sum_range_succ, ih]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have : ¬ Even (2 * k + 1) := by simp
      have h2 : (2 * k + 1) / 2 = 2 * k / 2 := by omega
      simp [dd, this, h2]
    · have : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [dd, this, h1, h2, sum_range_succ]

lemma two_card_P (n : ℕ) : 2 * (P n).card + 2 = (Q n).card + (Dg n).card := by
  set L := (Q n).filter (fun p => p.1 < p.2) with hL
  set G := (Q n).filter (fun p => p.2 < p.1) with hG
  set Eq := (Q n).filter (fun p => p.1 = p.2) with hEq
  have hQ : (Q n).card = L.card + G.card + Eq.card := by
    have h1 := card_filter_add_card_filter_not (s := Q n) (fun p : ℕ × ℕ => p.1 < p.2)
    have h2 := card_filter_add_card_filter_not (s := (Q n).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2))
      (fun p : ℕ × ℕ => p.2 < p.1)
    have e1 : ((Q n).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)).filter (fun p : ℕ × ℕ => p.2 < p.1) = G := by
      ext p; simp only [hG, mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, by omega⟩, c⟩
    have e2 : ((Q n).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)).filter (fun p : ℕ × ℕ => ¬ p.2 < p.1) = Eq := by
      ext p; simp only [hEq, mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, by omega⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, by omega⟩, by omega⟩
    rw [e1, e2] at h2
    rw [← hL] at h1
    omega
  have hGL : G.card = L.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [hG, hL, mem_filter, mem_Q, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, by omega⟩, hp.2⟩
    · intro p hp
      simp only [hG, hL, mem_filter, mem_Q, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, by omega⟩, hp.2⟩
    · intro p _; simp
    · intro p _; simp
  have hED : Eq.card = (Dg n).card := by
    refine card_bij' (fun p _ => p.1) (fun b _ => (b, b)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [hEq, mem_filter, mem_Q] at hp
      simp only [Dg, mem_filter, mem_range]
      exact ⟨by omega, hp.1.1⟩
    · intro b hb
      simp only [Dg, mem_filter, mem_range] at hb
      simp only [hEq, mem_filter, mem_Q]
      exact ⟨⟨hb.2, hb.2, by omega⟩, trivial⟩
    · intro p hp
      simp only [hEq, mem_filter] at hp
      exact Prod.ext rfl hp.2
    · intro b _; rfl
  have hP : insert ((0 : ℕ), (0 : ℕ)) (P n) = L ∪ Eq := by
    ext p
    simp only [mem_insert, mem_P, hL, hEq, mem_union, mem_filter, mem_Q]
    constructor
    · rintro (h | ⟨h1, h2, h3, h4, h5⟩)
      · subst h; simp [zero_mem]
      · by_cases h : p.1 < p.2
        · left; exact ⟨⟨h1, h2, h5⟩, h⟩
        · right; exact ⟨⟨h1, h2, h5⟩, by omega⟩
    · rintro (⟨⟨h1, h2, h3⟩, h4⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
      · right; exact ⟨h1, h2, h4.le, by omega, h3⟩
      · by_cases h : p.2 = 0
        · left; exact Prod.ext (by omega) h
        · right; exact ⟨h1, h2, h4.le, by omega, h3⟩
  have hdisj : Disjoint L Eq := by
    rw [disjoint_left]; intro p h1 h2
    simp only [hL, hEq, mem_filter] at h1 h2; omega
  have h0 : (0, 0) ∉ P n := by simp [mem_P]
  have := congrArg card hP
  rw [card_insert_of_notMem h0, card_union_of_disjoint hdisj] at this
  omega

lemma partial_T (n : ℕ) : ∑ m ∈ range (n + 1), (cc m + dd m) = 2 * E n + 2 * n + 2 := by
  rw [sum_add_distrib, sum_cc, sum_dd]
  have := two_card_P n
  unfold E
  have h : (2 * (P n).card + 2 : ℝ) = (Q n).card + (Dg n).card := by exact_mod_cast this
  linarith

lemma E_nonneg (u : ℕ) : 0 ≤ E u := by
  unfold E; have := le_R u; have : (u : ℝ) ≤ (P u).card := by exact_mod_cast this
  linarith

lemma E_le (u : ℕ) : E u ≤ ((u : ℝ) + 1) ^ 2 := by
  unfold E
  have : (P u).card ≤ (u + 1) * (u + 1) := by
    calc (P u).card ≤ (range (u + 1) ×ˢ range (u + 1)).card := by
          apply card_le_card
          intro p hp
          obtain ⟨_, _, _, _, h5⟩ := mem_P.mp hp
          simp only [mem_product, mem_range]; omega
      _ = _ := by simp
  have h : ((P u).card : ℝ) ≤ ((u : ℝ) + 1) * ((u : ℝ) + 1) := by exact_mod_cast this
  nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]

lemma summable_poly (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n := by
  have := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one k (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos h0]))
  refine (this.mul_left r⁻¹).congr fun n => ?_
  push_cast
  rw [pow_succ]
  field_simp

/-- `f(z) = ∑ z^a`. -/
noncomputable def Ff (z : ℂ) : ℂ := ∑' n : ℕ, (fA n : ℂ) * z ^ n

/-- `∑ E(n) z^n`. -/
noncomputable def Hf (z : ℂ) : ℂ := ∑' n : ℕ, (E n : ℂ) * z ^ n

lemma fA_nonneg (n : ℕ) : 0 ≤ fA n := by unfold fA; split_ifs <;> norm_num
lemma fA_le_one (n : ℕ) : fA n ≤ 1 := by unfold fA; split_ifs <;> norm_num

lemma summable_Ff {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n : ℕ => ‖(fA n : ℂ) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (fA_nonneg n)]
  exact mul_le_of_le_one_left (by positivity) (fA_le_one n)

lemma summable_Hf {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n : ℕ => ‖(E n : ℂ) * z ^ n‖ := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have : z = 0 := norm_eq_zero.mp h0.symm
    have hn' : n ≠ 0 := by simpa using hn
    simp [this, hn']
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (summable_poly 2 h0 hz)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (E_nonneg n)]
    exact mul_le_mul_of_nonneg_right (E_le n) (by positivity)

lemma dd_nonneg (n : ℕ) : 0 ≤ dd n := by unfold dd; split_ifs; exact fA_nonneg _; norm_num
lemma dd_le_one (n : ℕ) : dd n ≤ 1 := by unfold dd; split_ifs; exact fA_le_one _; norm_num

/-- The generating-function identity `f² + f(z²) = 2(1-z)H + 2/(1-z)`. -/
theorem ident {z : ℂ} (hz : ‖z‖ < 1) :
    Ff z ^ 2 + Ff (z ^ 2) = 2 * (1 - z) * Hf z + 2 / (1 - z) := by
  have hz1 : (1 - z) ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  have sf := summable_Ff hz
  have sg : Summable fun n : ℕ => ‖z ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  -- f(z)^2
  have e : ∀ n, ∑ kl ∈ antidiagonal n, (fA kl.1 : ℂ) * z ^ kl.1 * ((fA kl.2 : ℂ) * z ^ kl.2)
      = (cc n : ℂ) * z ^ n := by
    intro n
    unfold cc; push_cast; rw [sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  have hcn : Summable fun n => ‖(cc n : ℂ) * z ^ n‖ := by
    have := summable_norm_sum_mul_antidiagonal_of_summable_norm sf sf
    simpa only [e] using this
  have hc : HasSum (fun n => (cc n : ℂ) * z ^ n) (Ff z ^ 2) := by
    have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sf sf
    simp_rw [e] at this
    rw [sq, Ff, this]
    exact hcn.of_norm.hasSum
  -- f(z^2)
  have hdn : Summable fun n => ‖(dd n : ℂ) * z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg z) hz)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (dd_nonneg n)]
    exact mul_le_of_le_one_left (by positivity) (dd_le_one n)
  have hd : HasSum (fun n => (dd n : ℂ) * z ^ n) (Ff (z ^ 2)) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by simpa using h
    have := hinj.tsum_eq (f := fun m => (dd m : ℂ) * z ^ m) (by
      intro m hm
      by_cases h : Even m
      · obtain ⟨k, hk⟩ := h; exact ⟨k, by simp only; omega⟩
      · exfalso; apply hm; simp [dd, h])
    have h2 : Ff (z ^ 2) = ∑' m, (dd m : ℂ) * z ^ m := by
      rw [← this, Ff]
      refine tsum_congr fun n => ?_
      simp [dd, pow_mul]
    rw [h2]; exact hdn.of_norm.hasSum
  have hT : HasSum (fun n => ((cc n + dd n : ℝ) : ℂ) * z ^ n) (Ff z ^ 2 + Ff (z ^ 2)) := by
    convert hc.add hd using 2 with n
    push_cast; ring
  have hTn : Summable fun n => ‖((cc n + dd n : ℝ) : ℂ) * z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hcn.add hdn)
    push_cast
    rw [add_mul]; exact norm_add_le _ _
  -- partial sums
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hTn sg
  have hconv : ∀ n, ∑ kl ∈ antidiagonal n, ((cc kl.1 + dd kl.1 : ℝ) : ℂ) * z ^ kl.1 * z ^ kl.2
      = ((∑ m ∈ range (n + 1), (cc m + dd m) : ℝ) : ℂ) * z ^ n := by
    intro n
    have : ∀ kl ∈ antidiagonal n, ((cc kl.1 + dd kl.1 : ℝ) : ℂ) * z ^ kl.1 * z ^ kl.2
        = ((cc kl.1 + dd kl.1 : ℝ) : ℂ) * z ^ n := by
      intro kl hkl
      rw [HasAntidiagonal.mem_antidiagonal] at hkl
      rw [mul_assoc, ← pow_add, hkl]
    rw [sum_congr rfl this, ← sum_mul]
    congr 1
    push_cast
    exact_mod_cast Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k _ => cc k + dd k) n
  simp_rw [hconv, partial_T] at hprod
  rw [hT.tsum_eq, tsum_geometric_of_norm_lt_one hz] at hprod
  have hH : HasSum (fun n => (E n : ℂ) * z ^ n) (Hf z) := (summable_Hf hz).of_norm.hasSum
  have hN := hasSum_coe_mul_geometric_of_norm_lt_one hz
  have hg := hasSum_geometric_of_norm_lt_one hz
  have hsum := ((hH.mul_left 2).add (hN.mul_left 2)).add (hg.mul_left 2)
  have hsum2 : HasSum (fun n => ((2 * E n + 2 * n + 2 : ℝ) : ℂ) * z ^ n)
      (2 * Hf z + 2 * (z / (1 - z) ^ 2) + 2 * (1 - z)⁻¹) := by
    have hfun : (fun n : ℕ => ((2 * E n + 2 * n + 2 : ℝ) : ℂ) * z ^ n) =
        fun b : ℕ => 2 * ((E b : ℂ) * z ^ b) + 2 * ((b : ℂ) * z ^ b) + 2 * z ^ b := by
      funext n; push_cast; ring
    rw [hfun]; exact hsum
  rw [hsum2.tsum_eq] at hprod
  field_simp at hprod ⊢
  linear_combination hprod

/-- `∑_{j<k} ρ^(2j)`. -/
noncomputable def w (ρ : ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, ρ ^ (2 * j)

/-- Terms in the window `(n - W, n]`. -/
noncomputable def U (W n : ℕ) : Finset ℕ := (range (n + 1)).filter fun b => b ∈ A ∧ n < b + W

/-- Number of terms in the window `(n - W, n]`. -/
noncomputable def Mw (W n : ℕ) : ℝ := (U W n).card

lemma Mw_eq (W n : ℕ) :
    ∑ kl ∈ antidiagonal n, fA kl.1 * (if kl.2 < W then (1 : ℝ) else 0) = Mw W n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold Mw U
  rw [← sum_boole]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  simp only [fA]
  by_cases h1 : k ∈ A <;> by_cases h2 : n - k < W <;> simp [h1, h2] <;> omega

lemma Mw_le (W n : ℕ) : Mw W n ≤ (n : ℝ) + 1 := by
  unfold Mw U
  have : ((range (n + 1)).filter fun b => b ∈ A ∧ n < b + W).card ≤ n + 1 :=
    (card_filter_le _ _).trans (by simp)
  exact_mod_cast this

lemma Mw_nonneg (W n : ℕ) : 0 ≤ Mw W n := Nat.cast_nonneg _

/-- `f(ρ²)`. -/
noncomputable def fr (ρ : ℝ) : ℝ := ∑' n : ℕ, fA n * ρ ^ (2 * n)
lemma summable_fr {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable fun n : ℕ => fA n * ρ ^ (2 * n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (fA_nonneg n) (by positivity)) (fun n => ?_)
    (summable_geometric_of_lt_one (r := ρ ^ 2) (by positivity) (by nlinarith))
  rw [pow_mul]
  exact mul_le_of_le_one_left (by positivity) (fA_le_one n)

lemma hasSum_Mw {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) :
    HasSum (fun n => Mw W n * ρ ^ (2 * n)) (fr ρ * w ρ W) := by
  have sf := summable_fr h0 h1
  have hsupp : ∀ l ∉ range W, (if l < W then (1 : ℝ) else 0) * ρ ^ (2 * l) = 0 := by
    intro l hl; rw [mem_range] at hl; simp [hl]
  have sg : Summable fun l : ℕ => (if l < W then (1 : ℝ) else 0) * ρ ^ (2 * l) :=
    summable_of_ne_finset_zero hsupp
  have sfn : Summable fun n : ℕ => ‖fA n * ρ ^ (2 * n)‖ := by
    simpa [Real.norm_of_nonneg, mul_nonneg, fA_nonneg] using sf.norm
  have sgn : Summable fun n : ℕ => ‖(if n < W then (1 : ℝ) else 0) * ρ ^ (2 * n)‖ := sg.norm
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sfn sgn
  have e : ∀ n, ∑ kl ∈ antidiagonal n,
      fA kl.1 * ρ ^ (2 * kl.1) * ((if kl.2 < W then (1 : ℝ) else 0) * ρ ^ (2 * kl.2))
      = Mw W n * ρ ^ (2 * n) := by
    intro n
    rw [← Mw_eq, sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, mul_add, pow_add]; ring
  simp_rw [e] at hprod
  have hw : ∑' l : ℕ, (if l < W then (1 : ℝ) else 0) * ρ ^ (2 * l) = w ρ W := by
    rw [tsum_eq_sum hsupp, w]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl; simp [hl]
  rw [hw] at hprod
  have hsn := summable_norm_sum_mul_antidiagonal_of_summable_norm sfn sgn
  simp_rw [e] at hsn
  rw [fr]
  rw [hprod]
  exact hsn.of_norm.hasSum

lemma integral_exp_int (k : ℤ) :
    ∫ θ in (-π)..π, Complex.exp (k * θ * I) = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · subst hk; simp; ring
  · have hc : ((k : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have : ∀ θ : ℝ, Complex.exp (k * θ * I) = Complex.exp (((k : ℂ) * I) * θ) := fun θ => by ring_nf
    simp_rw [this]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k : ℂ) * I * π) = Complex.exp ((k : ℂ) * I * ((-π : ℝ) : ℂ)) := by
      have a1 : (k : ℂ) * I * π = (k * π : ℝ) * I := by push_cast; ring
      have a2 : (k : ℂ) * I * ((-π : ℝ) : ℂ) = ((-(k * π)) : ℝ) * I := by push_cast; ring
      rw [a1, a2, Complex.exp_mul_I, Complex.exp_mul_I]
      have hs : Real.sin (k * π) = 0 := Real.sin_int_mul_pi k
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      rw [← Complex.ofReal_sin, hs]; simp
    rw [h1]; simp



/-- Power series on the unit circle with coefficients `c`. -/
noncomputable def ps (c : ℕ → ℂ) (θ : ℝ) : ℂ := ∑' n : ℕ, c n * Complex.exp (n * θ * I)

lemma norm_exp_mul_I (x : ℝ) : ‖Complex.exp (x * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma ps_term_bound (c : ℕ → ℂ) (n : ℕ) (θ : ℝ) : ‖c n * Complex.exp (n * θ * I)‖ = ‖c n‖ := by
  have : ((n : ℂ) * θ * I) = ((n * θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [norm_mul, this, norm_exp_mul_I, mul_one]

lemma continuous_ps {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖) : Continuous (ps c) := by
  unfold ps
  refine continuous_tsum (fun n => ?_) hc (fun n θ => (ps_term_bound c n θ).le)
  fun_prop

/-- Parseval for absolutely summable coefficients. -/
theorem parseval {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, ‖ps c θ‖ ^ 2 = ∑' n, ‖c n‖ ^ 2 := by
  set F : ℕ × ℕ → ℝ → ℂ := fun p θ =>
    (c p.1 * (starRingEnd ℂ) (c p.2)) * Complex.exp (((p.1 : ℤ) - p.2 : ℤ) * θ * I) with hF
  have hpt : ∀ θ : ℝ, ((‖ps c θ‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℕ × ℕ, F p θ := by
    intro θ
    have h1 : ((‖ps c θ‖ ^ 2 : ℝ) : ℂ) = ps c θ * (starRingEnd ℂ) (ps c θ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    have hconj : (starRingEnd ℂ) (ps c θ) = ∑' n : ℕ, (starRingEnd ℂ) (c n) * Complex.exp (-(n * θ) * I) := by
      unfold ps
      rw [Complex.conj_tsum]
      refine tsum_congr fun n => ?_
      rw [map_mul, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal]
    rw [hconj]
    have s1 : Summable fun n : ℕ => ‖c n * Complex.exp (n * θ * I)‖ := by
      exact hc.congr fun n => (ps_term_bound c n θ).symm
    have s2 : Summable fun n : ℕ => ‖(starRingEnd ℂ) (c n) * Complex.exp (-(n * θ) * I)‖ := by
      refine hc.congr fun n => ?_
      have : (-(n : ℂ) * θ * I) = ((-(n * θ) : ℝ) : ℂ) * I := by push_cast; ring
      rw [norm_mul, Complex.norm_conj, show (-(n * θ : ℂ) * I) = ((-(n * θ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_mul_I, mul_one]
    unfold ps
    rw [tsum_mul_tsum_of_summable_norm s1 s2]
    refine tsum_congr fun p => ?_
    simp only [hF]
    have : Complex.exp (((p.1 : ℤ) - p.2 : ℤ) * θ * I) = Complex.exp (p.1 * θ * I) * Complex.exp (-(p.2 * θ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  have hcont : ∀ p : ℕ × ℕ, Continuous (F p) := fun p => by simp only [hF]; fun_prop
  have hint : ∀ p : ℕ × ℕ, Integrable (F p) (volume.restrict (Set.Ioc (-π) π)) :=
    fun p => (hcont p).integrableOn_Ioc
  have hnormF : ∀ p : ℕ × ℕ, ∀ θ, ‖F p θ‖ = ‖c p.1‖ * ‖c p.2‖ := by
    intro p θ
    simp only [hF]
    rw [norm_mul, norm_mul, Complex.norm_conj,
      show (((p.1 : ℤ) - p.2 : ℤ) * θ * I : ℂ) = ((((p.1 : ℤ) - p.2 : ℤ) * θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_mul_I, mul_one]
  have hsum : Summable fun p : ℕ × ℕ => ∫ θ in Set.Ioc (-π) π, ‖F p θ‖ := by
    have : ∀ p : ℕ × ℕ, ∫ θ in Set.Ioc (-π) π, ‖F p θ‖ = 2 * π * (‖c p.1‖ * ‖c p.2‖) := by
      intro p
      simp only [hnormF, setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
      ring_nf
    simp_rw [this]
    exact (summable_mul_of_summable_norm (f := fun n => ‖c n‖) (g := fun n => ‖c n‖)
      (by simpa using hc) (by simpa using hc)).mul_left _
  have h2 := integral_tsum_of_summable_integral_norm hint hsum
  have hval : ∀ p : ℕ × ℕ, ∫ θ in Set.Ioc (-π) π, F p θ =
      if p.1 = p.2 then ((2 * π * ‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro p
    simp only [hF]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hle, integral_exp_int]
    by_cases h : p.1 = p.2
    · have : ((p.1 : ℤ) - p.2 : ℤ) = 0 := by simp [h]
      rw [ite_eq_left this, ite_eq_left h, ← h]
      have : c p.1 * (starRingEnd ℂ) (c p.1) = ((‖c p.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this]; push_cast; ring
    · have : ((p.1 : ℤ) - p.2 : ℤ) ≠ 0 := by simpa [sub_eq_zero] using h
      rw [ite_eq_right this, ite_eq_right h]; simp
  have h3 : ∑' p : ℕ × ℕ, ∫ θ in Set.Ioc (-π) π, F p θ = ((2 * π * ∑' n, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hval]
    set g : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 then ((2 * π * ‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0 with hg
    have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun a b h => by simpa using h
    have := hinj.tsum_eq (f := g) (by
      intro p hp
      refine ⟨p.1, ?_⟩
      by_contra hne
      apply hp
      have : p.1 ≠ p.2 := fun h => hne (Prod.ext rfl h)
      simp [hg, this])
    rw [← this]
    simp only [hg, ite_true]
    rw [← Complex.ofReal_tsum, tsum_mul_left]
  have h4 : ((∫ θ in (-π)..π, ‖ps c θ‖ ^ 2 : ℝ) : ℂ) = ((2 * π * ∑' n, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_of_le hle, ← h2, h3]
  have h5 := Complex.ofReal_injective h4
  rw [h5]
  have : (2 * π) ≠ 0 := by positivity
  field_simp



/-- `S(z) = 1 + z + ... + z^(W-1)`. -/
noncomputable def Sf (W : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range W, z ^ j

/-- Coefficients of `(1 - z^W) H(z)`. -/
noncomputable def Esh (W u : ℕ) : ℝ := if W ≤ u then E (u - W) else 0

lemma Esh_nonneg (W u : ℕ) : 0 ≤ Esh W u := by
  unfold Esh; split_ifs; exact E_nonneg _; exact le_rfl

lemma Esh_le (W u : ℕ) : Esh W u ≤ ((u : ℝ) + 1) ^ 2 := by
  unfold Esh; split_ifs with h
  · refine (E_le _).trans ?_
    have : ((u - W : ℕ) : ℝ) ≤ u := by exact_mod_cast Nat.sub_le u W
    have h0 : (0 : ℝ) ≤ ((u - W : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · positivity

lemma FS_hasSum {z : ℂ} (hz : ‖z‖ < 1) (W : ℕ) :
    HasSum (fun n => (Mw W n : ℂ) * z ^ n) (Ff z * Sf W z) := by
  have sf := summable_Ff hz
  have hsupp : ∀ l ∉ range W, ((if l < W then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ l = 0 := by
    intro l hl; rw [mem_range] at hl; simp [hl]
  have sgn : Summable fun l : ℕ => ‖((if l < W then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ l‖ :=
    (summable_of_ne_finset_zero (s := range W) hsupp).norm
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sf sgn
  have e : ∀ n, ∑ kl ∈ antidiagonal n, (fA kl.1 : ℂ) * z ^ kl.1 *
      (((if kl.2 < W then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ kl.2) = (Mw W n : ℂ) * z ^ n := by
    intro n
    rw [← Mw_eq]; push_cast; rw [sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  simp_rw [e] at hprod
  have hs : ∑' l : ℕ, ((if l < W then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ l = Sf W z := by
    rw [tsum_eq_sum hsupp, Sf]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl; simp [hl]
  rw [hs] at hprod
  have hsn := summable_norm_sum_mul_antidiagonal_of_summable_norm sf sgn
  simp_rw [e] at hsn
  rw [Ff, hprod]
  exact hsn.of_norm.hasSum

lemma Delta_hasSum {z : ℂ} (hz : ‖z‖ < 1) (W : ℕ) :
    HasSum (fun u => ((E u - Esh W u : ℝ) : ℂ) * z ^ u) ((1 - z ^ W) * Hf z) := by
  have hH : HasSum (fun n => (E n : ℂ) * z ^ n) (Hf z) := (summable_Hf hz).of_norm.hasSum
  have hshift : HasSum (fun n => (Esh W (n + W) : ℂ) * z ^ (n + W)) (z ^ W * Hf z) := by
    have e : (fun n => (Esh W (n + W) : ℂ) * z ^ (n + W)) = fun n => z ^ W * ((E n : ℂ) * z ^ n) := by
      funext n
      simp only [Esh, le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel]
      ring
    rw [e]; exact hH.mul_left (z ^ W)
  have h2 : HasSum (fun u => (Esh W u : ℂ) * z ^ u) (z ^ W * Hf z) := by
    have := (hasSum_nat_add_iff (f := fun u => (Esh W u : ℂ) * z ^ u) (g := z ^ W * Hf z) W).mp hshift
    have h0 : ∑ i ∈ range W, (Esh W i : ℂ) * z ^ i = 0 :=
      sum_eq_zero fun i hi => by rw [mem_range] at hi; simp [Esh, not_le.mpr hi]
    rwa [h0, add_zero] at this
  have e1 : (fun u => ((E u - Esh W u : ℝ) : ℂ) * z ^ u) =
      fun u => (E u : ℂ) * z ^ u - (Esh W u : ℂ) * z ^ u := funext fun u => by push_cast; ring
  rw [e1, show (1 - z ^ W) * Hf z = Hf z - z ^ W * Hf z by ring]
  exact hH.sub h2

lemma ident_S {z : ℂ} (hz : ‖z‖ < 1) (W : ℕ) :
    Sf W z * Ff z ^ 2 = Sf W z * (2 / (1 - z) - Ff (z ^ 2)) + 2 * ((1 - z ^ W) * Hf z) := by
  have hz1 : (1 - z) ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  have h := ident hz
  have hS : (1 - z) * Sf W z = 1 - z ^ W := mul_neg_geom_sum z W
  rw [← hS]
  have : Ff z ^ 2 = 2 * (1 - z) * Hf z + 2 / (1 - z) - Ff (z ^ 2) := by rw [← h]; ring
  rw [this]; ring


/-- The point `ρ e^{iθ}` on the circle of radius `ρ`. -/
noncomputable def zc (ρ θ : ℝ) : ℂ := (ρ : ℂ) * Complex.exp (θ * I)

lemma norm_zc {ρ : ℝ} (h0 : 0 < ρ) (θ : ℝ) : ‖zc ρ θ‖ = ρ := by
  rw [zc, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg h0.le, mul_one]

lemma ps_eq (a : ℕ → ℂ) (ρ θ : ℝ) :
    ps (fun n => a n * (ρ : ℂ) ^ n) θ = ∑' n, a n * zc ρ θ ^ n := by
  unfold ps
  refine tsum_congr fun n => ?_
  rw [zc, mul_pow, ← Complex.exp_nat_mul]
  ring_nf

lemma one_sub_zc_ne {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (θ : ℝ) : (1 : ℂ) - zc ρ θ ≠ 0 := by
  intro h
  have : zc ρ θ = 1 := by linear_combination -h
  have := norm_zc h0 θ
  simp_all


lemma norm_coeff {ρ : ℝ} (h0 : 0 < ρ) (a : ℝ) (n : ℕ) : ‖(a : ℂ) * (ρ : ℂ) ^ n‖ = |a| * ρ ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le, Real.norm_eq_abs]

lemma norm_coeff_sq {ρ : ℝ} (h0 : 0 < ρ) (a : ℝ) (n : ℕ) :
    ‖(a : ℂ) * (ρ : ℂ) ^ n‖ ^ 2 = a ^ 2 * ρ ^ (2 * n) := by
  rw [norm_coeff h0, mul_pow, sq_abs, ← pow_mul, mul_comm n 2]

lemma sum_cM {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) :
    Summable fun n => ‖(Mw W n : ℂ) * (ρ : ℂ) ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (by
    simpa using summable_poly 1 h0 h1)
  rw [norm_coeff h0, abs_of_nonneg (Mw_nonneg W n)]
  simpa using mul_le_mul_of_nonneg_right (Mw_le W n) (by positivity : 0 ≤ ρ ^ n)

lemma sum_cD {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) :
    Summable fun u => ‖((E u - Esh W u : ℝ) : ℂ) * (ρ : ℂ) ^ u‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (summable_poly 2 h0 h1)
  rw [norm_coeff h0]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [abs_le]
  constructor
  · linarith [E_nonneg n, Esh_le W n]
  · linarith [E_le n, Esh_nonneg W n]

lemma cS_supp (ρ : ℝ) (W : ℕ) :
    ∀ n ∉ range W, ((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ) * (ρ : ℂ) ^ n = 0 := by
  intro n hn; rw [mem_range] at hn; simp [hn]

lemma sum_cS (ρ : ℝ) (W : ℕ) :
    Summable fun n => ‖((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ) * (ρ : ℂ) ^ n‖ :=
  (summable_of_ne_finset_zero (s := range W) (cS_supp ρ W)).norm

lemma ps_cM {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) (θ : ℝ) :
    ps (fun n => (Mw W n : ℂ) * (ρ : ℂ) ^ n) θ = Ff (zc ρ θ) * Sf W (zc ρ θ) := by
  rw [ps_eq (fun n => (Mw W n : ℂ))]
  exact (FS_hasSum (by rw [norm_zc h0]; exact h1) W).tsum_eq

lemma ps_cD {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) (θ : ℝ) :
    ps (fun u => ((E u - Esh W u : ℝ) : ℂ) * (ρ : ℂ) ^ u) θ = (1 - zc ρ θ ^ W) * Hf (zc ρ θ) := by
  rw [ps_eq (fun n => ((E n - Esh W n : ℝ) : ℂ))]
  exact (Delta_hasSum (by rw [norm_zc h0]; exact h1) W).tsum_eq

lemma ps_cS (ρ : ℝ) (W : ℕ) (θ : ℝ) :
    ps (fun n => ((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ) * (ρ : ℂ) ^ n) θ = Sf W (zc ρ θ) := by
  rw [ps_eq (fun n => ((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ)), tsum_eq_sum (s := range W)
    (by intro n hn; rw [mem_range] at hn; simp [hn]), Sf]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn; simp [hn]


lemma summable_Esq {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable fun u => E u ^ 2 * ρ ^ (2 * u) := by
  refine Summable.of_nonneg_of_le (fun n => by have := E_nonneg n; positivity) (fun n => ?_)
    (summable_poly 4 (r := ρ ^ 2) (by positivity) (by nlinarith))
  rw [pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc E n ^ 2 ≤ (((n : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ (E_nonneg n) (E_le n) 2
    _ = ((n : ℝ) + 1) ^ 4 := by ring

lemma norm_Sf_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) (θ : ℝ) : ‖Sf W (zc ρ θ)‖ ≤ W := by
  unfold Sf
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ range W, ‖zc ρ θ ^ j‖ ≤ 1 := fun j _ => by
    rw [norm_pow, norm_zc h0]; exact pow_le_one₀ h0.le h1.le
  simpa using sum_le_sum this

end Rosen954.Cluster
