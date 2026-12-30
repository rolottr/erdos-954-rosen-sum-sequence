import Fourier

/-!
A moving-frequency sufficient condition for refuting the universal ε bound.
Ff includes the constant term 1. Its identity in Fourier.lean is from Dominik-O22.
-/
open Real Filter
noncomputable section
namespace Rosen954.Cluster

variable {X a C : ℝ}

lemma global_bound (H : Erdos954.erdos_954) (ha : 1/4 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, E n ≤ C * (1 + (n:ℝ)^a) := by
  obtain ⟨c,hc⟩ := (H (a-1/4) (by linarith)).bound
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  refine ⟨|c| + ((N:ℝ)+1)^2 + 1, by positivity, fun n => ?_⟩
  have hn := Real.rpow_nonneg (Nat.cast_nonneg n) a
  rcases le_or_gt N n with h|h
  · have Hn := hN n h
    change ‖(Erdos954.solutionCount n : ℝ) - n‖ ≤ c * ‖(n:ℝ)^((1:ℝ)/4 + (a-1/4))‖ at Hn
    rw [solutionCount_eq, show (1:ℝ)/4 + (a-1/4) = a by ring, Real.norm_of_nonneg hn] at Hn
    have hc' : E n ≤ c * (n:ℝ)^a := (le_abs_self _).trans Hn
    exact hc'.trans (mul_le_mul (by linarith [le_abs_self c, sq_nonneg ((N:ℝ)+1)])
      (by linarith) hn (by positivity))
  · have h' : (n:ℝ) ≤ N := by exact_mod_cast h.le
    have h₁ := (E_le n).trans (pow_le_pow_left₀ (by positivity)
      (by linarith : (n:ℝ)+1 ≤ (N:ℝ)+1) 2)
    exact h₁.trans ((le_add_of_nonneg_left (abs_nonneg c)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) (by linarith))))

lemma affine_power (hx : 1 < X) (ha : 0 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    1 + (n:ℝ)^a ≤ 2*X^a + (X^a/X)*n := by
  have hX : 0 < X := by linarith
  have h1 := Real.one_le_rpow hx.le ha
  rcases le_total (n:ℝ) X with h|h
  · linarith [Real.rpow_le_rpow (Nat.cast_nonneg n) h ha,
      show 0 ≤ X^a/X * n by positivity]
  · have hn : 1 ≤ (n:ℝ)/X := (le_div_iff₀ hX).mpr (by linarith)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hn ha'
    rw [Real.rpow_one, Real.div_rpow (Nat.cast_nonneg n) hX.le] at h₂
    have h₃ := (div_le_iff₀ (by positivity : 0 < X^a)).mp h₂
    rw [show (n:ℝ)/X * X^a = X^a/X * n by ring] at h₃
    linarith

lemma norm_error {z : ℂ} (hx : 1 < X) (hz : 1 - ‖z‖ = 1/X)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 < C)
    (hE : ∀ n : ℕ, E n ≤ C * (1 + (n:ℝ)^a)) :
    ‖Hf z‖ ≤ 3*C*X^a*X := by
  have hX : 0 < X := by linarith
  have hr : ‖z‖ < 1 := by linarith [show 0 < 1/X by positivity]
  have hnorm : ‖‖z‖‖ < 1 := by rwa [norm_norm]
  have g := summable_geometric_of_lt_one (norm_nonneg z) hr
  have gn : Summable (fun n : ℕ => (n:ℝ)*‖z‖^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  refine (norm_tsum_le_tsum_norm (summable_Hf hr)).trans ?_
  have h := (summable_Hf hr).tsum_le_tsum (fun n => show
    ‖(E n:ℂ)*z^n‖ ≤ (C*(2*X^a)) * ‖z‖^n + (C*(X^a/X)) * ((n:ℝ)*‖z‖^n) by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (E_nonneg n)]
      have := mul_le_mul_of_nonneg_right
        ((hE n).trans (mul_le_mul_of_nonneg_left (affine_power hx ha ha' n) hc.le))
        (by positivity : 0 ≤ ‖z‖^n)
      linarith)
    ((g.mul_left (C*(2*X^a))).add (gn.mul_left (C*(X^a/X))))
  rw [Summable.tsum_add (g.mul_left _) (gn.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one (norm_nonneg z) hr, tsum_coe_mul_geometric_of_norm_lt_one hnorm,
    hz, inv_div, div_one] at h
  apply h.trans
  calc
    _ ≤ C*(2*X^a)*X + C*(X^a/X)*(1/(1/X)^2) := by gcongr
    _ = _ := by field_simp; ring

lemma major_F {z : ℂ} (hz : ‖z‖ < 1) : ‖Ff (z^2)‖ ≤ ‖Ff (‖z‖:ℂ)‖ := by
  have h : ‖z^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have h₂ : Summable fun n : ℕ => fA n * ‖z‖^n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (fA_nonneg n) (by positivity))
      (fun n => mul_le_of_le_one_left (by positivity) (fA_le_one n))
      (summable_geometric_of_lt_one (norm_nonneg z) hz)
  have he : Ff (‖z‖:ℂ) = ((∑' n, fA n * ‖z‖^n : ℝ):ℂ) := by
    rw [Ff, Complex.ofReal_tsum]
    exact tsum_congr fun n => by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_of_nonneg
    (tsum_nonneg (fun n => mul_nonneg (fA_nonneg n) (by positivity)))]
  apply (norm_tsum_le_tsum_norm (summable_Ff h)).trans
  apply (summable_Ff h).tsum_le_tsum _ h₂
  intro n
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (fA_nonneg n)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [norm_nonneg z]) _) (fA_nonneg n)

lemma peak {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Ff z‖ ^ 2 ≤ 2*‖1-z‖*‖Hf z‖ + 2/‖1-z‖ + ‖Ff (z^2)‖ := by
  rw [← norm_pow, eq_sub_of_add_eq (ident hz)]
  apply (norm_sub_le _ _).trans

  refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
  rw [norm_mul, norm_mul, norm_div, Complex.norm_ofNat]

lemma diagonal_bound {z : ℂ} (hx : 1 < X) (hz : 1 - ‖z‖ = 1/X)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 < C)
    (hE : ∀ n : ℕ, E n ≤ C * (1 + (n:ℝ)^a)) :
    ‖Ff (z^2)‖ ≤ (6*C + 4)*X^((1:ℝ)/2) := by
  have hX : 0 < X := by linarith
  have hr : ‖z‖ < 1 := by linarith [show 0 < 1/X by positivity]
  let u := (‖z‖:ℂ)
  have he : ‖u‖ = ‖z‖ := by simp [u]
  have hu : ‖u‖ < 1 := he.trans_lt hr
  have hu' : ‖1-u‖ = 1/X := by
    rw [show 1-u = ((1-‖z‖:ℝ):ℂ) by simp [u], Complex.norm_real,
        Real.norm_of_nonneg (by linarith), hz]
  have h1 := peak hu
  have h2 := major_F hu
  rw [he] at h2
  rw [hu'] at h1
  have h3 := norm_error (z := u) hx (by rwa [he]) ha ha' hc hE
  have h4 : 2 * (1/X) * ‖Hf u‖ ≤ 6*C*X := by
    calc
      _ ≤ 2*(1/X) * (3*C*X^a*X) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 6*C*X^a := by field_simp; ring
      _ ≤ 6*C*X := mul_le_mul_of_nonneg_left (by
        simpa using Real.rpow_le_rpow_of_exponent_le hx.le ha') (by positivity)
  have h5 : 2/(1/X) = 2*X := by field_simp
  have h6 : ‖Ff u‖^2 ≤ (12*C+5)*X := by
    change ‖Ff (u^2)‖ ≤ ‖Ff u‖ at h2
    linarith [sq_nonneg (‖Ff u‖ - 1)]
  refine (major_F hr).trans ?_
  change ‖Ff u‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hX.le, show (1:ℝ)/2 * ((2:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one]
  exact h6.trans (mul_le_mul_of_nonneg_right (by nlinarith) hX.le)

/-- X is the reciprocal radial distance to the unit circle. The frequency may vary with X. -/
def MovingPeaks (η δ : ℝ) : Prop :=
  ∃ᶠ X : ℝ in atTop, ∃ z : ℂ, 1 - ‖z‖ = 1/X ∧
    X^(-1+η+δ) ≤ ‖1-z‖ ∧ ‖1-z‖ ≤ X^(-1/4-η-δ) ∧ X^(1-η) ≤ ‖Ff z‖^2

/-- Subtracting the pole relaxes the lower cutoff on |1-z|. -/
def ResidualPeaks (η δ : ℝ) : Prop :=
  ∃ᶠ X : ℝ in atTop, ∃ z : ℂ, 1 - ‖z‖ = 1/X ∧
    ‖1-z‖ ≤ X^(-1/4-η-δ) ∧ X^(1-η)/2 ≤ ‖Ff z ^ 2 - 2/(1-z)‖

theorem refute_of_residual_peaks {η δ : ℝ} (hd : 0 < δ) (hη : η < 1/2)
    (hp : ResidualPeaks η δ) :
    ¬ (Erdos954.erdos_954) := by
  intro H
  let ε := min (δ/2) (min (1/2-η) (1/4))
  have he : 0 < ε := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
  have hed : ε ≤ δ/2 := min_le_left _ _
  have hem : ε ≤ 1/2-η := (min_le_right _ _).trans (min_le_left _ _)
  have heu : ε ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  let a := 1/4+ε
  have ha : 1/4 < a := by unfold a; linarith
  have ha₀ : 0 ≤ a := by linarith
  have ha₁ : a ≤ 1 := by unfold a; linarith
  obtain ⟨C,hc,hE⟩ := global_bound H ha
  have ev := (tendsto_rpow_atTop he).eventually (eventually_gt_atTop (24*C+8))
  obtain ⟨X, ⟨z,hz,hu,hp'⟩,hx,hcX⟩ :=
    (hp.and_eventually ((eventually_gt_atTop 1).and ev)).exists
  change 24*C+8 < X^ε at hcX
  have hX : 0 < X := by linarith
  have hr : ‖z‖ < 1 := by linarith [show 0 < 1/X by positivity]
  let b := 1-η-ε
  have hb : 1/2 ≤ b := by unfold b; linarith
  have h₁ : 2*‖1-z‖*‖Hf z‖ ≤ 6*C*X^b := by
    calc
      _ ≤ 2 * X^(-1/4-η-δ) * (3*C*X^a*X) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
          (norm_error hx hz ha₀ ha₁ hc hE) (norm_nonneg _) (by positivity)
      _ = 6*C*X^(-1/4-η-δ+a+1) := by
        rw [Real.rpow_add hX _ 1, Real.rpow_add hX _ a, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx.le (by unfold a b; linarith)) (by positivity)
  have h₂ : ‖Ff z ^ 2 - 2/(1-z)‖ ≤ 2*‖1-z‖*‖Hf z‖ + ‖Ff (z^2)‖ := by
    rw [show Ff z ^ 2 - 2/(1-z) = 2*(1-z)*Hf z - Ff (z^2) by
      linear_combination ident hr]
    exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul, Complex.norm_ofNat])
  have h₃ := (diagonal_bound hx hz ha₀ ha₁ hc hE).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le hb) (by positivity))
  have heq : X^(1-η) = X^ε * X^b := by
    rw [← Real.rpow_add hX]; congr 1; unfold b; ring
  rw [heq] at hp'
  linarith only [hp',h₁,h₂,h₃,mul_lt_mul_of_pos_right hcX (by positivity : 0 < X^b)]

theorem refute_of_moving_peaks {η δ : ℝ} (hd : 0 < δ) (hp : MovingPeaks η δ) :
    ¬ (Erdos954.erdos_954) := by
  have hη : η < 1/2 := by
    obtain ⟨X, ⟨z,_,hl,hu,_⟩,hx⟩ := (hp.and_eventually (eventually_gt_atTop 1)).exists
    have h : -1+η+δ ≤ -1/4-η-δ := le_of_not_gt fun h =>
      (Real.rpow_lt_rpow_of_exponent_lt hx h).not_ge (hl.trans hu)
    linarith
  apply refute_of_residual_peaks hd hη
  have ev := (tendsto_rpow_atTop hd).eventually (eventually_gt_atTop 4)
  refine (hp.and_eventually ((eventually_gt_atTop 1).and ev)).mono ?_
  rintro X ⟨⟨z,hz,hl,hu,hf⟩,hx,hc⟩
  refine ⟨z,hz,hu,?_⟩
  have hX : 0 < X := by linarith
  change 4 < X^δ at hc
  have small : 2 / ‖1-z‖ ≤ X^(1-η)/2 := by
    calc
      _ ≤ 2/X^(-1+η+δ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hl
      _ = 2*(X^(1-η)/X^δ) := by
        rw [show -1+η+δ = -(1-η)+δ by ring, Real.rpow_add hX, Real.rpow_neg hX.le]
        field_simp
      _ ≤ _ := by
        field_simp
        nlinarith [mul_pos (sub_pos.mpr hc) (by positivity : 0 < X^(1-η))]
  have hn := norm_sub_norm_le (Ff z ^ 2) (2/(1-z))
  rw [norm_pow, norm_div, Complex.norm_ofNat] at hn
  linarith

end Rosen954.Cluster
