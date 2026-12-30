import Fourier

/-!
Two-radius comparison for Rosen's count. The window and Parseval infrastructure
comes from Dominik-O22 as detailed in Fourier.lean. Subtraction is performed
before integrating the pole. The ordered diagonal is estimated in mean square.
-/
open MeasureTheory Complex Real Finset
open scoped Classical
noncomputable section
namespace Rosen954.Cluster

def Mean (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Continuous f ∧ (2 * π)⁻¹ * (∫ θ in (-π)..π, f θ) = x

namespace Mean
variable {f g : ℝ → ℝ} {a b : ℝ}

lemma add (hf : Mean f a) (hg : Mean g b) : Mean (fun θ => f θ + g θ) (a+b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [intervalIntegral.integral_add (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _),
    mul_add, hf.2, hg.2]

lemma sub (hf : Mean f a) (hg : Mean g b) : Mean (fun θ => f θ - g θ) (a-b) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [intervalIntegral.integral_sub (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _),
    mul_sub, hf.2, hg.2]

lemma scale (c : ℝ) (hf : Mean f a) : Mean (fun θ => c * f θ) (c*a) := by
  refine ⟨continuous_const.mul hf.1, ?_⟩
  rw [intervalIntegral.integral_const_mul, mul_left_comm, hf.2]

lemma le (hf : Mean f a) (hg : Mean g b) (h : ∀ θ, f θ ≤ g θ) : a ≤ b := by
  rw [← hf.2, ← hg.2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _) (fun θ _ => h θ)

end Mean

def energy (r : ℝ) := ∑' n, E n ^ 2 * r ^ (2*n)
def mass (r : ℝ) (W : ℕ) := ∑' n, Mw W n ^ 2 * r ^ (2*n)

variable {r s : ℝ}

lemma mean_series (h : 0 < r) (a : ℕ → ℝ) (f : ℝ → ℂ)
    (hs : Summable fun n => ‖(a n : ℂ) * (r : ℂ)^n‖)
    (he : ∀ θ, ps (fun n => (a n : ℂ) * (r : ℂ)^n) θ = f θ) :
    Mean (fun θ => ‖f θ‖^2) (∑' n, a n ^ 2 * r ^ (2*n)) := by
  rw [← funext he]
  refine ⟨(continuous_ps hs).norm.pow 2, ?_⟩
  rw [parseval hs]
  exact tsum_congr fun n => norm_coeff_sq h _ n

lemma mean_mass (h : 0 < r) (hr : r < 1) (W : ℕ) :
    Mean (fun θ => ‖Ff (zc r θ) * Sf W (zc r θ)‖^2) (mass r W) :=
  mean_series h _ _ (sum_cM h hr W) (ps_cM h hr W)

lemma mean_energy (h : 0 < r) (hr : r < 1) :
    Mean (fun θ => ‖Hf (zc r θ)‖^2) (energy r) := by
  apply mean_series h E
  · exact summable_Hf (by simpa [Real.norm_of_nonneg h.le])
  · exact ps_eq (fun n => (E n : ℂ)) r

lemma mean_S (h : 0 < r) (W : ℕ) :
    Mean (fun θ => ‖Sf W (zc r θ)‖^2) (w r W) := by
  have ha := mean_series h _ _ (sum_cS r W) (ps_cS r W)
  convert ha using 1
  symm
  rw [tsum_eq_sum (s := range W)]
  · unfold w
    refine sum_congr rfl fun n hn => ?_
    simp [mem_range.mp hn]
  · intro n hn
    simp [mem_range.mpr.mt hn]

lemma mean_pole (h : 0 < r) (hr : r < 1) :
    Mean (fun θ => ‖(1 - zc r θ)⁻¹‖^2) (1-r^2)⁻¹ := by
  have hr2 : r^2 < 1 := by nlinarith
  have m := mean_series h (fun _ => 1) (fun θ => (1 - zc r θ)⁻¹) (by
    simp only [norm_coeff h, abs_one, one_mul]
    exact summable_geometric_of_lt_one h.le hr) (by
      intro θ
      rw [ps_eq (fun _ => ((1:ℝ):ℂ))]
      simp only [ofReal_one, one_mul]
      exact tsum_geometric_of_norm_lt_one (by rw [norm_zc h]; exact hr))
  simp only [one_pow, one_mul, pow_mul r 2, tsum_geometric_of_lt_one (sq_nonneg r) hr2] at m
  exact m

lemma mean_diagonal (h : 0 < r) (hr : r < 1) :
    Mean (fun θ => ‖Ff (zc r θ ^ 2)‖^2) (fr (r^2)) := by
  have inj : Function.Injective (fun n : ℕ => 2 * n) := fun a b he => by simpa using he
  have m := mean_series h dd (fun θ => Ff (zc r θ ^ 2)) (by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one h.le hr)
    rw [norm_coeff h, abs_of_nonneg (dd_nonneg n)]
    exact mul_le_of_le_one_left (by positivity) (dd_le_one n)) (by
      intro θ
      rw [ps_eq (fun n => (dd n : ℂ)), ← inj.tsum_eq (f := fun m => (dd m : ℂ) * zc r θ ^ m) ?_]
      · unfold Ff
        exact tsum_congr fun n => by simp [dd, pow_mul]
      · intro m hm
        by_cases he : Even m
        · obtain ⟨k, hk⟩ := he
          exact ⟨k, by simp only; omega⟩
        · exact (hm (by simp [dd, he])).elim)
  convert m using 1
  rw [← inj.tsum_eq (f := fun m => dd m ^ 2 * r ^ (2*m)) ?_, fr]
  · refine tsum_congr fun n => ?_
    simp [dd, fA, pow_mul]
  · intro m hm
    by_cases he : Even m
    · obtain ⟨k, hk⟩ := he
      exact ⟨k, by simp only; omega⟩
    · exact (hm (by simp [dd, he])).elim

lemma power_diff {z y : ℂ} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) (W : ℕ) :
    ‖z^W-y^W‖ ≤ W * ‖z-y‖ := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [show z^(W+1)-y^(W+1) = z*(z^W-y^W) + (z-y)*y^W by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg y) hy))

def mainTerm (W : ℕ) (z : ℂ) := 2 * Sf W z ^ 2 * (1-z)⁻¹

lemma smooth_diff {z y : ℂ} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ez : 1-z ≠ 0) (ey : 1-y ≠ 0) (W : ℕ) (az : ‖Sf W z‖ ≤ W) (ay : ‖Sf W y‖ ≤ W) :
    ‖mainTerm W z - mainTerm W y‖ ≤
      5 * (W : ℝ)^2 * ‖z-y‖ * (‖(1-z)⁻¹‖^2 + ‖(1-y)⁻¹‖^2) := by
  have step : ‖(1-y)*(Sf W z - Sf W y)‖ ≤ 2 * W * ‖z-y‖ := by
    have e : (1-y)*(Sf W z - Sf W y) = (z-y)*Sf W z - (z^W-y^W) := by
      unfold Sf
      linear_combination mul_neg_geom_sum z W - mul_neg_geom_sum y W
    rw [e]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_left az (norm_nonneg (z-y)), power_diff hz hy W]
  let d := (1-y)*(Sf W z - Sf W y) * (Sf W z + Sf W y) + (z-y)*Sf W y ^ 2
  have hd : ‖d‖ ≤ 5 * (W : ℝ)^2 * ‖z-y‖ := by
    unfold d
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul (z-y), norm_pow]
    have hsum : ‖Sf W z + Sf W y‖ ≤ 2 * W := (norm_add_le _ _).trans (by linarith)
    have h1 := mul_le_mul step hsum (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ay 2) (norm_nonneg (z-y))
    linarith
  have he : mainTerm W z - mainTerm W y = d * (2 * (1-z)⁻¹ * (1-y)⁻¹) := by
    unfold mainTerm d
    field_simp
    ring
  rw [he, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  exact mul_le_mul hd (by nlinarith [sq_nonneg (‖(1-z)⁻¹‖ - ‖(1-y)⁻¹‖)]) (by positivity) (by positivity)

lemma young {a b t : ℝ} (ht : 0 < t) : 2*a*b ≤ t*a^2 + t⁻¹*b^2 := by
  apply le_of_mul_le_mul_left _ ht
  field_simp
  nlinarith [sq_nonneg (t*a-b)]

def loss (W : ℕ) (t : ℝ) (z : ℂ) :=
  2*t * ‖Sf W z‖^2 + (W^2/t) * ‖Ff (z^2)‖^2 + (4/t) * ‖Hf z‖^2

lemma deviation {z : ℂ} {t : ℝ} (ht : 0 < t) (hz : ‖z‖ < 1)
    (W : ℕ) (az : ‖Sf W z‖ ≤ W) :
    ‖(Ff z * Sf W z)^2 - mainTerm W z‖ ≤ loss W t z := by
  have he : (Ff z * Sf W z)^2 - mainTerm W z =
      2 * Sf W z * (1-z^W) * Hf z - Sf W z ^ 2 * Ff (z^2) := by
    unfold mainTerm
    have := ident_S hz W
    rw [div_eq_mul_inv] at this
    linear_combination Sf W z * this
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
  have hw : ‖1-z^W‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg z) hz.le (n := W)]
  have he₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * ‖Sf W z‖)) (norm_nonneg (Hf z))
  have he₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left az (norm_nonneg (Sf W z))) (norm_nonneg (Ff (z^2)))
  have he₃ := young (a := ‖Sf W z‖) (b := 2*‖Hf z‖) ht
  have he₄ := young (a := ‖Sf W z‖) (b := W*‖Ff (z^2)‖) ht
  unfold loss
  simp only [div_eq_mul_inv]
  linarith [mul_nonneg (mul_nonneg (norm_nonneg (Sf W z)) (Nat.cast_nonneg W)) (norm_nonneg (Ff (z^2)))]

lemma compare_norm (x y a b : ℂ) :
    ‖x‖^2 - ‖y‖^2 ≤ ‖a-b‖ + (‖x^2-a‖ + ‖y^2-b‖) := by
  rw [← norm_pow, ← norm_pow]
  linarith [norm_sub_norm_le (x^2) a, norm_sub_norm_le a b, norm_sub_norm_le b (y^2),
    norm_sub_rev b (y^2)]

def cost (W : ℕ) (t r : ℝ) :=
  2*t * w r W + (W^2/t) * fr (r^2) + (4/t) * energy r

lemma mean_loss (h : 0 < r) (hr : r < 1) (W : ℕ) (t : ℝ) :
    Mean (fun θ => loss W t (zc r θ)) (cost W t r) :=
  (((mean_S h W).scale (2*t)).add ((mean_diagonal h hr).scale (W^2/t))).add
    ((mean_energy h hr).scale (4/t))

theorem radial_upper (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1)
    (W : ℕ) {t : ℝ} (ht : 0 < t) :
    mass r W - mass s W ≤ 5 * (W : ℝ)^2 * (r-s) * ((1-r^2)⁻¹ + (1-s^2)⁻¹) +
      (cost W t r + cost W t s) := by
  have h := hs.trans_le hsr
  have hs' := hsr.trans_lt hr
  apply ((mean_mass h hr W).sub (mean_mass hs hs' W)).le
    ((((mean_pole h hr).add (mean_pole hs hs')).scale (5 * (W:ℝ)^2 * (r-s))).add
      ((mean_loss h hr W t).add (mean_loss hs hs' W t)))
  intro θ
  have az := norm_Sf_le h hr W θ
  have ay := norm_Sf_le hs hs' W θ
  have hz : ‖zc r θ‖ < 1 := (norm_zc h θ).trans_lt hr
  have hy : ‖zc s θ‖ < 1 := (norm_zc hs θ).trans_lt hs'
  have step := smooth_diff hz.le hy.le (one_sub_zc_ne h hr θ) (one_sub_zc_ne hs hs' θ) W az ay
  have he : ‖zc r θ - zc s θ‖ = r-s := by
    rw [zc, zc, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hsr)]
  rw [he] at step
  exact (compare_norm _ _ _ _).trans (add_le_add step
    (add_le_add (deviation ht hz W az) (deviation ht hy W ay)))

lemma summable_mass (h : 0 < r) (hr : r < 1) (W : ℕ) :
    Summable fun n => Mw W n ^ 2 * r ^ (2*n) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_poly 2 (r := r^2) (by positivity) (by nlinarith))
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Mw_nonneg W n) (Mw_le W n) 2) (by positivity)

theorem radial_lower (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1) (W : ℕ) :
    fr r * w r W - fr s * w s W ≤ mass r W - mass s W := by
  have h := hs.trans_le hsr
  have hs' := hsr.trans_lt hr
  rw [← (hasSum_Mw h hr W).tsum_eq, ← (hasSum_Mw hs hs' W).tsum_eq, mass, mass,
    ← (hasSum_Mw h hr W).summable.tsum_sub (hasSum_Mw hs hs' W).summable,
    ← (summable_mass h hr W).tsum_sub (summable_mass hs hs' W)]
  refine Summable.tsum_le_tsum (fun n => ?_)
    ((hasSum_Mw h hr W).summable.sub (hasSum_Mw hs hs' W).summable)
    ((summable_mass h hr W).sub (summable_mass hs hs' W))
  simp only [← mul_sub]
  have hc : Mw W n ≤ Mw W n ^ 2 := by
    unfold Mw
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (U W n).card
  exact mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hsr _))

end Rosen954.Cluster
