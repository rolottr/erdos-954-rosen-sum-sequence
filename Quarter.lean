import Radial

/-!
Quantitative fourth-root lower bound for the unordered Rosen excess.
The energy at radius r is the sum of E(n)^2 r^(2n).
-/
open Real Finset Filter
noncomputable section
namespace Rosen954.Cluster

variable {r s T : ℝ}

lemma fr_nonneg (h : 0 ≤ r) : 0 ≤ fr r :=
  tsum_nonneg fun n => mul_nonneg (fA_nonneg n) (by positivity)

lemma fr_mono (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1) : fr s ≤ fr r :=
  Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsr _)
    (fA_nonneg n)) (summable_fr hs (hsr.trans_lt hr)) (summable_fr (hs.trans_le hsr) hr)

lemma energy_mono (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1) : energy s ≤ energy r :=
  Summable.tsum_le_tsum (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsr _)
    (sq_nonneg _)) (summable_Esq hs (hsr.trans_lt hr)) (summable_Esq (hs.trans_le hsr) hr)

lemma real_F (r : ℝ) : Ff ((r:ℂ)^2) = (fr r : ℂ) := by
  rw [Ff, fr, Complex.ofReal_tsum]
  exact tsum_congr fun n => by push_cast; rw [pow_mul]

lemma real_bounds (h : 0 < r) (hr : r < 1) :
    2 * (1-r^2)⁻¹ ≤ fr r ^ 2 + fr r ∧
    fr r ^ 2 ≤ 2 * (1-r^2) * energy r + 2 + 2 * (1-r^2)⁻¹ := by
  have hr₂ : r^2 < 1 := by nlinarith
  have hz : ‖(r:ℂ)^2‖ < 1 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg h.le]; exact hr₂
  let L := ∑' n, E n * (r^2)^n
  have hL : Hf ((r:ℂ)^2) = (L:ℂ) := by
    unfold Hf L
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n => by push_cast; rfl
  have hL0 : 0 ≤ L := tsum_nonneg fun n => mul_nonneg (E_nonneg n) (by positivity)
  have hLs : Summable fun n => E n * (r^2)^n := by
    have := summable_Hf hz
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h.le,
      Real.norm_of_nonneg (E_nonneg _)] at this
    exact this
  have hL1 : L ≤ energy r + (1-r^2)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (sq_nonneg r) hr₂, energy,
      ← (summable_Esq h hr).tsum_add (summable_geometric_of_lt_one (sq_nonneg r) hr₂)]
    apply hLs.tsum_le_tsum _ ((summable_Esq h hr).add (summable_geometric_of_lt_one (sq_nonneg r) hr₂))
    intro n
    rw [pow_mul]
    nlinarith [mul_nonneg (sq_nonneg (E n - 1)) (show 0 ≤ (r^2)^n by positivity),
      mul_nonneg (sq_nonneg (E n)) (show 0 ≤ (r^2)^n by positivity)]
  have he := ident hz
  rw [real_F, show ((r:ℂ)^2)^2 = (((r^2:ℝ):ℂ))^2 by push_cast; rfl, real_F, hL] at he
  have he' : fr r ^ 2 + fr (r^2) = 2 * (1-r^2) * L + 2 * (1-r^2)⁻¹ := by
    apply Complex.ofReal_injective
    push_cast
    rwa [div_eq_mul_inv] at he
  have hh : 0 < 1-r^2 := by linarith
  constructor
  · linarith [fr_mono (sq_pos_of_pos h) (by nlinarith : r^2 ≤ r) hr, mul_nonneg hh.le hL0]
  · have := mul_le_mul_of_nonneg_left hL1 hh.le
    rw [mul_add, mul_inv_cancel₀ hh.ne'] at this
    linarith [fr_nonneg (sq_nonneg r)]

lemma w_le (h : 0 < r) (hr : r < 1) (W : ℕ) : w r W ≤ W := by
  have he : ∀ i ∈ range W, r^(2*i) ≤ 1 := fun i _ => pow_le_one₀ h.le hr.le
  simpa [w] using sum_le_sum he

lemma w_lower (W : ℕ) (hT : 100 ≤ T) (hW : (W:ℝ) ≤ T) (e : r^2 = 1 - 1/T^2) :
    (W:ℝ)/2 ≤ w r W := by
  have h : 0 < T := by linarith
  have hinv : 1/T^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have he : ∀ j ∈ range W, (1:ℝ)/2 ≤ r^(2*j) := by
    intro j hj
    rw [pow_mul, e, sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -(1/T^2)) j)
    have hj' : (j:ℝ) < W := by exact_mod_cast mem_range.mp hj
    field_simp
    nlinarith
  simpa [w, div_eq_mul_inv] using sum_le_sum he

lemma cost_le (h : 0 < r) (hr : r < 1) (W : ℕ) (hT : 0 < T)
    (hf : fr r ≤ 2*T) (he : energy r ≤ T^3/10^14) :
    cost W (T/100) r ≤ 2*(T/100)*W + 200*(W:ℝ)^2 + T^2/10^11 := by
  have hf' := (fr_mono (sq_pos_of_pos h) (by nlinarith : r^2 ≤ r) hr).trans hf
  unfold cost
  apply add_le_add
  · apply add_le_add (mul_le_mul_of_nonneg_left (w_le h hr W) (by positivity))
    calc
      _ ≤ ((W:ℝ)^2/(T/100)) * (2*T) := mul_le_mul_of_nonneg_left hf' (by positivity)
      _ = _ := by field_simp; ring
  · calc
      _ ≤ (4/(T/100)) * (T^3/10^14) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = T^2 / 250000000000 := by field_simp; ring
      _ ≤ _ := by linarith [sq_nonneg T]

lemma radius (hT : 100 ≤ T) {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 1024) :
    let r := √(1 - b/T^2)
    1/2 < r ∧ r < 1 ∧ r^2 = 1 - b/T^2 ∧ (1-r^2)⁻¹ = T^2/b := by
  have ht : 0 < T := by linarith
  have hi : b/T^2 < 3/4 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have he := Real.sq_sqrt (by linarith : 0 ≤ 1 - b/T^2)
  have hp : 0 < b/T^2 := by
    have : 0 < b := by linarith
    positivity
  dsimp only
  refine ⟨by nlinarith [Real.sqrt_nonneg (1-b/T^2)], by nlinarith, he, ?_⟩
  rw [he, sub_sub_cancel, inv_div]

lemma small_correction (hT : 100 ≤ T) (h : 0 < r) (hr : r < 1)
    (e : 1-r^2 ≤ 1024/T^2) (he : energy r ≤ T^3/10^14) :
    fr r ^ 2 ≤ T^2/1024 + 2 * (1-r^2)⁻¹ := by
  apply (real_bounds h hr).2.trans
  have ht : 0 < T := by linarith
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-r^2 by nlinarith)
  have h2 := mul_le_mul_of_nonneg_right e (show 0 ≤ T^3/10^14 by positivity)
  have h3 : 1024/T^2 * (T^3/10^14) = (1024/10^14)*T := by field_simp
  nlinarith only [h1,h2,h3,hT,sq_nonneg (T-100)]

set_option maxHeartbeats 800000 in
theorem energy_lower (W : ℕ) (hw : 0 < W) (hTW : T = 10^6 * (W:ℝ)) :
    T^3 / 10^14 < energy (√(1 - 1/T^2)) := by
  have hw' : (1:ℝ) ≤ W := by exact_mod_cast hw
  have hT : 100 ≤ T := by linarith
  have ht : 0 < T := by linarith
  let r := √(1 - 1/T^2)
  let s := √(1 - 1024/T^2)
  obtain ⟨hr₁, hr, er, ir⟩ := radius hT (b := 1) le_rfl (by norm_num)
  obtain ⟨hs₁, hs, es, isq⟩ := radius hT (by norm_num : (1:ℝ) ≤ 1024) le_rfl
  change 1/2 < r at hr₁
  change 1/2 < s at hs₁
  have hr₀ : 0 < r := by linarith
  have hs₀ : 0 < s := by linarith
  have e₁ : r^2 = 1 - 1/T^2 := er
  have e₂ : s^2 = 1 - 1024/T^2 := es
  have hi : 0 < 1/T^2 := by positivity
  have idiv : 1024/T^2 = 1024 * (1/T^2) := by ring
  have hsr : s ≤ r := by nlinarith only [e₁,e₂,hi,idiv,hr₀,hs₀]
  have hd : r-s ≤ 1024/T^2 := by
    nlinarith only [e₁,e₂,hi,mul_nonneg (sub_nonneg.mpr hsr) (show 0 ≤ r+s-1 by linarith)]
  have ie : (1-r^2)⁻¹ = T^2 := by rw [ir, div_one]
  have ie' : (1-s^2)⁻¹ = T^2/1024 := isq
  by_contra! hsmall
  have he : energy r ≤ T^3/10^14 := hsmall
  have he' := (energy_mono hs₀ hsr hr).trans he
  have fr₀ := fr_nonneg hr₀.le
  have fs₀ := fr_nonneg hs₀.le
  have hrF := small_correction hT hr₀ hr (by linarith) he
  have hsF := small_correction hT hs₀ hs (by linarith) he'
  have hrL := (real_bounds hr₀ hr).1
  rw [ie] at hrF hrL
  rw [ie'] at hsF
  have hfr : T/2 ≤ fr r := by nlinarith only [fr₀,hrL,hT]
  have hfr' : fr r ≤ 2*T := by nlinarith only [hrF,ht]
  have hfs : fr s ≤ T/8 := by nlinarith only [hsF,ht]
  have hl := mul_le_mul hfr (w_lower W hT (by linarith) e₁)
    (by positivity) fr₀
  have hu := mul_le_mul (w_le hs₀ hs W) hfs fs₀ (by positivity)
  have step := (radial_lower hs₀ hsr hr W).trans
    (radial_upper hs₀ hsr hr W (by positivity : 0 < T/100))
  rw [ie, ie'] at step
  have main : 5 * (W:ℝ)^2 * (r-s) * (T^2+T^2/1024) ≤ 10240*(W:ℝ)^2 := by
    calc
      _ ≤ 5 * (W:ℝ)^2 * (1024/T^2) * (T^2+T^2/1024) := by gcongr
      _ = 5125 * (W:ℝ)^2 := by field_simp; ring
      _ ≤ _ := by linarith [sq_nonneg (W:ℝ)]
  have cr := cost_le hr₀ hr W ht hfr' he
  have cs := cost_le hs₀ hs W ht (by linarith) he'
  have gap : T^2 = 10^6 * (W:ℝ)*T := by rw [← hTW]; ring
  have gap' : (W:ℝ)*T = 10^6 * (W:ℝ)^2 := by rw [hTW]; ring
  linarith only [step, hl, hu, cr, cs, main, gap, gap', sq_pos_of_pos ht]

lemma energy_upper (hT : 100 ≤ T) (h : 0 < r) (hr : r < 1)
    (hi : (1-r^2)⁻¹ = T^2)
    (hen : ∀ n : ℕ, E n ^ 2 ≤ T/10^15 + (1/(10^15*T))*n) :
    energy r ≤ T^3 / 10^14 := by
  have ht : 0 < T := by linarith
  have hr₂ : r^2 < 1 := by nlinarith
  have hnorm : ‖r^2‖ < 1 := by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have g := summable_geometric_of_lt_one (sq_nonneg r) hr₂
  have gn : Summable (fun n : ℕ => (n:ℝ)*(r^2)^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hh := (summable_Esq h hr).tsum_le_tsum (fun n => show
    E n ^ 2 * r^(2*n) ≤ T/10^15 * (r^2)^n + (1/(10^15*T)) * ((n:ℝ) * (r^2)^n) by
      rw [pow_mul, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (hen n) (by positivity))
    ((g.mul_left (T/10^15)).add (gn.mul_left (1/(10^15*T))))
  rw [Summable.tsum_add (g.mul_left _) (gn.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one (sq_nonneg r) hr₂, tsum_coe_mul_geometric_of_norm_lt_one hnorm,
    div_eq_mul_inv (r^2), ← inv_pow, hi] at hh
  apply hh.trans
  calc
    _ ≤ T/10^15 * T^2 + (1/(10^15*T)) * (1 * (T^2)^2) := by gcongr
    _ = T^3/500000000000000 := by field_simp; ring
    _ ≤ _ := by linarith [show 0 < T^3 by positivity]

theorem fourth_power : ∃ᶠ n : ℕ in atTop, (n:ℝ) ≤ 10^30 * E n ^ 4 := by
  by_contra hf
  obtain ⟨N,hn⟩ := eventually_atTop.1 (not_frequently.mp hf)
  obtain ⟨W, hw⟩ := exists_nat_gt (10^15 * ((N:ℝ)+1)^4 + 100)
  let T : ℝ := 10^6 * (W:ℝ)
  have hc : 0 ≤ ((N:ℝ)+1)^4 := by positivity
  have hw' : 0 < W := by exact_mod_cast (show (0:ℝ) < W by linarith)
  have hT : 100 ≤ T := by unfold T; linarith
  have ht : 0 < T := by linarith
  obtain ⟨hr₁, hr, _, ir⟩ := radius hT (b := 1) le_rfl (by norm_num)
  rw [div_one] at ir
  apply (energy_lower W hw' (T := T) rfl).not_ge
  apply energy_upper hT (by linarith) hr ir
  intro n
  rcases le_or_gt N n with h|h
  · have hh : 10^30 * E n ^ 4 < (n:ℝ) := lt_of_not_ge (hn n h)
    apply le_of_mul_le_mul_left _ (show 0 < 10^15*T by positivity)
    rw [mul_add, ← mul_assoc (10^15*T) (1/(10^15*T)), mul_one_div_cancel (by positivity), one_mul]
    nlinarith only [hh,sq_nonneg (T - 10^15 * E n ^ 2), sq_nonneg T]
  · have h1 := pow_le_pow_left₀ (E_nonneg n) (E_le n) 2
    have h2 : (n:ℝ) ≤ N := by exact_mod_cast h.le
    have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
      (by linarith : (n:ℝ)+1 ≤ (N:ℝ)+1) 4
    have h4 : ((N:ℝ)+1)^4 ≤ T/10^15 := by unfold T; linarith
    linarith [show 0 ≤ 1/(10^15*T) * (n:ℝ) by positivity]

theorem quarter_lower :
    ∃ᶠ n : ℕ in atTop, (n:ℝ)^((1:ℝ)/4) ≤ 10^8 * ((Erdos954.solutionCount n : ℝ) - n) := by
  refine fourth_power.mono fun n hn => ?_
  rw [solutionCount_eq]
  change (n:ℝ)^((1:ℝ)/4) ≤ 10^8 * E n
  by_contra! h
  have := pow_lt_pow_left₀ h (by have := E_nonneg n; positivity) (show (4:ℕ) ≠ 0 by decide)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show (1:ℝ)/4 * ((4:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one] at this
  nlinarith [show 0 ≤ E n ^ 4 by positivity]

end Rosen954.Cluster
