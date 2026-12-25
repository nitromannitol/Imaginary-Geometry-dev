import MoT.S06O2A

/-!
# O2, part B: the averages `ρ_k`, the cutoffs `χ_l`, and the deterministic theory of good fields
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O2

/-! ## The averages -/

theorem rho_nonneg (k : ℕ) (s : ℝ) : 0 ≤ rho k s := mul_nonneg (by positivity) (bump.nonneg_normed _)

theorem rho_smooth (k : ℕ) : ContDiff ℝ ∞ (rho k) :=
  contDiff_const.mul (bump.contDiff_normed.comp (contDiff_const.mul contDiff_id))

theorem rho_supp (k : ℕ) {s : ℝ} (hs : rho k s ≠ 0) : 0 < s ∧ s < (1 / 2) ^ k := by
  have h1 : 2 ^ k * s ∈ Function.support (bump.normed volume) := right_ne_zero_of_mul hs
  rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h1
  have h2 : bump.rOut = 1 / 4 := rfl
  rw [h2] at h1
  have h3 : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨pos_of_mul_pos_right (by linarith [h1.1]) h3.le, ?_⟩
  rw [one_div, inv_pow, ← one_div, lt_div_iff₀ h3]; linarith [h1.2]

theorem rho_supp_le (k : ℕ) {s : ℝ} (hs : rho k s ≠ 0) : 0 < s ∧ s < 1 :=
  ⟨(rho_supp k hs).1, (rho_supp k hs).2.trans_le (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem rho_cpt (k : ℕ) : HasCompactSupport (rho k) :=
  HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs => by
    by_contra h
    exact hs ⟨(rho_supp_le k h).1.le, (rho_supp_le k h).2.le⟩

theorem integral_rho (k : ℕ) : ∫ s, rho k s = 1 := by
  unfold rho
  rw [integral_const_mul, Measure.integral_comp_mul_left (bump.normed volume) (2 ^ k), bump.integral_normed,
    smul_eq_mul, mul_one, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity)]

theorem integrable_rho (k : ℕ) : Integrable (rho k) :=
  (rho_smooth k).continuous.integrable_of_hasCompactSupport (rho_cpt k)

/-- An average of a function which is close to `c` is close to `c`. -/
theorem rho_avg {k : ℕ} {f : ℝ → ℝ} (hf : Continuous f) {c ε : ℝ} (h : ∀ s, 0 < s → s < (1 / 2) ^ k → |f s - c| ≤ ε) :
    |(∫ s, rho k s * f s) - c| ≤ ε := by
  have hi : Integrable fun s => rho k s * f s :=
    ((rho_smooth k).continuous.mul hf).integrable_of_hasCompactSupport (rho_cpt k).mul_right
  have h1 : (∫ s, rho k s * f s) - c = ∫ s, rho k s * (f s - c) := by
    simp_rw [mul_sub]
    rw [integral_sub hi ((integrable_rho k).mul_const c), integral_mul_const, integral_rho, one_mul]
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_rho k).mul_const ε) (ae_of_all _ fun s => ?_)).trans
    (by rw [integral_mul_const, integral_rho, one_mul])
  rw [norm_mul, Real.norm_of_nonneg (rho_nonneg k s), Real.norm_eq_abs]
  by_cases h0 : rho k s = 0
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h s (rho_supp k h0).1 (rho_supp k h0).2) (rho_nonneg k s)

theorem fam_rho (k : ℕ) : Fam fun x t => rho k (x - t) := by
  refine ⟨(rho_smooth k).comp (contDiff_fst.sub contDiff_snd), fun S => ⟨|S| + 1, by positivity, fun s hs x hx => ?_⟩⟩
  by_contra h
  have h1 := rho_supp_le k h
  have h2 : |x| ≤ |s| + |s - x| := by
    have := abs_sub_abs_le_abs_sub x s
    rw [abs_sub_comm x s] at this; linarith
  rw [abs_of_pos h1.1] at h2
  linarith [le_abs_self S]

theorem fam_shift {ψ : ℝ → ℝ} (hψ : Hor ψ) : Fam fun s t => ψ (t + s) := by
  obtain ⟨R, hR, h0⟩ := hψ.exists_bound
  refine ⟨hψ.smooth.comp (contDiff_snd.add contDiff_fst), fun S => ⟨R + |S|, by positivity, fun s hs x hx => h0 _ ?_⟩⟩
  have h1 : |x| ≤ |x + s| + |s| := by
    have := abs_add_le (x + s) (-s)
    rwa [add_neg_cancel_right, abs_neg] at this
  linarith [le_abs_self S]

/-! ## The cutoffs -/

theorem step_smooth : ContDiff ℝ ∞ step := Real.smoothTransition.contDiff

theorem chi_smooth (l : ℕ) : ContDiff ℝ ∞ (chi l) :=
  (step_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (step_smooth.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))

theorem chi_nonneg (l : ℕ) (y : ℝ) : 0 ≤ chi l y :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem chi_le_one (l : ℕ) (y : ℝ) : chi l y ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

theorem chi_edge (l : ℕ) {y : ℝ} (hy : y ≤ (1 / 2) ^ (l + 1) ∨ π - (1 / 2) ^ (l + 1) ≤ y) : chi l y = 0 := by
  have h3 : (2 : ℝ) ^ (l + 1) * (1 / 2) ^ (l + 1) = 1 := by rw [← mul_pow]; norm_num
  have h4 : (0 : ℝ) < 2 ^ (l + 1) := by positivity
  unfold chi step
  rcases hy with hy | hy
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 ^ (l + 1) * y - 1), zero_mul]
    nlinarith
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 ^ (l + 1) * (π - y) - 1), mul_zero]
    nlinarith

theorem chi_one (l : ℕ) {y : ℝ} (hy : (1 / 2) ^ l ≤ y) (hy' : y ≤ π - (1 / 2) ^ l) : chi l y = 1 := by
  have h3 : (2 : ℝ) ^ (l + 1) * (1 / 2) ^ l = 2 := by rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
  have h4 : (0 : ℝ) < 2 ^ (l + 1) := by positivity
  unfold chi step
  rw [Real.smoothTransition.one_of_one_le (by nlinarith), Real.smoothTransition.one_of_one_le (by nlinarith), one_mul]

theorem wave_smooth (n : ℕ) : ContDiff ℝ ∞ (wave n) :=
  contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem abs_wave_le (n : ℕ) (y : ℝ) : |wave n y| ≤ 1 := by
  have h3 := Real.pi_gt_three
  unfold wave
  rw [abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) (Real.abs_cos_le_one _)
  split_ifs
  · rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
  · rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith

theorem ver_chi (l n : ℕ) : Ver fun y => chi l y * wave n y := by
  refine ⟨(chi_smooth l).mul (wave_smooth n), (1 / 2) ^ (l + 1), by positivity, fun y hy => ?_⟩
  rw [chi_edge l (hy.imp le_of_lt le_of_lt), zero_mul]

/-! ## The approximate coefficients -/

theorem pre_eq (n k l : ℕ) (h : Fld quantumStrip) (x : ℝ) :
    pre n k l h x = h (prodTest (fun t => rho k (x - t)) fun y => chi l y * wave n y) := rfl

theorem continuous_pre (n k l : ℕ) (h : Fld quantumStrip) : Continuous (pre n k l h) :=
  continuous_fam (fam_rho k) (ver_chi l n) h

theorem pre_add (n k l : ℕ) (h h' : Fld quantumStrip) (x : ℝ) :
    pre n k l (h + h') x = pre n k l h x + pre n k l h' x := rfl

/-- As the average gets short, the approximate coefficient tends to the truncated one, as a distribution. -/
theorem tendsto_pre (n l : ℕ) (h : Fld quantumStrip) {ψ : ℝ → ℝ} (hψ : Hor ψ) :
    Tendsto (fun k => ∫ x, ψ x * pre n k l h x) atTop (𝓝 (h (bandTest n l ψ))) := by
  set q := fun y => chi l y * wave n y
  have hq : Ver q := ver_chi l n
  have h1 : ∀ k, ∫ x, ψ x * pre n k l h x = ∫ s, rho k s * h (prodTest (fun t => ψ (t + s)) q) := fun k => by
    rw [fubini_fam (fam_shift hψ) hq h (rho_smooth k).continuous (rho_cpt k)]
    have := fubini_fam (fam_rho k) hq h hψ.smooth.continuous hψ.cpt
    refine this.trans ?_
    congr 2
    funext t
    rw [← integral_add_left_eq_self (fun x => ψ x * rho k (x - t)) t]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    show ψ (t + s) * rho k (t + s - t) = _
    rw [add_sub_cancel_left, mul_comm]
  simp_rw [h1]
  have hc : Continuous fun s => h (prodTest (fun t => ψ (t + s)) q) := continuous_fam (fam_shift hψ) hq h
  have h0 : h (bandTest n l ψ) = h (prodTest (fun t => ψ (t + 0)) q) := by simp only [add_zero]; rfl
  rw [h0, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hc 0 (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (rho_avg hc fun s hs hs' => ?_) (half_lt_self hε)
  have h2 : s < δ := (hs'.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)).trans hN
  exact (hd s (by rwa [Real.dist_eq, sub_zero, abs_of_pos hs])).le

/-! ## Uniform convergence on bounded sets -/

theorem mem_band {M : ℕ} {x : ℝ} (hx : |x| ≤ M) :
    ⌊x⌋ ∈ Finset.Icc (-(M : ℤ)) M ∧ x ∈ Icc ((⌊x⌋ : ℤ) : ℝ) (⌊x⌋ + 1) := by
  rw [abs_le] at hx
  refine ⟨Finset.mem_Icc.2 ⟨Int.le_floor.2 (by push_cast; exact hx.1), ?_⟩, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  exact_mod_cast (Int.floor_le x).trans hx.2

theorem tame_bounded {h : Fld quantumStrip} {n : ℕ} (hh : ∀ j, Tame h n j) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℝ, |x| ≤ M →
      (∀ k ≥ N, ∀ k' ≥ N, ∀ l, |pre n k l h x - pre n k' l h x| ≤ ε) ∧
      ∀ l ≥ N, ∀ l' ≥ N, ∀ k, |pre n k l h x - pre n k l' h x| ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  choose N hN using fun j => hh j m
  refine ⟨(Finset.Icc (-(M : ℤ)) M).sup N, fun x hx => ?_⟩
  obtain ⟨hj, hxj⟩ := mem_band hx
  have hle : N ⌊x⌋ ≤ (Finset.Icc (-(M : ℤ)) M).sup N := Finset.le_sup hj
  exact ⟨fun k hk k' hk' l => ((hN ⌊x⌋).1 k (hle.trans hk) k' (hle.trans hk') l x hxj).trans hm.le,
    fun l hl l' hl' k => ((hN ⌊x⌋).2 l (hle.trans hl) l' (hle.trans hl') k x hxj).trans hm.le⟩

/-- The approximate coefficients tend to the mode, uniformly on bounded sets, jointly in `k` and `l`. -/
theorem mode_unif {h : Fld quantumStrip} {n : ℕ} (hh : ∀ j, Tame h n j) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℝ, |x| ≤ M → ∀ k ≥ N, ∀ l ≥ N, |pre n k l h x - mode n h x| ≤ ε := by
  have key : ∀ ε' : ℝ, 0 < ε' → ∃ N : ℕ, ∀ x : ℝ, |x| ≤ M → ∀ k ≥ N, ∀ l ≥ N, ∀ i ≥ N,
      |pre n k l h x - pre n i i h x| ≤ ε' := fun ε' hε' => by
    obtain ⟨N, hN⟩ := tame_bounded hh M (half_pos hε')
    refine ⟨N, fun x hx k hk l hl i hi => ?_⟩
    have h1 := (hN x hx).1 k hk i hi l
    have h2 := (hN x hx).2 l hl i hi i
    calc |pre n k l h x - pre n i i h x|
        = |(pre n k l h x - pre n i l h x) + (pre n i l h x - pre n i i h x)| := by congr 1; ring
      _ ≤ ε' / 2 + ε' / 2 := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = ε' := add_halves ε'
  obtain ⟨N, hN⟩ := key ε hε
  refine ⟨N, fun x hx k hk l hl => ?_⟩
  have hc : CauchySeq fun k => pre n k k h x := Metric.cauchySeq_iff.2 fun ε' hε' => by
    obtain ⟨N', hN'⟩ := key (ε' / 2) (half_pos hε')
    exact ⟨N', fun a ha b hb => by
      rw [Real.dist_eq]; exact (hN' x hx a ha a ha b hb).trans_lt (half_lt_self hε')⟩
  have hl' : Tendsto (fun k => pre n k k h x) atTop (𝓝 (mode n h x)) := hc.tendsto_limUnder
  refine le_of_tendsto ((tendsto_const_nhds.sub hl').abs) ?_
  filter_upwards [eventually_ge_atTop N] with i hi using hN x hx k hk l hl i hi

theorem tame_tendsto_mode {h : Fld quantumStrip} {n : ℕ} (hh : ∀ j, Tame h n j) (x : ℝ) :
    Tendsto (fun k => pre n k k h x) atTop (𝓝 (mode n h x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_ge |x|
  obtain ⟨N, hN⟩ := mode_unif hh M (half_pos hε)
  exact ⟨N, fun k hk => by rw [Real.dist_eq]; exact (hN x hM k hk k hk).trans_lt (half_lt_self hε)⟩

theorem tame_continuous {h : Fld quantumStrip} {n : ℕ} (hh : ∀ j, Tame h n j) : Continuous (mode n h) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨M, hM⟩ := exists_nat_ge (|x₀| + 1)
  have hu : TendstoUniformlyOn (fun k => pre n k k h) (mode n h) atTop (Metric.ball x₀ 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := mode_unif hh M (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with k hk x hx
    rw [dist_comm, Real.dist_eq]
    refine (hN x ?_ k hk k hk).trans_lt (half_lt_self hε)
    rw [Metric.mem_ball, Real.dist_eq] at hx
    linarith [abs_sub_abs_le_abs_sub x x₀]
  exact (hu.continuousOn (Eventually.of_forall fun k => (continuous_pre n k k h).continuousOn).frequently).continuousAt
    (Metric.ball_mem_nhds x₀ one_pos)

theorem tame_pairing {h : Fld quantumStrip} {n : ℕ} (hh : ∀ j, Tame h n j) {ψ : ℝ → ℝ} (hψ : Hor ψ) :
    Tendsto (fun l => h (bandTest n l ψ)) atTop (𝓝 (∫ x, mode n h x * ψ x)) := by
  obtain ⟨R, -, hR⟩ := hψ.exists_bound
  obtain ⟨M, hM⟩ := exists_nat_ge R
  have hψi : Integrable ψ := hψ.smooth.continuous.integrable_of_hasCompactSupport hψ.cpt
  have hi : ∀ f : ℝ → ℝ, Continuous f → Integrable fun x => ψ x * f x := fun f hf =>
    (hψ.smooth.continuous.mul hf).integrable_of_hasCompactSupport hψ.cpt.mul_right
  set I := ∫ x, |ψ x|
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := mode_unif hh M (ε := ε / (2 * (I + 1))) (by positivity)
  refine ⟨N, fun l hl => ?_⟩
  have h1 : ∀ k ≥ N, |(∫ x, ψ x * pre n k l h x) - ∫ x, mode n h x * ψ x| ≤ ε / 2 := fun k hk => by
    have h2 : (∫ x, ψ x * pre n k l h x) - ∫ x, mode n h x * ψ x = ∫ x, ψ x * (pre n k l h x - mode n h x) := by
      simp_rw [mul_sub, mul_comm (mode n h _)]
      exact (integral_sub (hi _ (continuous_pre n k l h)) (hi _ (tame_continuous hh))).symm
    rw [h2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hψi.abs.mul_const (ε / (2 * (I + 1)))) (ae_of_all _ fun x => ?_)).trans ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : |x| ≤ M
      · exact mul_le_mul_of_nonneg_left (hN x hx k hk l hl) (abs_nonneg _)
      · rw [hR x (hM.trans_lt (not_le.1 hx)), abs_zero, zero_mul, zero_mul]
    · rw [integral_mul_const]
      calc I * (ε / (2 * (I + 1))) = ε / 2 * (I / (I + 1)) := by field_simp
        _ ≤ ε / 2 * 1 := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
        _ = ε / 2 := mul_one _
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto (((tendsto_pre n l h hψ).sub_const _).abs) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N] with k hk using h1 k hk

end MoT.S06O2
