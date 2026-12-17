import IGBlueprint.Lib.N29_1U
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N29_1C

/-!
# Node 29.1, step 5c: the log tip of a generated ray is continuous

`e.tipLog t = t + Lg t + i U t` with `Lg t` the boundary log at the driver. From a base time `σ`,
`Lg (σ+c)` is the boundary log at time `σ` evaluated at the tip `p_c` of the inward chain, up to
`c + 60κ` (one step, with the near identity estimate `20κ` for the inverse radial map), and the
boundary log at time `σ` along the tip path `u ↦ p_u` is a continuous logarithm of
`e^{-σ} p_u η(σ+u)`, which stays near its value at `u = 0`. All bounds are uniform for `σ` in a
compact window, which gives continuity from both sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

variable {e : PlaneRay}

/-- The near identity estimate for the inward chain, in the simple form `20κ`. -/
theorem inward_near (hU : Continuous e.U) {σ : ℝ} {c : ℝ≥0} {κ : ℝ} (hκ : 0 < κ)
    (hκ4 : κ ≤ 1 / 4) (hc : (c : ℝ) ≤ κ ^ 2)
    (hosc : ∀ r ∈ Icc (0 : ℝ) c, |e.U (σ + r) - e.U σ| ≤ κ) :
    ∀ z ∈ D, ‖(e.inward σ).inv c z - z‖ ≤ 20 * κ := by
  set W := (e.inward σ).W
  have hW : Continuous W := continuous_inward_W hU σ
  have hc0 : (0 : ℝ) ≤ c := c.coe_nonneg
  have hpi : π < 7 / 2 := by linarith [Real.pi_lt_d2]
  have hpi0 : 3 < π := Real.pi_gt_three
  have hmM : ∀ r ∈ Icc (0 : ℝ) c, W r.toNNReal ∈ Icc (e.w σ - κ) (e.w σ + κ) := by
    intro r hr
    have h := abs_le.1 (hosc r hr)
    show e.w σ - (e.U (σ + ((r.toNNReal : ℝ≥0) : ℝ)) - e.U σ) ∈ _
    rw [Real.coe_toNNReal _ hr.1]
    constructor <;> linarith [h.1, h.2]
  have hs : (3 / 2 * κ) ^ 2 + 2 * π * c < (π / 2) ^ 2 := by
    have : (3 / 2 * κ) ^ 2 + 2 * π * c ≤ 10 * κ ^ 2 := by nlinarith
    nlinarith
  intro z hz
  have h := norm_radialInv_sub_le (RadSew.contW hW c) hmM (by nlinarith) hκ (by linarith) hs hz
  have h1 : √(κ ^ 2 + 4 * c) ≤ 3 * κ := by
    rw [show 3 * κ = √((3 * κ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √((3 / 2 * κ) ^ 2 + 2 * π * c) ≤ 4 * κ := by
    rw [show 4 * κ = √((4 * κ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : 2 / κ * c ≤ 2 * κ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ]
    nlinarith
  have : (e.w σ + κ) - (e.w σ - κ) = 2 * κ := by ring
  rw [this] at h
  show ‖radialInv W c z - z‖ ≤ 20 * κ
  linarith

theorem norm_cis_sub_cis_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [this, norm_mul, norm_cis, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  rwa [Real.norm_eq_abs] at this

/-- The boundary log at the driver. -/
def drvLog (e : PlaneRay) (t : ℝ) : ℂ := bdLog t (e.inv t) (cis (-e.U t))

theorem tipLog_eq_drvLog (t : ℝ) :
    e.tipLog t = (t : ℂ) + drvLog e t + e.U t * Complex.I := rfl

/-- **Uniform increments of the boundary log at the driver.** -/
theorem drvLog_increment (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) (t₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ c₀ > 0, ∀ σ ∈ Icc (t₀ - 1) (t₀ + 1), ∀ c ∈ Icc (0 : ℝ) c₀,
      ‖drvLog e (σ + c) - drvLog e σ‖ ≤ ε := by
  have hU : Continuous e.U := N24_5.continuous_U_of_generated hg
  have hη : Continuous e.η := N24_5.continuous_η_of_generated hg
  set K := Icc (t₀ - 1) (t₀ + 2)
  have hKc : IsCompact K := isCompact_Icc
  have hKn : K.Nonempty := ⟨t₀, by constructor <;> linarith⟩
  -- bounds for `η` on the window
  obtain ⟨Mη, hMη⟩ := hKc.exists_bound_of_continuousOn hη.continuousOn
  obtain ⟨s₀, hs₀K, hs₀⟩ := hKc.exists_isMinOn hKn hη.norm.continuousOn
  set mη := ‖e.η s₀‖
  have hmη : 0 < mη := norm_pos_iff.2 (hne s₀)
  have hmηle : ∀ s ∈ K, mη ≤ ‖e.η s‖ := fun s hs => hs₀ hs
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη s₀ hs₀K)
  -- the tolerance for the ratio
  set δs := min (1 / 2) (ε / 3) * mη / (Mη + 1)
  have hδs : 0 < δs := by positivity
  set κ := min (min (δs / 21) (ε / 240)) (1 / 80)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ δs / 21 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ ε / 240 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ 1 / 80 := min_le_right _ _
  -- uniform continuity of `U` and `η` on the window
  obtain ⟨δU, hδU, hUu⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hU.continuousOn) κ hκ
  obtain ⟨δη, hδη, hηu⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hη.continuousOn) δs hδs
  set c₀ := min (min (min (κ ^ 2) (ε / 4)) (min 1 (δU / 2))) (δη / 2)
  have hc₀ : 0 < c₀ := by positivity
  have hc₀κ : c₀ ≤ κ ^ 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hc₀ε : c₀ ≤ ε / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hc₀1 : c₀ ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hc₀U : c₀ < δU := lt_of_le_of_lt (((min_le_left _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)) (by linarith)
  have hc₀η : c₀ < δη := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨c₀, hc₀, fun σ hσ c hc => ?_⟩
  set T := t₀ + 3
  have hgT := hg T
  have hσT : σ ≤ T := by linarith [hσ.2]
  have hσK : σ ∈ K := ⟨hσ.1, by linarith [hσ.2]⟩
  have hmemK : ∀ u ∈ Icc (0 : ℝ) c, σ + u ∈ K := fun u hu =>
    ⟨by linarith [hσ.1, hu.1], by linarith [hσ.2, hu.2, hc.2]⟩
  have hoscU : ∀ u ∈ Icc (0 : ℝ) c, ∀ r ∈ Icc (0 : ℝ) u, |e.U (σ + r) - e.U σ| ≤ κ := by
    intro u hu r hr
    have hr' : r ∈ Icc (0 : ℝ) c := ⟨hr.1, hr.2.trans hu.2⟩
    have := hUu (σ + r) (hmemK r hr') σ hσK (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1]
      linarith [hr'.2, hc.2])
    rw [Real.dist_eq] at this
    exact this.le
  have hnear : ∀ u ∈ Icc (0 : ℝ) c, ∀ z ∈ D,
      ‖(e.inward σ).inv u.toNNReal z - z‖ ≤ 20 * κ := by
    intro u hu
    apply inward_near hU hκ (by linarith) _ _
    · rw [Real.coe_toNNReal _ hu.1]
      linarith [hu.2, hc.2]
    · intro r hr
      rw [Real.coe_toNNReal _ hu.1] at hr
      exact hoscU u hu r hr
  have hstep : ∀ u ∈ Icc (0 : ℝ) c, e.step σ u.toNNReal := by
    intro u hu
    apply (hgT.2.2.2 σ hσT).2.2.2
    rw [Real.coe_toNNReal _ hu.1]
    linarith [hσ.2, hu.2, hc.2]
  have hatσ : e.atTip σ := (hgT.2.2.2 σ hσT).2.1
  have hat : ∀ u ∈ Icc (0 : ℝ) c, e.atTip (σ + u) := fun u hu =>
    ((hgT.2.2.2 (σ + u) (by linarith [hσ.2, hu.2, hc.2])).2.1)
  set W := (e.inward σ).W
  have hW : Continuous W := continuous_inward_W hU σ
  set p := fun u : ℝ => (e.inward σ).tip u.toNNReal
  have hpgen : ∀ u ∈ Icc (0 : ℝ) c, ContinuousOn (radialInv W u.toNNReal) (closure D) :=
    fun u hu => (hstep u hu).1.1
  have hpcl : ∀ u ∈ Icc (0 : ℝ) c, p u ∈ closure D := fun u hu =>
    RadSew.radialInv_mem_closure hW (hpgen u hu) (RadSew.mem_closure_D_cis _)
  have hfp : ∀ u ∈ Icc (0 : ℝ) c, e.inv σ (pt (p u)) = pt (e.η (σ + u)) := by
    intro u hu
    have := (hstep u hu).2.1
    rwa [Real.coe_toNNReal _ hu.1] at this
  -- the tip is near the driver
  have hpξ : ∀ u ∈ Icc (0 : ℝ) c, ‖p u - cis (-e.U (σ + u))‖ ≤ 20 * κ := by
    intro u hu
    have h := norm_tip_sub_le hW (hpgen u hu) (hnear u hu) (RadSew.mem_closure_D_cis
      (W u.toNNReal))
    have hc' := cis_inward_W e σ u.toNNReal
    rw [Real.coe_toNNReal _ hu.1] at hc'
    show ‖radialInv W u.toNNReal (cis (W u.toNNReal)) - _‖ ≤ _
    rw [← hc']
    exact h
  have h0c : (0 : ℝ) ∈ Icc (0 : ℝ) c := ⟨le_rfl, hc.1⟩
  -- at time `0` the tip is the driver point
  have hp0 : p 0 = cis (-e.U σ) := by
    have hgen0 := hpgen 0 h0c
    have hc' : cis (W 0) = cis (-e.U σ) := by
      have := cis_inward_W e σ 0
      rwa [NNReal.coe_zero, add_zero] at this
    have hall : ∀ κ' : ℝ, 0 < κ' → κ' ≤ 1 / 4 → ‖p 0 - cis (-e.U σ)‖ ≤ 20 * κ' := by
      intro κ' hκ' hκ'4
      have hn := inward_near (σ := σ) (c := 0) hU hκ' hκ'4
        (by rw [NNReal.coe_zero]; positivity)
        (by
          intro r hr
          rw [NNReal.coe_zero] at hr
          rw [le_antisymm hr.2 hr.1, add_zero, sub_self, abs_zero]
          exact hκ'.le)
      have hgen0' : ContinuousOn (radialInv W 0) (closure D) := by
        have := hgen0
        rwa [Real.toNNReal_zero] at this
      have h := norm_tip_sub_le hW hgen0' hn (RadSew.mem_closure_D_cis (W 0))
      show ‖(e.inward σ).tip (0 : ℝ).toNNReal - _‖ ≤ _
      rw [Real.toNNReal_zero]
      show ‖radialInv W 0 (cis (W 0)) - _‖ ≤ _
      rw [← hc']
      exact h
    have : ‖p 0 - cis (-e.U σ)‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      apply le_of_forall_pos_le_add
      intro δ hδ
      have := hall (min (δ / 20) (1 / 4)) (by positivity) (min_le_right _ _)
      have h2 : 20 * min (δ / 20) (1 / 4) ≤ δ := by
        have := min_le_left (δ / 20) (1 / 4)
        linarith
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  -- term 1: one step
  have hc0 : (0 : ℝ) ≤ c := hc.1
  have hcc : c ∈ Icc (0 : ℝ) c := ⟨hc0, le_rfl⟩
  have hterm1 : ‖drvLog e (σ + c) - bdLog σ (e.inv σ) (p c)‖ ≤ c + 3 * (20 * κ) := by
    have h := bdLog_step (σ := σ) (c := c.toNNReal) hU (hstep c hcc)
      hatσ
      (by rw [Real.coe_toNNReal _ hc0]; exact hat c hcc)
      (by rw [Real.coe_toNNReal _ hc0]; exact hne _) (by linarith) (hnear c hcc)
    rw [Real.coe_toNNReal _ hc0] at h
    exact h
  -- term 2: along the tip path
  set L := fun u => bdLog σ (e.inv σ) (p u)
  set V := fun u => extB σ (e.inv σ) (p u)
  have hK0 : (0 : ℂ) ∈ e.trace σ := mem_insert _ _
  have hpc : ContinuousOn p (Icc 0 c) := by
    have h1 := (hgT.2.2.2 σ hσT).2.2.1
    refine h1.comp continuous_real_toNNReal.continuousOn ?_
    intro u hu
    show σ + ((u.toNNReal : ℝ≥0) : ℝ) ≤ T
    rw [Real.coe_toNNReal _ hu.1]
    linarith [hσ.2, hu.2, hc.2]
  have hLc : ContinuousOn L (Icc 0 c) := by
    intro u hu
    exact ContinuousWithinAt.comp (f := p) (g := bdLog σ (e.inv σ)) (bdLog_props hatσ.1 hK0 (hpcl u hu) (hne _) (hfp u hu)).1
      (hpc u hu) (fun v hv => hpcl v hv)
  have hVeq : ∀ u ∈ Icc (0 : ℝ) c, V u = (Real.exp (-σ) : ℂ) * p u * e.η (σ + u) := by
    intro u hu
    show (Real.exp (-σ) : ℂ) * p u * value (e.inv σ (pt (p u))) = _
    rw [hfp u hu]
    rfl
  have hVc : ContinuousOn V (Icc 0 c) := by
    have : ContinuousOn (fun u => (Real.exp (-σ) : ℂ) * p u * e.η (σ + u)) (Icc 0 c) :=
      (continuousOn_const.mul hpc).mul (hη.comp (continuous_const.add continuous_id)).continuousOn
    exact this.congr hVeq
  have hLe : ∀ u ∈ Icc (0 : ℝ) c, Complex.exp (L u) = V u := fun u hu =>
    (bdLog_props hatσ.1 hK0 (hpcl u hu) (hne _) (hfp u hu)).2.1
  have hratio : ∀ u ∈ Icc (0 : ℝ) c, ‖V u / V 0 - 1‖ ≤ min (1 / 2) (ε / 3) := by
    intro u hu
    rw [hVeq u hu, hVeq 0 h0c, hp0, add_zero]
    have hξ1 : ‖cis (-e.U σ)‖ = 1 := norm_cis _
    have hησ : e.η σ ≠ 0 := hne σ
    have hex : (Real.exp (-σ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hξ0 : cis (-e.U σ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hξ1
      exact zero_ne_one hξ1
    have heq : (Real.exp (-σ) : ℂ) * p u * e.η (σ + u) / ((Real.exp (-σ) : ℂ) * cis (-e.U σ) *
        e.η σ) - 1 = (p u * e.η (σ + u) - cis (-e.U σ) * e.η σ) / (cis (-e.U σ) * e.η σ) := by
      field_simp
    rw [heq, norm_div, norm_mul, hξ1, one_mul]
    have hmem := hmemK u hu
    have hp1 : ‖p u - cis (-e.U σ)‖ ≤ 21 * κ := by
      have h1 := hpξ u hu
      have h2 := norm_cis_sub_cis_le (-e.U (σ + u)) (-e.U σ)
      have h3 : |-e.U (σ + u) - -e.U σ| ≤ κ := by
        rw [show -e.U (σ + u) - -e.U σ = -(e.U (σ + u) - e.U σ) by ring, abs_neg]
        exact hoscU u hu u ⟨hu.1, le_rfl⟩
      calc ‖p u - cis (-e.U σ)‖ ≤ ‖p u - cis (-e.U (σ + u))‖ +
            ‖cis (-e.U (σ + u)) - cis (-e.U σ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 20 * κ + κ := add_le_add h1 (h2.trans h3)
        _ = 21 * κ := by ring
    have hη1 : ‖e.η (σ + u) - e.η σ‖ ≤ δs := by
      have := hηu (σ + u) hmem σ hσK (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hu.1]
        linarith [hu.2, hc.2])
      rw [dist_eq_norm] at this
      exact this.le
    have hnum : ‖p u * e.η (σ + u) - cis (-e.U σ) * e.η σ‖ ≤ δs * (Mη + 1) := by
      have : p u * e.η (σ + u) - cis (-e.U σ) * e.η σ =
          (p u - cis (-e.U σ)) * e.η (σ + u) + cis (-e.U σ) * (e.η (σ + u) - e.η σ) := by ring
      rw [this]
      calc _ ≤ ‖(p u - cis (-e.U σ)) * e.η (σ + u)‖ + ‖cis (-e.U σ) * (e.η (σ + u) - e.η σ)‖ :=
            norm_add_le _ _
        _ = ‖p u - cis (-e.U σ)‖ * ‖e.η (σ + u)‖ + ‖e.η (σ + u) - e.η σ‖ := by
            rw [norm_mul, norm_mul, hξ1, one_mul]
        _ ≤ (21 * κ) * Mη + δs := by
            apply add_le_add _ hη1
            exact mul_le_mul hp1 (hMη _ hmem) (norm_nonneg _) (by positivity)
        _ ≤ δs * Mη + δs := by nlinarith
        _ = δs * (Mη + 1) := by ring
    have hden : mη ≤ ‖e.η σ‖ := hmηle σ hσK
    rw [div_le_iff₀ (norm_pos_iff.2 hησ)]
    calc ‖p u * e.η (σ + u) - cis (-e.U σ) * e.η σ‖ ≤ δs * (Mη + 1) := hnum
      _ = min (1 / 2) (ε / 3) * mη := by
          show min (1 / 2) (ε / 3) * mη / (Mη + 1) * (Mη + 1) = _
          field_simp
      _ ≤ min (1 / 2) (ε / 3) * ‖e.η σ‖ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hterm2 : ‖L c - L 0‖ ≤ 3 / 2 * min (1 / 2) (ε / 3) := by
    have h := log_increment hc0 hLc hVc hLe (fun u hu => (hratio u hu).trans (min_le_left _ _))
    exact h.trans (mul_le_mul_of_nonneg_left (hratio c hcc) (by norm_num))
  have hL0 : L 0 = drvLog e σ := by
    show bdLog σ (e.inv σ) (p 0) = bdLog σ (e.inv σ) (cis (-e.U σ))
    rw [hp0]
  have hmin : min (1 / 2) (ε / 3) ≤ ε / 3 := min_le_right _ _
  calc ‖drvLog e (σ + c) - drvLog e σ‖ ≤ ‖drvLog e (σ + c) - L c‖ + ‖L c - L 0‖ := by
        rw [← hL0]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (c + 3 * (20 * κ)) + 3 / 2 * min (1 / 2) (ε / 3) := add_le_add hterm1 hterm2
    _ ≤ ε := by nlinarith [hc.2]

/-- **The log tip of a generated ray with nonzero tip is continuous.** -/
theorem continuous_tipLog (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) : Continuous e.tipLog := by
  have hU : Continuous e.U := N24_5.continuous_U_of_generated hg
  have hdrv : Continuous (drvLog e) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨c₀, hc₀, hinc⟩ := drvLog_increment hg hne t₀ (ε := ε / 2) (by positivity)
    refine ⟨min c₀ 1, by positivity, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht
    have ht1 : |t - t₀| < c₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    rw [dist_eq_norm]
    rcases le_total t₀ t with hle | hle
    · have h := hinc t₀ ⟨by linarith, by linarith⟩ (t - t₀)
        ⟨by linarith, by rw [abs_of_nonneg (by linarith)] at ht1; linarith⟩
      rw [add_sub_cancel] at h
      linarith
    · have h := hinc t ⟨by rw [abs_of_nonpos (by linarith)] at ht2; linarith, by linarith⟩
        (t₀ - t) ⟨by linarith, by rw [abs_of_nonpos (by linarith)] at ht1; linarith⟩
      rw [add_sub_cancel, norm_sub_rev] at h
      linarith
  have : e.tipLog = fun t : ℝ => (t : ℂ) + drvLog e t + e.U t * Complex.I := by
    funext t
    rfl
  rw [this]
  exact (Complex.continuous_ofReal.add hdrv).add
    ((Complex.continuous_ofReal.comp hU).mul continuous_const)

theorem ae_continuous_tipLog {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, Continuous e.tipLog := by
  have hL := (N24_5.planeLaw_rayLaw hp).2.1
  filter_upwards [hL, ae_logProps hp hq] with e he hl
  exact continuous_tipLog he.1 hl.ne

/-- **The `line` clause of node 29.1.** -/
theorem ae_isLine' {Ω : Type} [MeasurableSpace Ω] {ι : Type} [Countable ι] {p : Seed}
    {P : MeasureTheory.Measure Ω} {z : ι → ℂ} {θ : ι → ℝ} {h : Ω → Fld (Background.plane p.r).U}
    {γ : Ω → ι → Ray} (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P z θ h γ) :
    ∀ᵐ x ∂P, ∀ k (φ : ℝ) (j : ℤ), IsLine (Passage.logLine ⊤ (γ x k) p φ j) :=
  ae_isLine hp hq hg (ae_continuous_tipLog hp hq)

end IGBlueprint.Lib.N29_1
