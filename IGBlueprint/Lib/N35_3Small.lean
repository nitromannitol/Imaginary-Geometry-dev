import IGBlueprint.Lib.RadialFlow

/-! Node 35.3: `hullSmall35` and `clearance35` of the sub-root of `disk_disk35`. Radial Loewner flow
with a continuous driver: a solution which is away from the driver point can be continued for a time
which depends only on that distance. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

theorem norm_one_sub_mul_cis (x : ℂ) (w : ℝ) : ‖1 - x * cis (-w)‖ = ‖cis w - x‖ := by
  have h : cis (-w) * cis w = 1 := by
    unfold cis
    rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero]
  have : 1 - x * cis (-w) = cis (-w) * (cis w - x) := by
    rw [mul_sub, h, mul_comm]
  rw [this, norm_mul, norm_cis, one_mul]

theorem radField_sub (a b c : ℂ) (ha : 1 - a * c ≠ 0) (hb : 1 - b * c ≠ 0) :
    a * radQ (a * c) - b * radQ (b * c) =
      (a - b) * (2 / ((1 - a * c) * (1 - b * c)) - 1) := by
  unfold radQ
  rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ ha hb,
    div_sub_one (mul_ne_zero ha hb), mul_div_assoc']
  congr 1
  ring

theorem re_radQ_eq (ξ : ℂ) : (radQ ξ).re = (1 - ‖ξ‖ ^ 2) / ‖1 - ξ‖ ^ 2 := by
  unfold radQ
  rw [Complex.div_re, ← add_div, ← Complex.normSq_eq_norm_sq, Complex.sq_norm,
    Complex.normSq_apply ξ]
  congr 1
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  ring

/-- A solution which ends away from the driver point goes on for a short time. -/
theorem forward35 (W : Angle) (hW : Continuous W) (τ : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ δ > 0, ∀ q q' : ℝ≥0, q ≤ q' → (τ:ℝ)-δ ≤ q → (q':ℝ) ≤ τ+δ →
      ∀ (z : ℂ) (y₀ : ℝ → ℂ), DiskSol W q z y₀ → ε ≤ ‖y₀ q - cis (W q)‖ →
        ∃ y : ℝ → ℂ, DiskSol W q' z y ∧ ε / 2 ≤ ‖y q' - cis (W q')‖ := by
  have hcisW : Continuous fun u : ℝ≥0 => cis (W u) := by
    unfold cis
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hW).mul continuous_const)
  obtain ⟨δ₁, hδ₁, H⟩ := Metric.continuous_iff.1 hcisW τ (ε/8) (by linarith)
  refine ⟨min (δ₁/2) (ε^2/48), lt_min (by linarith) (by positivity), ?_⟩
  intro q q' hqq hq hq' z y₀ hy₀ hfar
  have hδa := min_le_left (δ₁/2) (ε^2/48)
  have hδb := min_le_right (δ₁/2) (ε^2/48)
  have hqq'r : (q:ℝ) ≤ q' := NNReal.coe_le_coe.2 hqq
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = y₀ q := ⟨_, rfl⟩
  rw [← hζ] at hfar
  have hζD : ‖ζ‖ < 1 := by
    rw [hζ]
    exact mem_ball_zero_iff.1
      (show y₀ q ∈ Metric.ball (0:ℂ) 1 from hy₀.2.1 ⟨q.coe_nonneg, le_rfl⟩)
  have hosc : ∀ u ∈ Icc (q:ℝ) q', ‖cis (W u.toNNReal) - cis (W q)‖ ≤ ε/4 := by
    intro u hu
    have hu0 : 0 ≤ u := q.coe_nonneg.trans hu.1
    have h1 : dist u.toNNReal τ < δ₁ := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ hu0, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have h2 : dist q τ < δ₁ := by
      rw [NNReal.dist_eq, abs_lt]
      constructor <;> linarith
    have a := H _ h1
    have b := H _ h2
    rw [dist_eq_norm] at a b
    have := norm_sub_le_norm_sub_add_norm_sub (cis (W u.toNNReal)) (cis (W τ)) (cis (W q))
    rw [norm_sub_rev (cis (W τ))] at this
    linarith
  have hden : ∀ u ∈ Icc (q:ℝ) q', ∀ x ∈ closedBall ζ (ε/4),
      ε/2 ≤ ‖1 - x * cis (-W u.toNNReal)‖ := by
    intro u hu x hx
    rw [norm_one_sub_mul_cis]
    rw [mem_closedBall, dist_eq_norm] at hx
    have h1 := hosc u hu
    have h2 := norm_sub_le_norm_sub_add_norm_sub ζ x (cis (W q))
    have h3 := norm_sub_le_norm_sub_add_norm_sub x (cis (W u.toNNReal)) (cis (W q))
    rw [norm_sub_rev ζ x] at h2
    rw [norm_sub_rev x (cis (W u.toNNReal))] at h3
    linarith
  have hne : ∀ u ∈ Icc (q:ℝ) q', ∀ x ∈ closedBall ζ (ε/4),
      (1:ℂ) - x * cis (-W u.toNNReal) ≠ 0 := fun u hu x hx =>
    norm_pos_iff.1 (lt_of_lt_of_le (by linarith) (hden u hu x hx))
  have hxn : ∀ x ∈ closedBall ζ (ε/4), ‖x‖ ≤ 5/4 := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have := norm_sub_norm_le x ζ
    linarith
  have hcis : ContinuousOn (fun u : ℝ => cis (-W u.toNNReal)) (Icc (q:ℝ) q') := by
    unfold cis
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (hW.comp continuous_real_toNNReal).neg).mul continuous_const)).continuousOn
  have h6 : (0:ℝ) ≤ 6/ε := by positivity
  have hPL : IsPicardLindelof (radField W) (tmin := (q:ℝ)) (tmax := (q':ℝ))
      ⟨q, le_rfl, hqq'r⟩ ζ ⟨ε/4, by linarith⟩ 0 ⟨6/ε, h6⟩ (Real.toNNReal (1 + 8/ε^2)) :=
    { lipschitzOnWith := fun t ht => by
        apply LipschitzOnWith.of_dist_le_mul
        intro a ha b hb
        have hK : (0:ℝ) ≤ 1 + 8/ε^2 := by positivity
        rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
        show ‖a * radQ (a * cis (-W t.toNNReal)) - b * radQ (b * cis (-W t.toNNReal))‖ ≤ _
        rw [radField_sub _ _ _ (hne t ht a ha) (hne t ht b hb), norm_mul, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h1 := hden t ht a ha
        have h2 := hden t ht b hb
        calc ‖2 / ((1 - a * cis (-W t.toNNReal)) * (1 - b * cis (-W t.toNNReal))) - 1‖
            ≤ ‖2 / ((1 - a * cis (-W t.toNNReal)) * (1 - b * cis (-W t.toNNReal)))‖
              + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 / (‖1 - a * cis (-W t.toNNReal)‖ * ‖1 - b * cis (-W t.toNNReal)‖) + 1 := by
              simp [norm_div, norm_mul]
          _ ≤ 2 / ((ε/2) * (ε/2)) + 1 := by
              have := div_le_div_of_nonneg_left (zero_le_two (α := ℝ))
                (mul_pos (half_pos hε) (half_pos hε))
                (mul_le_mul h1 h2 (half_pos hε).le (norm_nonneg _))
              linarith
          _ = 1 + 8/ε^2 := by field_simp; ring
      continuousOn := fun x hx => by
        show ContinuousOn (fun t : ℝ => x * ((1 + x * cis (-W t.toNNReal)) /
          (1 - x * cis (-W t.toNNReal)))) (Icc (q:ℝ) q')
        exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hcis)).div
          (continuousOn_const.sub (continuousOn_const.mul hcis)) (fun t ht => hne t ht x hx))
      norm_le := fun t ht x hx => by
        show ‖x * ((1 + x * cis (-W t.toNNReal)) / (1 - x * cis (-W t.toNNReal)))‖ ≤ 6/ε
        rw [norm_mul, norm_div]
        have h1 := hxn x hx
        have h2 : ‖1 + x * cis (-W t.toNNReal)‖ ≤ 9/4 := by
          have := norm_add_le (1:ℂ) (x * cis (-W t.toNNReal))
          rw [norm_one, norm_mul, norm_cis, mul_one] at this
          linarith
        have h3 := hden t ht x hx
        have hq2 := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 9/4) h2 (half_pos hε) h3
        calc ‖x‖ * (‖1 + x * cis (-W t.toNNReal)‖ / ‖1 - x * cis (-W t.toNNReal)‖)
            ≤ (5/4) * ((9/4) / (ε/2)) :=
              mul_le_mul h1 hq2 (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
          _ = (45/8) / ε := by field_simp; ring
          _ ≤ 6/ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      mul_max_le := by
        show 6/ε * max ((q':ℝ) - q) ((q:ℝ) - q) ≤ ε/4 - 0
        rw [sub_self, max_eq_left (by linarith : (0 : ℝ) ≤ q' - q), sub_zero]
        have h1 : (q':ℝ) - q ≤ ε^2/24 := by linarith
        calc 6/ε * ((q':ℝ) - q) ≤ 6/ε * (ε^2/24) := mul_le_mul_of_nonneg_left h1 h6
          _ = ε/4 := by field_simp; ring }
  obtain ⟨α, hα0, hαball, hαd⟩ := pl_exists_mem hPL (mem_closedBall_self (NNReal.coe_nonneg _))
  change α q = ζ at hα0
  change ∀ t, α t ∈ closedBall ζ (ε/4) at hαball
  have hαc : ContinuousOn α (Icc (q:ℝ) q') := fun u hu => (hαd u hu).continuousWithinAt
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ,
      k = fun u => 2 * ‖α u‖^2 / ‖1 - α u * cis (-W u.toNNReal)‖^2 := ⟨_, rfl⟩
  have hkc : ContinuousOn k (Icc (q:ℝ) q') := by
    rw [hk]
    exact (continuousOn_const.mul (hαc.norm.pow 2)).div
      ((continuousOn_const.sub (hαc.mul hcis)).norm.pow 2)
      (fun u hu => pow_ne_zero _ (norm_ne_zero_iff.2 (hne u hu _ (hαball u))))
  obtain ⟨k', hk'e⟩ : ∃ k' : ℝ → ℝ, k' = IccExtend hqq'r ((Icc (q:ℝ) q').restrict k) :=
    ⟨_, rfl⟩
  have hk' : Continuous k' := by
    rw [hk'e]
    exact (continuousOn_iff_continuous_restrict.1 hkc).Icc_extend'
  have hk'k : ∀ u ∈ Icc (q:ℝ) q', k' u = k u := fun u hu => by
    rw [hk'e, IccExtend_of_mem hqq'r _ hu]
    rfl
  have hψ : ∀ u ∈ Icc (q:ℝ) q', HasDerivWithinAt
      (fun u => (1 - ‖α u‖^2) * Real.exp (∫ r in (q:ℝ)..u, k' r)) 0 (Icc (q:ℝ) q') u := by
    intro u hu
    have hφ : HasDerivWithinAt (fun u => 1 - ‖α u‖^2) (-(k u) * (1 - ‖α u‖^2))
        (Icc (q:ℝ) q') u := by
      refine ((hαd u hu).norm_sq.const_sub 1).congr_deriv ?_
      have e : radField W u (α u) * (starRingEnd ℂ) (α u) =
          (Complex.normSq (α u) : ℂ) * radQ (α u * cis (-W u.toNNReal)) := by
        unfold radField
        rw [mul_right_comm, Complex.mul_conj]
      rw [Complex.inner, e, Complex.re_ofReal_mul, re_radQ_eq, norm_mul, norm_cis, mul_one,
        Complex.normSq_eq_norm_sq, hk]
      ring
    have hI : HasDerivAt (fun u => ∫ r in (q:ℝ)..u, k' r) (k' u) u :=
      (hk'.integral_hasStrictDerivAt (q:ℝ) u).hasDerivAt
    refine (hφ.mul hI.exp.hasDerivWithinAt).congr_deriv ?_
    rw [hk'k u hu]
    ring
  have hαD : ∀ u ∈ Icc (q:ℝ) q', α u ∈ D := by
    intro u hu
    have hc := constant_of_derivWithin_zero
      (f := fun u => (1 - ‖α u‖^2) * Real.exp (∫ r in (q:ℝ)..u, k' r))
      (a := (q:ℝ)) (b := (q':ℝ))
      (fun x hx => (hψ x hx).differentiableWithinAt)
      (fun x hx => (hψ x (Ico_subset_Icc_self hx)).derivWithin
        (uniqueDiffOn_Icc (hx.1.trans_lt hx.2) x (Ico_subset_Icc_self hx))) u hu
    simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one, hα0] at hc
    have h0 : 0 < 1 - ‖ζ‖^2 := by nlinarith [norm_nonneg ζ]
    rw [← hc] at h0
    have := pos_of_mul_pos_left h0 (Real.exp_pos _).le
    show α u ∈ Metric.ball (0:ℂ) 1
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg (α u)]
  have hg : ∀ u, (q:ℝ) ≤ u → (if u ≤ q then y₀ u else α u) = α u := by
    intro u hu
    split_ifs with h
    · rw [le_antisymm h hu, hα0, hζ]
    · rfl
  refine ⟨fun u => if u ≤ q then y₀ u else α u, ⟨?_, ?_, ?_⟩, ?_⟩
  · show (if (0:ℝ) ≤ q then y₀ 0 else α 0) = z
    rw [if_pos q.coe_nonneg, hy₀.1]
  · intro u hu
    show (if u ≤ q then y₀ u else α u) ∈ D
    split_ifs with h
    · exact hy₀.2.1 ⟨hu.1, h⟩
    · exact hαD u ⟨(not_le.1 h).le, hu.2⟩
  · intro u hu
    show HasDerivWithinAt (fun u : ℝ => if u ≤ (q:ℝ) then y₀ u else α u)
      (radField W u (if u ≤ (q:ℝ) then y₀ u else α u)) (Icc 0 (q':ℝ)) u
    apply hasDerivWithinAt_glue hu q.coe_nonneg hqq'r
    · intro h
      rw [if_pos h]
      exact hy₀.2.2 u ⟨hu.1, h⟩
    · intro h
      rw [hg u h]
      exact hαd u ⟨h, hu.2⟩
    · rw [hα0, hζ]
  · show ε/2 ≤ ‖(if (q':ℝ) ≤ q then y₀ q' else α q') - cis (W q')‖
    rw [hg _ hqq'r, norm_sub_rev]
    have := hden q' ⟨hqq'r, le_rfl⟩ _ (hαball q')
    rwa [norm_one_sub_mul_cis, Real.toNNReal_coe] at this

/-- What is removed in a short time is small in the chart. -/
theorem hullSmall35 (W : Angle) (hW : Continuous W) (τ : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ q q' : ℝ≥0, q ≤ q' → (τ:ℝ)-δ ≤ q → (q':ℝ) ≤ τ+δ →
      ∀ z ∈ radialDomain W q, z ∉ radialDomain W q' →
        ‖radialMap W q z - cis (W q)‖ < ε := by
  obtain ⟨δ, hδ, H⟩ := forward35 W hW τ (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  refine ⟨δ, hδ, fun q q' hqq hq hq' z hz hz' => ?_⟩
  obtain ⟨y₀, hy₀⟩ := hz
  by_contra h
  rw [not_lt, radialMap_eq hy₀] at h
  obtain ⟨y, hy, _⟩ := H q q' hqq hq hq' z y₀ hy₀ ((min_le_left _ _).trans h)
  exact hz' ⟨y, hy⟩

/-- A point which is in the domain at time `τ` stays in it a little longer, and uniformly away from
the driver point. -/
theorem clearance35 (W : Angle) (hW : Continuous W) (τ : ℝ≥0) (ζ : ℂ)
    (hζ : ζ ∈ radialDomain W τ) :
    ∃ c > 0, ∃ δ > 0, ∀ x : ℝ≥0, (x:ℝ) ≤ τ+δ →
      ζ ∈ radialDomain W x ∧ c ≤ ‖radialMap W x ζ - cis (W x)‖ := by
  obtain ⟨y₀, hy₀⟩ := hζ
  have hpos : ∀ u ∈ Icc (0:ℝ) τ, 0 < ‖y₀ u - cis (W u.toNNReal)‖ := by
    intro u hu
    have h1 : ‖y₀ u‖ < 1 :=
      mem_ball_zero_iff.1 (show y₀ u ∈ Metric.ball (0:ℂ) 1 from hy₀.2.1 hu)
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    rw [h, norm_cis] at h1
    exact lt_irrefl _ h1
  have hcisW : Continuous fun u : ℝ => cis (W u.toNNReal) := by
    unfold cis
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (hW.comp continuous_real_toNNReal)).mul continuous_const)
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 τ.coe_nonneg⟩
    ((diskSol_continuousOn hy₀).sub hcisW.continuousOn).norm
  obtain ⟨ε, hεe⟩ : ∃ ε : ℝ, ε = min ‖y₀ m - cis (W m.toNNReal)‖ 1 := ⟨_, rfl⟩
  have hε : 0 < ε := hεe ▸ lt_min (hpos m hm) one_pos
  obtain ⟨δ, hδ, H⟩ := forward35 W hW τ ε hε (hεe ▸ min_le_right _ _)
  have hfar : ∀ u ∈ Icc (0:ℝ) τ, ε ≤ ‖y₀ u - cis (W u.toNNReal)‖ := fun u hu =>
    hεe ▸ (min_le_left _ _).trans (hmin hu)
  refine ⟨ε/2, half_pos hε, δ, hδ, fun x hx => ?_⟩
  by_cases hxτ : x ≤ τ
  · have hx' : (x:ℝ) ∈ Icc (0:ℝ) τ := ⟨x.coe_nonneg, NNReal.coe_le_coe.2 hxτ⟩
    have hsub : Icc (0:ℝ) x ⊆ Icc 0 (τ:ℝ) := Icc_subset_Icc le_rfl hx'.2
    have hy : DiskSol W x ζ y₀ :=
      ⟨hy₀.1, hy₀.2.1.mono_left hsub, fun u hu => (hy₀.2.2 u (hsub hu)).mono hsub⟩
    refine ⟨⟨y₀, hy⟩, ?_⟩
    rw [radialMap_eq hy]
    have := hfar _ hx'
    rw [Real.toNNReal_coe] at this
    linarith
  · have hτx : τ ≤ x := (not_le.1 hxτ).le
    have htop := hfar τ ⟨τ.coe_nonneg, le_rfl⟩
    rw [Real.toNNReal_coe] at htop
    obtain ⟨y, hy, hd⟩ := H τ x hτx (by linarith) hx ζ y₀ hy₀ htop
    exact ⟨⟨y, hy⟩, by rwa [radialMap_eq hy]⟩

end IGBlueprint.Lib.N35_3
