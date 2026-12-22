import IGBlueprint.Lib.N31_7FinDefs
import IGBlueprint.Lib.N28_4FinBase

/-!
# Node 31.7: base points on both sides of a ray

`exists_base_side`: near an isolated point of a stopped path there is, on either side of the path, a rational base point whose
closest point is attained first at an isolated time (after `N28_4Fin.exists_base`). `ball_side`: the free disc about such a base
point is on the same side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin

variable {x : ℝ → ℂ} {z : ℂ} {T s₀ : ℝ}

/-- **A base point on a given side.** -/
theorem exists_base_side (hx : Ridge x z) {q : ℕ → ℂ} (hq : DenseRange q) (h0 : s₀ < T) (hiso : Iso x T s₀)
    {f : Flattening} (hf : f.straight (pass x) s₀) (e : Side) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ m, Based x z T (q m) ∧ dist (q m) (x s₀) < ρ₀ ∧ 0 < e.sign * (f.F (q m)).im := by
  classical
  obtain ⟨-, hf0, N, hN, -, hreal⟩ := hf
  obtain ⟨d₁, hd₁, hc₁, hi₁⟩ := hx.arc s₀
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨d, hd, hdT, hdd, hdε⟩ : ∃ d > 0, s₀ + d < T ∧ d ≤ d₁ ∧ d < ε := by
    have h1 : 0 < T - s₀ := by linarith
    have h2 := min_le_left (min ((T - s₀) / 2) d₁) (ε / 2)
    have h3 := min_le_right (min ((T - s₀) / 2) d₁) (ε / 2)
    have h4 := min_le_left ((T - s₀) / 2) d₁
    have h5 := min_le_right ((T - s₀) / 2) d₁
    exact ⟨min (min ((T - s₀) / 2) d₁) (ε / 2), by positivity, by linarith, by linarith,
      by linarith⟩
  have hinj : InjOn x (Icc (s₀ - d) (s₀ + d)) :=
    hi₁.mono (Icc_subset_Icc (by linarith) (by linarith))
  have harc : ∀ r ∈ Icc (s₀ - d) (s₀ + d), (f.F (x r)).im = 0 := fun r hr => hreal r (hεN (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]))
  -- the remainder of the stopped path is far away
  set K := closure (x '' (Iic T \ Ioo (s₀ - d) (s₀ + d))) with hK
  have hK0 : x s₀ ∉ K := hiso _ (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl (x s₀) hK0
  have hKfar : ∀ w ∈ K, ρ ≤ dist w (x s₀) := fun w hw => by
    by_contra hcon
    exact hρK (Metric.mem_ball.2 (not_le.1 hcon)) hw
  have hzK : z ∈ K := by
    refine mem_closure_of_tendsto hx.bot ?_
    filter_upwards [eventually_le_atBot (s₀ - d)] with r hr
    exact ⟨r, ⟨mem_Iic.2 (by linarith), fun h => by linarith [h.1]⟩, rfl⟩
  -- a rational base point off the path
  have he : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  obtain ⟨m, hm1, hm3, hm0⟩ : ∃ m, dist (q m) (x s₀) < ρ / 2 ∧ dist (q m) (x s₀) < ρ₀ ∧ 0 < e.sign * (f.F (q m)).im := by
    have hS : IsOpen (f.F ⁻¹' {w | 0 < e.sign * w.im}) :=
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).preimage f.F.continuous
    have hG : IsOpen (Metric.ball (x s₀) (min (ρ / 2) ρ₀) ∩ f.F ⁻¹' {w | 0 < e.sign * w.im}) := Metric.isOpen_ball.inter hS
    have hne : (Metric.ball (x s₀) (min (ρ / 2) ρ₀) ∩ f.F ⁻¹' {w | 0 < e.sign * w.im}).Nonempty := by
      have h1 : Tendsto (fun t : ℝ => f.F.symm ((e.sign * t : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝 (x s₀)) := by
        have h2 : Continuous fun t : ℝ => f.F.symm ((e.sign * t : ℝ) * Complex.I) :=
          f.F.symm.continuous.comp (by fun_prop)
        have h3 := h2.tendsto 0
        rw [mul_zero, Complex.ofReal_zero, zero_mul, ← hf0, f.F.symm_apply_apply] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      obtain ⟨t, h4, h5⟩ := ((h1.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < min (ρ / 2) ρ₀))).and
        self_mem_nhdsWithin).exists
      refine ⟨_, h4, ?_⟩
      have h6 : (0 : ℝ) < t := h5
      show 0 < e.sign * (f.F (f.F.symm ((e.sign * t : ℝ) * Complex.I))).im
      rw [f.F.apply_symm_apply]
      simpa [← mul_assoc, he] using h6
    obtain ⟨m, hw1, hw2⟩ := hq.exists_mem_open hG hne
    exact ⟨m, (Metric.mem_ball.1 hw1).trans_le (min_le_left _ _), (Metric.mem_ball.1 hw1).trans_le (min_le_right _ _), hw2⟩
  have hm2 : (f.F (q m)).im ≠ 0 := fun h => by rw [h, mul_zero] at hm0; exact lt_irrefl _ hm0
  set a := q m with ha
  have hfar : ∀ r ≤ T, r ∉ Ioo (s₀ - d) (s₀ + d) → ρ / 2 < dist (x r) a := fun r hr hr' => by
    have h1 := hKfar (x r) (subset_closure ⟨r, ⟨hr, hr'⟩, rfl⟩)
    have h2 := dist_triangle (x r) a (x s₀)
    linarith
  -- the closest point
  have hφ : Continuous fun r => dist (x r) a := hx.cont.dist continuous_const
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (show s₀ - d ≤ s₀ + d by linarith)) hφ.continuousOn
  set D := dist (x t₀) a with hD
  have hD1 : D < ρ / 2 := by
    refine lt_of_le_of_lt (hmin ⟨by linarith, by linarith⟩ : D ≤ dist (x s₀) a) ?_
    exact (dist_comm _ _).trans_lt hm1
  have hD0 : 0 < D := dist_pos.2 fun he => hm2 (by rw [← he]; exact harc t₀ ht₀)
  have hle : ∀ t ≤ T, D ≤ dist (x t) a := fun t ht => by
    by_cases h1 : t ∈ Ioo (s₀ - d) (s₀ + d)
    · exact hmin (Ioo_subset_Icc_self h1)
    · exact (hD1.trans (hfar t ht h1)).le
  set M := {t ∈ Icc (s₀ - d) (s₀ + d) | dist (x t) a = D} with hM
  have hMc : IsCompact M := isCompact_Icc.inter_right (isClosed_eq hφ continuous_const)
  obtain ⟨s₁, hs₁, hs₁l⟩ := hMc.exists_isLeast ⟨t₀, ht₀, rfl⟩
  have hs₁I : s₁ ∈ Ioo (s₀ - d) (s₀ + d) := by
    by_contra h1
    have h2 := hfar s₁ (by linarith [hs₁.1.2]) h1
    rw [hs₁.2] at h2; linarith
  have hds : ds a T x = D := by
    have hbdd : BddBelow (range fun r : {r : ℚ // (r : ℝ) < T} => dist (x r) a) :=
      ⟨0, by rintro _ ⟨r, rfl⟩; exact dist_nonneg⟩
    have hneT : Nonempty {r : ℚ // (r : ℝ) < T} := by
      obtain ⟨r, hr⟩ := exists_rat_lt T; exact ⟨⟨r, hr⟩⟩
    refine le_antisymm (le_of_forall_pos_lt_add fun e he => ?_)
      (le_ciInf fun r => hle r r.2.le)
    have h1 : ∀ᶠ r in 𝓝 s₁, dist (x r) a < D + e ∧ r < T :=
      ((hφ.tendsto s₁).eventually (gt_mem_nhds (by rw [hs₁.2]; linarith))).and
        (gt_mem_nhds (by linarith [hs₁I.2]))
    obtain ⟨A, hA, hAo, hsA⟩ := mem_nhds_iff.1 h1
    obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hAo ⟨s₁, hsA⟩
    obtain ⟨h2, h3⟩ := hA hr
    exact lt_of_le_of_lt (ciInf_le hbdd ⟨r, h3⟩) h2
  have hft : ft a T x = s₁ := by
    -- the infimum is reached exactly from `s₁` on
    have h1 : ∀ r : ℚ, attn a T x r → s₁ ≤ r := fun r hr => by
      by_contra hcon
      push Not at hcon
      -- on the past of `r` the distance is bounded away from the infimum
      have h2 : ∃ e > 0, ∀ t ≤ (r : ℝ), D + e ≤ dist (x t) a := by
        by_cases h3 : s₀ - d ≤ r
        · obtain ⟨t₁, ht₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h3)
            hφ.continuousOn
          have h4 : D < dist (x t₁) a := by
            refine lt_of_le_of_ne (hle t₁ (by linarith [ht₁.2, hs₁I.2])) fun he => ?_
            have := hs₁l ⟨⟨ht₁.1, by linarith [ht₁.2, hs₁I.2]⟩, he.symm⟩
            linarith [ht₁.2]
          refine ⟨min (dist (x t₁) a - D) (ρ / 2 - D), lt_min (by linarith) (by linarith),
            fun t ht => ?_⟩
          rcases le_total (s₀ - d) t with h5 | h5
          · have : dist (x t₁) a ≤ dist (x t) a := hmin₁ ⟨h5, ht⟩
            linarith [min_le_left (dist (x t₁) a - D) (ρ / 2 - D)]
          · have := hfar t (by linarith) fun h6 => by linarith [h6.1]
            linarith [min_le_right (dist (x t₁) a - D) (ρ / 2 - D)]
        · push Not at h3
          refine ⟨ρ / 2 - D, by linarith, fun t ht => ?_⟩
          have := hfar t (by linarith) fun h6 => by linarith [h6.1]
          linarith
      obtain ⟨e, he, h3⟩ := h2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
      obtain ⟨u, hu, hu'⟩ := hr.2 n
      have := h3 u (by exact_mod_cast hu)
      rw [hds] at hu'; linarith
    have h2 : ∀ r : ℚ, s₁ < r → (r : ℝ) < T → attn a T x r := fun r hr hrT => by
      refine ⟨hrT, fun n => ?_⟩
      have h3 : ∀ᶠ u in 𝓝 s₁, dist (x u) a < D + 1 / ((n : ℝ) + 1) ∧ u < r :=
        ((hφ.tendsto s₁).eventually (gt_mem_nhds (by
          rw [hs₁.2]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))).and (gt_mem_nhds hr)
      obtain ⟨A, hA, hAo, hsA⟩ := mem_nhds_iff.1 h3
      obtain ⟨u, hu⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hAo ⟨s₁, hsA⟩
      obtain ⟨h4, h5⟩ := hA hu
      exact ⟨u, by exact_mod_cast h5.le, by rw [hds]; exact h4⟩
    have hs₁T : s₁ < T := by linarith [hs₁I.2]
    have hlb : ∀ r : ℚ, s₁ ≤ if attn a T x r then (r : ℝ) else T := fun r => by
      split_ifs with h3
      · exact h1 r h3
      · exact hs₁T.le
    refine le_antisymm (le_of_forall_pos_lt_add fun e he => ?_) (le_ciInf hlb)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show s₁ < min T (s₁ + e) from
      lt_min hs₁T (by linarith))
    refine lt_of_le_of_lt (ciInf_le ⟨s₁, by rintro _ ⟨r, rfl⟩; exact hlb r⟩ r) ?_
    rw [ite_eq_left (h2 r hr1 (hr2.trans_le (min_le_left _ _)))]
    exact hr2.trans_le (min_le_right _ _)
  refine ⟨m, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hm3, hm0⟩ <;> rw [← ha]
  · rw [hft]; linarith [hs₁I.2]
  · rw [hft]
    intro V hV hcl
    obtain ⟨W, hWV, hWo, hsW⟩ := mem_nhds_iff.1 hV
    have hsub : x '' (Iic T \ V) ⊆ K ∪ x '' (Icc (s₀ - d) (s₀ + d) \ W) := by
      rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
      by_cases h1 : r ∈ Ioo (s₀ - d) (s₀ + d)
      · exact Or.inr ⟨r, ⟨Ioo_subset_Icc_self h1, fun h2 => hr2 (hWV h2)⟩, rfl⟩
      · exact Or.inl (subset_closure ⟨r, ⟨hr1, h1⟩, rfl⟩)
    have hcl' : IsClosed (K ∪ x '' (Icc (s₀ - d) (s₀ + d) \ W)) :=
      isClosed_closure.union ((isCompact_Icc.diff hWo).image hx.cont).isClosed
    rcases closure_minimal hsub hcl' hcl with h1 | ⟨r, ⟨hr1, hr2⟩, hr3⟩
    · have h2 := hKfar _ h1
      have h3 := dist_triangle (x s₁) a (x s₀)
      rw [hs₁.2] at h3; linarith
    · exact hr2 (hinj hr1 (Ioo_subset_Icc_self hs₁I) hr3 ▸ hsW)
  · rw [hft]
    intro h1
    have h2 := hKfar z hzK
    have h3 := dist_triangle (x s₁) a (x s₀)
    rw [hs₁.2, h1] at h3; linarith
  · rw [hft, hds]; exact hs₁.2
  · rw [hds]; exact hD0
  · rw [hds]; exact hle

/-- Near a point of an arc the points of the arc are the points at height zero, and the free disc is on one side. -/
theorem ball_side (hx : Ridge x z) (h0 : s₀ < T) {f : Flattening} (hf : f.straight (pass x) s₀) :
    ∃ ρ > 0, ∀ (a : ℂ) (r : ℝ) (e : Side), 0 < e.sign * (f.F a).im → 0 < r → (∀ t ≤ T, r ≤ dist (x t) a) →
      Metric.ball a r ⊆ Metric.ball (x s₀) ρ → ∀ w ∈ Metric.ball a r, 0 < e.sign * (f.F w).im := by
  obtain ⟨-, hf0, N, hN, hmono, hreal⟩ := hf
  obtain ⟨d₁, hd₁, hN₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN (Iic_mem_nhds h0))
  rw [Real.closedBall_eq_Icc] at hN₁
  have hst : N27_3Fin.Straight f.F x s₀ d₁ :=
    ⟨hd₁, hf0, fun u hu v hv huv => hmono (hN₁ hu).1 (hN₁ hv).1 huv, fun u hu => hreal u (hN₁ hu).1⟩
  obtain ⟨ρ, hρ, hρa⟩ := Metric.mem_nhds_iff.1 (hst.on_arc hx.cont.continuousOn)
  refine ⟨ρ, hρ, fun a r e ha hr hfar hsub w hw => ?_⟩
  by_contra hcon
  have him : IsPreconnected ((fun w => e.sign * (f.F w).im) '' Metric.ball a r) :=
    (convex_ball _ _).isPreconnected.image _
      (continuous_const.mul (Complex.continuous_im.comp f.F.continuous)).continuousOn
  obtain ⟨v, hv, hv0⟩ := him.Icc_subset ⟨w, hw, rfl⟩ ⟨a, Metric.mem_ball_self hr, rfl⟩ ⟨not_lt.1 hcon, ha.le⟩
  have h1 : (f.F v).im = 0 := by
    rcases mul_eq_zero.1 hv0 with h | h
    · cases e <;> simp [Side.sign] at h
    · exact h
  obtain ⟨u, hu, rfl⟩ := hρa (hsub hv) h1
  exact absurd (Metric.mem_ball.1 hv) (not_lt.2 (hfar u (hN₁ hu).2))

end IGBlueprint.Lib.N31_7Fin
