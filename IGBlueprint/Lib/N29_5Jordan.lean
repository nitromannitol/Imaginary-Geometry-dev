import IGBlueprint.Lib.N30_1JordanChart
import IGBlueprint.Lib.N23_1DiskNoncut

/-! # A Jordan domain inside the unit disk: its closed disk chart and local connectedness. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Complex
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N29_5

theorem sphere_diff_preconnected {q : ℂ} (hq : q ∈ sphere (0 : ℂ) 1) :
    IsPreconnected (sphere (0 : ℂ) 1 \ {q}) := by
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (by rw [hq1]; norm_num)
  have e : sphere (0 : ℂ) 1 \ {q} =
      (fun t : ℝ => q * Complex.exp ((t : ℂ) * I)) '' Ioo 0 (2 * Real.pi) := by
    ext w
    constructor
    · rintro ⟨hw, hwq⟩
      set u := w / q with hu
      have hu1 : ‖u‖ = 1 := by
        rw [hu, norm_div, mem_sphere_zero_iff_norm.1 hw, hq1, div_one]
      have hune : u ≠ 1 := fun h => hwq (by
        rw [hu, div_eq_one_iff_eq hq0] at h
        exact h)
      have hexp : Complex.exp ((u.arg : ℂ) * I) = u := by
        have := Complex.norm_mul_exp_arg_mul_I u
        rwa [hu1, ofReal_one, one_mul] at this
      have harg : u.arg ≠ 0 := fun h => hune (by
        rw [h, ofReal_zero, zero_mul, Complex.exp_zero] at hexp
        exact hexp.symm)
      have hback : q * u = w := by rw [hu]; field_simp
      rcases lt_or_gt_of_ne harg with h | h
      · refine ⟨u.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩, ?_⟩
        show q * Complex.exp (((u.arg + 2 * Real.pi : ℝ) : ℂ) * I) = w
        have : Complex.exp (((u.arg + 2 * Real.pi : ℝ) : ℂ) * I) = u := by
          push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp]
        rw [this, hback]
      · refine ⟨u.arg, ⟨h, by linarith [Complex.arg_le_pi u, Real.pi_pos]⟩, ?_⟩
        show q * Complex.exp ((u.arg : ℂ) * I) = w
        rw [hexp, hback]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, hq1, Complex.norm_exp_ofReal_mul_I, mul_one]), fun h => ?_⟩
      have h1 : Complex.exp ((t : ℂ) * I) = 1 := by
        have h2 : q * Complex.exp ((t : ℂ) * I) = q * 1 := by rw [mul_one]; exact h
        exact mul_left_cancel₀ hq0 h2
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      have h3 : t = n * (2 * Real.pi) := by
        have h4 := congrArg Complex.im hn
        simpa using h4
      have hpi := Real.pi_pos
      have h5 : (0 : ℝ) < n := by
        have : (0 : ℝ) < n * (2 * Real.pi) := h3 ▸ ht.1
        exact pos_of_mul_pos_left this (by positivity)
      have h6 : (n : ℝ) < 1 := by
        have : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by rw [one_mul, ← h3]; exact ht.2
        exact lt_of_mul_lt_mul_right this (by positivity)
      have h7 : (0 : ℤ) < n := by exact_mod_cast h5
      have h8 : n < 1 := by exact_mod_cast h6
      omega
  rw [e]
  exact isPreconnected_Ioo.image _ (by fun_prop : Continuous fun t : ℝ =>
    q * Complex.exp ((t : ℂ) * I)).continuousOn

theorem jordanCurve_diff_preconnected {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) (p : ℂ) :
    IsPreconnected (Γ \ {p}) := by
  obtain ⟨γ, hc, hi, rfl⟩ := hΓ
  by_cases hp : p ∈ γ '' sphere 0 1
  · obtain ⟨q, hq, rfl⟩ := hp
    have e : γ '' sphere 0 1 \ {γ q} = γ '' (sphere (0 : ℂ) 1 \ {q}) := by
      rw [hi.image_sdiff_subset (singleton_subset_iff.2 hq), image_singleton]
    rw [e]
    exact (sphere_diff_preconnected hq).image _ (hc.mono sdiff_subset)
  · rw [sdiff_singleton_eq_self hp]
    have : IsConnected (sphere (0 : ℂ) 1) :=
      isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 zero_le_one
    exact this.isPreconnected.image _ hc

theorem frontier_pt {U : Set ℂ} (hopen : IsOpen U) (hbound : IsBounded U) :
    closure (pt '' U) = pt '' closure U ∧ frontier (pt '' U) = pt '' frontier U := by
  have hcl : closure (pt '' U) = pt '' closure U := by
    refine (closure_minimal (image_mono subset_closure) ?_).antisymm ?_
    · exact (hbound.isCompact_closure.image OnePoint.continuous_coe).isClosed
    · exact image_closure_subset_closure_image OnePoint.continuous_coe
  refine ⟨hcl, ?_⟩
  have ho : IsOpen (pt '' U) := OnePoint.isOpenMap_coe _ hopen
  rw [ho.frontier_eq, hcl, hopen.frontier_eq]
  exact (Set.image_sdiff OnePoint.coe_injective _ _).symm

/-- A Jordan domain inside the unit disk is a Jordan disk, and it is locally connected at each
boundary point. -/
theorem jordan_domain {U Γ : Set ℂ} (hΓ : IsJordanCurve Γ) (hopen : IsOpen U)
    (hconn : IsConnected U) (hsub : U ⊆ ball 0 1) (hfr : frontier U = Γ) :
    JordanDisk (pt '' U) ∧ ∀ p ∈ Γ, ∀ N ∈ 𝓝 p, ∃ M ∈ 𝓝 p, ∃ S : Set ℂ,
      IsPreconnected S ∧ U ∩ M ⊆ S ∧ S ⊆ U ∩ N := by
  have hbound : IsBounded U := isBounded_ball.subset hsub
  obtain ⟨G, hG⟩ := N30_1JordanChart.exists_extended_of_jordan_frontier hΓ hopen hconn hbound hfr
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, hccl⟩ := id hG
  have hclD : closure disc = pt '' closedBall (0 : ℂ) 1 := by
    change closure (pt '' ball (0 : ℂ) 1) = _
    rw [(frontier_pt isOpen_ball isBounded_ball).1, closure_ball _ one_ne_zero]
  have hcl : closure ((ball (0 : ℂ) 1)) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hmapcl : MapsTo G (closure disc) (pt '' closure U) := by
    have h := (show MapsTo G disc (pt '' U) from hbij.mapsTo).closure_of_continuousOn hccl
    rwa [(frontier_pt hopen hbound).1] at h
  set F : ℂ → ℂ := fun z => value (G (pt z)) with hF
  have hGF : ∀ z ∈ closedBall (0 : ℂ) 1, G (pt z) = pt (F z) ∧ F z ∈ closure U := by
    intro z hz
    obtain ⟨w, hw, h⟩ := hmapcl (hclD ▸ mem_image_of_mem pt hz)
    have e : F z = w := by simp only [hF, ← h]; rfl
    exact ⟨by rw [e, h], e ▸ hw⟩
  have hFc : ContinuousOn F (closedBall 0 1) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    have h1 : ContinuousOn (fun z => G (pt z)) (closedBall 0 1) :=
      hccl.comp OnePoint.continuous_coe.continuousOn fun z hz => hclD ▸ mem_image_of_mem pt hz
    exact h1.congr fun z hz => (hGF z hz).1.symm
  have hb : BijOn F (ball 0 1) U := by
    refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, h⟩ := hbij.mapsTo (show pt z ∈ disc from mem_image_of_mem pt hz)
      have e : F z = y := by simp only [hF, ← h]; rfl
      exact e ▸ hy
    · have h1 : G (pt z) = G (pt w) := by
        rw [(hGF z (ball_subset_closedBall hz)).1, (hGF w (ball_subset_closedBall hw)).1, h]
      exact OnePoint.coe_injective (hbij.injOn (mem_image_of_mem pt hz)
        (mem_image_of_mem pt hw) h1)
    · obtain ⟨x, ⟨z, hz, rfl⟩, h⟩ := hbij.surjOn (mem_image_of_mem pt hy)
      refine ⟨z, hz, ?_⟩
      simp only [hF, h]
      rfl
  have hd : DifferentiableOn ℂ F (ball 0 1) := by
    intro z hz
    refine (hdiff z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
    rw [(hGF z (ball_subset_closedBall hz)).1]
    exact OnePoint.coe_ne_infty _
  have hout : ∀ z ∈ sphere (0 : ℂ) 1, F z ∉ U := by
    intro z hz h
    obtain ⟨w, hw, e⟩ := hb.surjOn h
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    set r : ℝ := (1 - ‖w‖) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    have hrsub : closedBall w r ⊆ ball (0 : ℂ) 1 := by
      intro x hx
      rw [mem_ball_zero_iff]
      have h1 : ‖x - w‖ ≤ r := by rw [← dist_eq_norm]; exact hx
      have h2 := norm_le_norm_sub_add x w
      linarith
    have han : AnalyticAt ℂ F w := hd.analyticAt (isOpen_ball.mem_nhds hw)
    have hopenmap : 𝓝 (F w) ≤ map F (𝓝 w) := by
      rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
      · exfalso
        have h1 : ∀ᶠ x in 𝓝[≠] w, F x = F w ∧ x ∈ ball (0 : ℂ) 1 :=
          (h.and (isOpen_ball.mem_nhds hw)).filter_mono nhdsWithin_le_nhds
        obtain ⟨x, ⟨hx1, hx2⟩, hxw⟩ := (h1.and self_mem_nhdsWithin).exists
        exact hxw (hb.injOn hx2 hw hx1)
      · exact h
    have himg : F '' ball w r ∈ 𝓝 (F w) := hopenmap (image_mem_map (ball_mem_nhds w hr0))
    have hzc : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have h1 : ∀ᶠ x in 𝓝[ball (0 : ℂ) 1] z, F x ∈ F '' ball w r := by
      have h2 : Tendsto F (𝓝[ball (0 : ℂ) 1] z) (𝓝 (F z)) :=
        (hFc z hzc).mono ball_subset_closedBall
      rw [← e] at h2
      exact h2.eventually_mem himg
    have hzcl : z ∈ closure (ball (0 : ℂ) 1) := hcl.symm ▸ hzc
    have : (𝓝[ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzcl
    have h3 : ∀ᶠ x in 𝓝[ball (0 : ℂ) 1] z, x ∈ closedBall w r := by
      filter_upwards [h1, self_mem_nhdsWithin] with x hx hxD
      obtain ⟨x', hx', e'⟩ := hx
      rw [← hb.injOn (hrsub (ball_subset_closedBall hx')) hxD e']
      exact ball_subset_closedBall hx'
    have h4 : z ∈ closedBall w r := isClosed_closedBall.mem_of_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds) h3
    have h5 := mem_ball_zero_iff.1 (hrsub h4)
    linarith
  have hbdy : ∀ z ∈ sphere (0 : ℂ) 1, F z ∈ Γ := by
    intro z hz
    rw [← hfr, hopen.frontier_eq]
    exact ⟨(hGF z (sphere_subset_closedBall hz)).2, hout z hz⟩
  have hinj : InjOn F (closedBall 0 1) := by
    have split : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ ball (0 : ℂ) 1 ∨ z ∈ sphere (0 : ℂ) 1 := by
      intro z hz
      rwa [← ball_union_sphere] at hz
    intro z hz w hw h
    rcases split z hz with hz' | hz' <;> rcases split w hw with hw' | hw'
    · exact hb.injOn hz' hw' h
    · exact absurd (h ▸ hb.mapsTo hz') (hout w hw')
    · exact absurd (h.symm ▸ hb.mapsTo hw') (hout z hz')
    · refine N23_1.disk_boundary_unique_of_noncut (F := F) (U := U) (p := F z)
        (hcl ▸ hFc) hd hb hopen hsub ?_ hz' hw' rfl h.symm
      rw [hfr]
      exact jordanCurve_diff_preconnected hΓ _
  refine ⟨⟨G, hG, ?_⟩, fun p hp N hN => ?_⟩
  · rw [hclD]
    rintro x ⟨z, hz, rfl⟩ y ⟨w, hw, rfl⟩ h
    rw [(hGF z hz).1, (hGF w hw).1] at h
    rw [hinj hz hw (OnePoint.coe_injective h)]
  · have hpcl : p ∈ closure U := by
      rw [← hfr] at hp
      exact hp.1
    have himg : closure U ⊆ F '' closedBall 0 1 := by
      refine closure_minimal ?_ ((isCompact_closedBall _ _).image_of_continuousOn hFc).isClosed
      rw [← hb.image_eq]
      exact image_mono ball_subset_closedBall
    obtain ⟨ζ, hζ, hFζ⟩ := himg hpcl
    have hN' : ∀ᶠ x in 𝓝[closedBall 0 1] ζ, F x ∈ N := (hFc ζ hζ).eventually_mem (hFζ ▸ hN)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hN'
    have hK : IsCompact (closedBall (0 : ℂ) 1 \ ball ζ δ) :=
      (isCompact_closedBall _ _).diff isOpen_ball
    have hFK : IsClosed (F '' (closedBall (0 : ℂ) 1 \ ball ζ δ)) :=
      (hK.image_of_continuousOn (hFc.mono sdiff_subset)).isClosed
    refine ⟨(F '' (closedBall (0 : ℂ) 1 \ ball ζ δ))ᶜ, hFK.isOpen_compl.mem_nhds ?_,
      F '' (ball ζ δ ∩ ball 0 1), ?_, ?_, ?_⟩
    · rintro ⟨x, hx, e⟩
      exact hx.2 (hinj hx.1 hζ (e.trans hFζ.symm) ▸ mem_ball_self hδ)
    · exact ((convex_ball ζ δ).inter (convex_ball 0 1)).isPreconnected.image _
        (hFc.mono (inter_subset_right.trans ball_subset_closedBall))
    · rintro y ⟨hy, hyM⟩
      obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
      refine ⟨x, ⟨?_, hx⟩, rfl⟩
      by_contra h
      exact hyM ⟨x, ⟨ball_subset_closedBall hx, h⟩, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨hb.mapsTo hx.2, hball ⟨hx.1, ball_subset_closedBall hx.2⟩⟩

end IGBlueprint.Lib.N29_5
