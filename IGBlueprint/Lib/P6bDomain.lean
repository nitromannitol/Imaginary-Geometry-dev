import IGBlueprint.Lib.P6bDefs
import IGBlueprint.Lib.N80_1GreenDisk
import IGBlueprint.Lib.HarmRemovable
import IGBlueprint.Lib.N78_MyeAdm
import IGBlueprint.Lib.SphereTopology

/-!
The inverted domain (statement S1): it is open, connected, contains 0, is Greenian and not the
plane, no component of its complement in the sphere is a point, and the inverted mean is harmonic
on it, 0 included.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Metric Topology InnerProductSpace

namespace IGBlueprint.Lib.P6b

open IGBlueprint.Lib.SphereTopology

variable {U : Window} {a : ℂ} {m : ℂ → ℝ}

lemma back_push (v : ℂ) : back a (push a v) = v := by
  simp [back, push]

lemma push_back (y : ℂ) : push a (back a y) = y := by
  simp [back, push]

/-- Near 0 the map back to the domain goes far out. -/
lemma exists_far (a : ℂ) (B : ℝ) : ∃ r > (0 : ℝ), ∀ y : ℂ, ‖y‖ < r → y ≠ 0 → B < ‖back a y‖ := by
  have hpos : (0 : ℝ) < |B| + ‖a‖ + 1 := by positivity
  refine ⟨(|B| + ‖a‖ + 1)⁻¹, inv_pos.2 hpos, fun y hy hy0 => ?_⟩
  have hy' : (0 : ℝ) < ‖y‖ := norm_pos_iff.2 hy0
  have h1 : |B| + ‖a‖ + 1 < ‖y⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ hy' hpos).1 hy
  have h2 : ‖y⁻¹‖ - ‖a‖ ≤ ‖back a y‖ := by
    have := norm_sub_norm_le y⁻¹ (-a)
    rwa [norm_neg, sub_neg_eq_add, add_comm y⁻¹] at this
  have := le_abs_self B
  linarith

lemma isOpen_dt (h : Dom U m a) : IsOpen (dt U a) := by
  obtain ⟨R, hR⟩ := h.outer
  rw [isOpen_iff_mem_nhds]
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    obtain ⟨r, hr, hfar⟩ := exists_far a R
    refine mem_of_superset (ball_mem_nhds 0 hr) fun z hz => ?_
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · exact Or.inr (hR _ (hfar z (by simpa using hz) hz0))
  · have hmem : back a y ∈ points U := hy.resolve_left hy0
    have hc : ContinuousAt (back a) y := continuousAt_const.add (continuousAt_inv₀ hy0)
    have : back a ⁻¹' points U ∈ 𝓝 y := hc.preimage_mem_nhds (U.isOpen.mem_nhds hmem)
    exact mem_of_superset this fun z hz => Or.inr hz

lemma points_Dt (h : Dom U m a) : points (Dt U a) = dt U a :=
  (isOpen_dt h).interior_eq

lemma image_push (h : a ∉ points U) : push a '' points U = dt U a \ {0} := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hva : v - a ≠ 0 := sub_ne_zero.2 fun e => h (e ▸ hv)
    exact ⟨Or.inr (by rwa [back_push]), inv_ne_zero hva⟩
  · rintro ⟨hy, hy0⟩
    exact ⟨back a y, hy.resolve_left hy0, push_back y⟩

lemma isConnected_dt (h : Dom U m a) : IsConnected (dt U a) := by
  have h1 : IsPreconnected (dt U a \ {0}) := by
    rw [← image_push h.centre]
    refine h.mean.2.2.1.isPreconnected.image _ fun v hv => ?_
    have hva : v - a ≠ 0 := sub_ne_zero.2 fun e => h.centre (e ▸ hv)
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hva).continuousWithinAt
  refine ⟨⟨0, Or.inl rfl⟩, h1.subset_closure sdiff_subset fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_dt h) 0 hy
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hmin : (0 : ℝ) < min ε r / 2 := by
      have := lt_min hε hr
      positivity
    have hn : ‖((min ε r / 2 : ℝ) : ℂ)‖ = min ε r / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hmin.le]
    refine ⟨((min ε r / 2 : ℝ) : ℂ), ⟨hsub ?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, hn]
      linarith [min_le_right ε r]
    · rw [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact hmin.ne'
    · rw [dist_zero_left, hn]
      linarith [min_le_left ε r]
  · exact subset_closure ⟨hy, hy0⟩

/-! ### The complement -/

/-- Every component of the complement of the domain in the plane has more than one point. -/
lemma comp_nontrivial (h : Dom U m a) {x : ℂ} (hx : x ∉ points U) :
    (connectedComponentIn (points U)ᶜ x).Nontrivial := by
  obtain ⟨R, hR⟩ := h.outer
  have hxS : pt x ∈ (onSphere U)ᶜ := by
    rintro ⟨v, hv, e⟩
    exact hx (OnePoint.coe_injective e ▸ hv)
  set A := connectedComponentIn (onSphere U)ᶜ (pt x) with hA
  have hAS : A ⊆ (onSphere U)ᶜ := connectedComponentIn_subset _ _
  have hxA : pt x ∈ A := mem_connectedComponentIn hxS
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  set Kb : Set Sph := pt '' closedBall (0 : ℂ) R with hKb
  have hKbc : IsClosed Kb :=
    ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed
  have hcover : ∀ p ∈ (onSphere U)ᶜ, p = pole ∨ p ∈ Kb := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe v =>
      refine Or.inr ⟨v, ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_contra hv
      exact hp ⟨v, hR v (not_le.1 hv), rfl⟩
  have hxK : pt x ∈ Kb := (hcover _ hxS).resolve_left (OnePoint.coe_ne_infty x)
  have hpole : pole ∉ A := by
    intro hp
    obtain ⟨p, -, hp1, hp2⟩ := isPreconnected_closed_iff.1 hAc {pole} Kb isClosed_singleton
      hKbc (fun q hq => hcover q (hAS hq)) ⟨pole, hp, rfl⟩ ⟨pt x, hxA, hxK⟩
    rw [mem_singleton_iff] at hp1
    obtain ⟨v, -, e⟩ := hp1 ▸ hp2
    exact OnePoint.coe_ne_infty v e
  have hnt : A.Nontrivial := h.parts A ⟨pt x, hxS, rfl⟩ hpole
  set B : Set ℂ := pt ⁻¹' A with hB
  have hAB : pt '' B = A := by
    refine Set.image_preimage_eq_of_subset fun p hp => ?_
    induction p using OnePoint.rec with
    | infty => exact (hpole hp).elim
    | coe v => exact ⟨v, rfl⟩
  have hBc : IsPreconnected B := by
    have : IsPreconnected (pt '' B) := hAB ▸ hAc
    exact OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 this
  have hBF : B ⊆ (points U)ᶜ := fun v hv hvU => hAS hv ⟨v, hvU, rfl⟩
  have hsub : B ⊆ connectedComponentIn (points U)ᶜ x := hBc.subset_connectedComponentIn hxA hBF
  obtain ⟨p, hp, q, hq, hpq⟩ := hnt
  rw [← hAB] at hp hq
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  exact ⟨v, hsub hv, w, hsub hw, fun e => hpq (e ▸ rfl)⟩

lemma toPole_pt_of_ne {w : ℂ} (hw : w ≠ a) : toPole a (pt w) = pt (push a w) := by
  rw [toPole_apply_pt, invert_pt_of_ne (sub_ne_zero.2 hw)]
  rfl

lemma toPole_pole : toPole a pole = pt 0 := rfl

/-- In the sphere the complement of the inverted domain is the image of the complement of the
domain. -/
lemma compl_onSphere_Dt (h : Dom U m a) :
    (onSphere (Dt U a))ᶜ = toPole a '' (pt '' (points U)ᶜ) := by
  have key : ∀ p : Sph, toPole a p ∈ onSphere (Dt U a) ↔ p ∉ pt '' (points U)ᶜ := by
    intro p
    rw [onSphere, points_Dt h]
    induction p using OnePoint.rec with
    | infty =>
      refine iff_of_true ⟨0, Or.inl rfl, (toPole_pole (a := a)).symm⟩ ?_
      rintro ⟨v, -, e⟩
      exact OnePoint.coe_ne_infty v e
    | coe w =>
      change toPole a (pt w) ∈ pt '' dt U a ↔ pt w ∉ pt '' (points U)ᶜ
      have hw : pt w ∈ pt '' (points U)ᶜ ↔ w ∉ points U :=
        OnePoint.coe_injective.mem_set_image
      rw [hw, not_not]
      by_cases hwa : w = a
      · subst hwa
        rw [toPole_self]
        refine iff_of_false ?_ h.centre
        rintro ⟨v, -, e⟩
        exact OnePoint.coe_ne_infty v e
      · have hne : push a w ≠ 0 := inv_ne_zero (sub_ne_zero.2 hwa)
        have hm : pt (push a w) ∈ pt '' dt U a ↔ push a w ∈ dt U a :=
          OnePoint.coe_injective.mem_set_image
        rw [toPole_pt_of_ne hwa, hm]
        constructor
        · intro hd
          have := hd.resolve_left hne
          rwa [back_push] at this
        · intro hwU
          exact Or.inr (by rwa [back_push])
  ext q
  obtain ⟨p, rfl⟩ := (toPole a).surjective q
  rw [(toPole a).injective.mem_set_image, mem_compl_iff, key, not_not]

lemma thickBoundary_Dt (h : Dom U m a) : thickBoundary (Dt U a) := by
  intro A hA
  rw [compl_onSphere_Dt h] at hA
  obtain ⟨q, hq, rfl⟩ := hA
  obtain ⟨p, ⟨x, hx, rfl⟩, rfl⟩ := hq
  have hmem : pt x ∈ pt '' (points U)ᶜ := mem_image_of_mem _ hx
  rw [← (toPole a).image_connectedComponentIn hmem]
  refine Nontrivial.image ?_ (toPole a).injective
  have hsub : pt '' connectedComponentIn (points U)ᶜ x
      ⊆ connectedComponentIn (pt '' (points U)ᶜ) (pt x) :=
    (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx))
        (image_mono (connectedComponentIn_subset _ _))
  exact ((comp_nontrivial h hx).image OnePoint.coe_injective).mono hsub

lemma Dt_ne_top (h : Dom U m a) : Dt U a ≠ ⊤ := by
  obtain ⟨v, hv, hva⟩ := (comp_nontrivial h h.centre).exists_ne a
  have hvU : v ∉ points U := connectedComponentIn_subset _ _ hv
  intro htop
  have h1 : push a v ∈ points (Dt U a) := by rw [htop]; exact mem_univ _
  rw [points_Dt h] at h1
  have := h1.resolve_left (inv_ne_zero (sub_ne_zero.2 hva))
  exact hvU (by rwa [back_push] at this)

/-- Every open set inside the inverted domain carries a zero boundary field. -/
lemma admissible_of_subset (h : Dom U m a) (V : Window) (hV : (V : Set ℂ) ⊆ dt U a) :
    LQGMetric.ZBAdmissible V := by
  obtain ⟨v, hv, hva⟩ := (comp_nontrivial h h.centre).exists_ne a
  set C := connectedComponentIn (points U)ᶜ a with hC
  have haC : a ∈ C := mem_connectedComponentIn h.centre
  refine IGBlueprint.Lib.N78_Mye.zbAdmissible_of_connected (K := toPole a '' (pt '' C))
    (z₀ := push a v) ?_ ?_ ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).image
      _ (toPole a).continuous.continuousOn
  · exact ⟨pt v, mem_image_of_mem _ hv, toPole_pt_of_ne hva⟩
  · exact ⟨pt a, mem_image_of_mem _ haC, toPole_self a⟩
  · intro z hz hzK
    have h1 : pt z ∈ onSphere (Dt U a) := by
      refine mem_image_of_mem _ ?_
      rw [points_Dt h]
      exact hV hz
    have h2 : pt z ∈ (onSphere (Dt U a))ᶜ := by
      rw [compl_onSphere_Dt h]
      exact image_mono (image_mono (connectedComponentIn_subset _ _)) hzK
    exact h2 h1

lemma greenian_Dt (h : Dom U m a) : Greenian (Dt U a) :=
  ⟨⟨0, by rw [points_Dt h]; exact Or.inl rfl⟩,
    admissible_of_subset h _ (points_Dt h).subset⟩

/-! ### The mean -/

lemma harmonicAt_mInv_of_ne (h : Dom U m a) {y : ℂ} (hy0 : y ≠ 0) (hy : back a y ∈ points U) :
    HarmonicAt (mInv a m) y := by
  have hT : AnalyticAt ℂ (back a) y := analyticAt_const.add (analyticAt_inv hy0)
  have h1 : HarmonicAt (fun z => m (back a z)) y :=
    IGBlueprint.Lib.N80GreenDisk.harmonicAt_comp (u := m) (T := back a)
      (h.mean.2.2.2 _ hy) hT
  refine (harmonicAt_congr_nhds ?_).2 h1
  filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with z hz
  exact ite_eq_right hz

lemma harmonicAt_mInv_zero (h : Dom U m a) : HarmonicAt (mInv a m) 0 := by
  obtain ⟨R₁, hR₁⟩ := h.outer
  obtain ⟨R₂, C, hC⟩ := h.bounded
  obtain ⟨r, hr, hfar⟩ := exists_far a (max R₁ R₂)
  have hin : ∀ z ∈ ball (0 : ℂ) r \ {0},
      z ≠ 0 ∧ back a z ∈ points U ∧ |m (back a z)| ≤ C := by
    rintro z ⟨hz, hz0⟩
    have hz0' : z ≠ 0 := hz0
    have hz' := hfar z (by simpa using hz) hz0'
    have hU := hR₁ _ (lt_of_le_of_lt (le_max_left _ _) hz')
    exact ⟨hz0', hU, hC _ (lt_of_le_of_lt (le_max_right _ _) hz') hU⟩
  have hu : HarmonicOnNhd (mInv a m) (ball (0 : ℂ) r \ {0}) := fun z hz =>
    harmonicAt_mInv_of_ne h (hin z hz).1 (hin z hz).2.1
  have hb : ∀ z ∈ ball (0 : ℂ) r \ {0}, |mInv a m z| ≤ C := by
    intro z hz
    rw [mInv, ite_eq_right (hin z hz).1]
    exact (hin z hz).2.2
  obtain ⟨L, hL⟩ := IGBlueprint.Lib.HarmRemovable.exists_tendsto_of_bounded hr hu hb
  have he : mInv a m =ᶠ[𝓝[≠] (0 : ℂ)] fun u => m (back a u) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ite_eq_right hz
  have h0 : mInv a m 0 = L := by
    rw [mInv, ite_eq_left rfl]
    exact (hL.congr' he).limUnder_eq
  have hc : ContinuousAt (mInv a m) 0 := by
    rw [continuousAt_iff_punctured_nhds, h0]
    exact hL
  exact IGBlueprint.Lib.N80GreenDisk.harmonicAt_removable hr hu hc

lemma harmonic_nu (h : Dom U m a) (c : ℝ) : Harmonic (dt U a) (nu a m c) := by
  intro y hy
  have h1 : HarmonicAt (mInv a m) y := by
    by_cases hy0 : y = 0
    · subst hy0
      exact harmonicAt_mInv_zero h
    · exact harmonicAt_mInv_of_ne h hy0 (hy.resolve_left hy0)
  exact (harmonicAt_const c).sub h1

/-- S1. -/
theorem domainStmt : DomainStmt := by
  intro U a m h
  refine ⟨isOpen_dt h, fun c => ?_, thickBoundary_Dt h⟩
  refine ⟨greenian_Dt h, ?_, ?_, Dt_ne_top h, ?_⟩
  · rw [points_Dt h]
    exact isConnected_dt h
  · rw [points_Dt h]
    exact Or.inl rfl
  · rw [points_Dt h]
    exact harmonic_nu h c

end IGBlueprint.Lib.P6b
