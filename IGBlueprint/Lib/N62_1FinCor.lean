import IGBlueprint.Lib.N62_2FinChr
import IGBlueprint.Lib.N46_2FinMeaA
import IGBlueprint.Lib.N15_3Access

/-!
# Node 62.1: the corners of a landed ray

`exists_hydro`: the hydrodynamic chart of a landed ray exists. `exists_corners`: exactly two points `l < r` of the real line lie over the
landing point `x`, and the chart maps the two outer rays onto the two sides of `x`.

The closed lower half-plane without `x` and the curve without its end are connected, so the chart has at most two points over `x`
(`SectorSeparation.accesses_le`). A component of the open set where the values of the chart are not real has two ends, and they lie over `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin IGBlueprint.Lib.N62_2Fin
open InteractingSLE (fillH)
open IGBlueprint.Lib.N29_8Fin (NearId)
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half extended_comp isRegion_half')
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {c : Curve} {x : ℝ}

/-- An increasing function near the identity maps a half line onto a half line. -/
theorem bij_left {g : ℝ → ℝ} (hg : Continuous g) {C l : ℝ} (hC : ∀ t, |g t - t| ≤ C) (hm : ∀ a, StrictMonoOn g (Ioo a l)) :
    BijOn g (Iio l) (Iio (g l)) := by
  have hmono : StrictMonoOn g (Iio l) := fun s hs t ht hst => hm (s - 1) ⟨by linarith, hs⟩ ⟨by linarith, ht⟩ hst
  refine ⟨fun t ht => ?_, hmono.injOn, fun y hy => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := exists_between (show t < l from ht)
    refine (hmono ht hu' hu).trans_le ?_
    refine ge_of_tendsto (hg.continuousWithinAt.tendsto (s := Iio l) (x := l)) ?_
    filter_upwards [Ioo_mem_nhdsLT hu'] with s hs using (hmono hu' hs.2 hs.1).le
  · have h1 : g (min l (y - C)) ≤ y := by
      have := (abs_le.1 (hC (min l (y - C)))).2
      linarith [min_le_right l (y - C)]
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (min_le_left l (y - C)) hg.continuousOn ⟨h1, le_of_lt hy⟩
    exact ⟨t, lt_of_le_of_ne ht.2 fun h => lt_irrefl _ (h ▸ hy : g l < g l), rfl⟩

theorem bij_right {g : ℝ → ℝ} (hg : Continuous g) {C r : ℝ} (hC : ∀ t, |g t - t| ≤ C) (hm : ∀ b, StrictMonoOn g (Ioo r b)) :
    BijOn g (Ioi r) (Ioi (g r)) := by
  have hmono : StrictMonoOn g (Ioi r) := fun s hs t ht hst => hm (t + 1) ⟨hs, by linarith⟩ ⟨ht, by linarith⟩ hst
  refine ⟨fun t ht => ?_, hmono.injOn, fun y hy => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := exists_between (show r < t from ht)
    refine lt_of_le_of_lt ?_ (hmono hu ht hu')
    refine le_of_tendsto (hg.continuousWithinAt.tendsto (s := Ioi r) (x := r)) ?_
    filter_upwards [Ioo_mem_nhdsGT hu] with s hs using (hmono hs.1 hu hs.2).le
  · have h1 : y ≤ g (max r (y + C)) := by
      have := (abs_le.1 (hC (max r (y + C)))).1
      linarith [le_max_right r (y + C)]
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (le_max_left r (y + C)) hg.continuousOn ⟨le_of_lt hy, h1⟩
    exact ⟨t, lt_of_le_of_ne ht.1 fun h => lt_irrefl _ (h ▸ hy : g r < g r), rfl⟩

/-- **The hydrodynamic chart of a landed ray exists.** -/
theorem exists_hydro (h : Wlk z γ c (realPt x)) (hz : z ∈ H) : c.halfCut.hydro 1 (c.halfCut.cap 1) c.hydroChart := by
  have h1 := h.trace_sub hz
  have hr : c.rev.trace ⊆ closure half \ {pole} := by rw [N14_1.trace_rev_eq]; exact h1
  have h0 : (value c.rev.start).im = 0 := by
    rw [N31_6.start_rev, h.finish]; show ((x : ℂ)).im = 0; simp
  have hy := hydroAt_of hr h0
  have e1 : c.rev.finiteTrace = c.finiteTrace := by unfold Curve.finiteTrace; rw [N14_1.trace_rev_eq]
  have e2 : N29_4Fin.Kf c.rev.halfCut 1 = N29_4Fin.Kf c.halfCut 1 := by rw [Kf_eq hr, e1, ← Kf_eq h1]
  have hext : c.halfCut.exterior 1 = QuantumZipper.H \ N29_4Fin.Kf c.halfCut 1 := by
    unfold HalfPath.exterior HalfPath.track
    exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image (continuous_eta h1) 1)
  have h2 := hy.hydro
  rw [e2, ← hext] at h2
  have hex : ∃ p : ℝ≥0 × SphereMap, c.halfCut.hydro 1 p.1 p.2 := ⟨(_, _), h2⟩
  exact Classical.epsilon_spec hex

/-- What is used of the chart of a landed ray, before the corners are known. -/
structure Pre (c : Curve) (x : ℝ) : Prop where
  at1 : HydroAt c.halfCut 1
  sub : c.trace ⊆ closure half \ {pole}
  mem : (x : ℂ) ∈ c.finiteTrace
  inner : ∀ w ∈ c.finiteTrace, w = x ∨ 0 < w.im
  conn : IsConnected (c.trace \ {realPt x})
  some : ∃ w ∈ c.finiteTrace, 0 < w.im

theorem pre_of_wlk (h : Wlk z γ c (realPt x)) (hz : z ∈ H) : Pre c x := by
  refine ⟨h.hydroAt hz (exists_hydro h hz), h.trace_sub hz, (h.mem_finite _).2 (Or.inl rfl), fun w hw => ?_, ?_,
    z, (h.mem_finite _).2 (Or.inr (Or.inl rfl)), hz⟩
  · rcases (h.mem_finite w).1 hw with h1 | rfl | ⟨s, hs, rfl⟩
    · exact Or.inl h1
    · exact Or.inr hz
    · exact Or.inr ((N43_2Fin.path_of_fine h.fine).maps hs)
  · have hhalf : ∀ s ∈ Ico (0 : ℝ) 1, c.run s ∈ half := fun s hs => by
      rcases hs.1.eq_or_lt with h1 | h1
      · rw [← h1]; show c.start ∈ half; rw [h.start]; exact ⟨z, hz, rfl⟩
      · exact h.open_sub ⟨s, ⟨h1, hs.2⟩, rfl⟩
    have e : c.trace \ {realPt x} = c.run '' Ico 0 1 := by
      ext u
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hne⟩
        refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h1 => hne ?_⟩, rfl⟩
        rw [h1]; exact h.finish
      · rintro ⟨s, hs, rfl⟩
        refine ⟨⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩, fun h1 => ?_⟩
        have h2 := hhalf s hs
        rw [show c.run s = realPt x from h1] at h2
        have h3 : (0 : ℝ) < ((x : ℂ)).im := mem_half.1 h2
        simp at h3
    rw [e]
    exact (isConnected_Ico zero_lt_one).image _ (continuous_run c).continuousOn

namespace Pre

variable (h : Pre c x)
include h

theorem bij : BijOn (hf c) H (ext c) := by
  rw [← ext_eq h.sub]; exact (conf_at h.at1).2

theorem f_pt (v : ℝ) : c.hydroChart (realPt v) = pt (hf c v) := hydroChart_pt h.at1 (by simp)

theorem near : NearId (hf c) := by
  obtain ⟨M, hM⟩ := bdd_at h.at1
  have hcont : ContinuousOn (hf c) Hc := cont_at h.at1
  refine ⟨(conf_at h.at1).1, h.bij.injOn, hcont, max M 1, by positivity, fun v hv => le_trans ?_ (le_max_left _ _)⟩
  have : (𝓝[H] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh hv)
  have h1 : Tendsto (fun w => ‖hf c w - w‖) (𝓝[H] v) (𝓝 ‖hf c v - v‖) :=
    (((hcont v hv).tendsto.mono_left (nhdsWithin_mono _ H_sub)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using hM w hw

theorem lim (y : ℝ) : Tendsto (hf c) (𝓝[H] (y : ℂ)) (𝓝 (hf c y)) :=
  (h.near.cont y (by simp)).tendsto.mono_left (nhdsWithin_mono _ H_sub)

theorem im_nonneg (y : ℝ) : 0 ≤ (hf c y).im := by
  have := neBot_uh y
  refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (h.lim y)) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using le_of_lt (h.bij.mapsTo hw).1

/-- The values at real points are not in the exterior. -/
theorem real_notMem (y : ℝ) : hf c y ∉ ext c := by
  intro h0
  have hK := h.at1.hull
  rw [← ext_eq h.sub] at h0
  have hc : ContinuousAt (N29_4Fin.Gf c.halfCut 1) (hf c y) :=
    ((mapOut_at h.at1).1.1.continuousOn).continuousAt (hK.isOpen.mem_nhds h0)
  have h2 := hc.tendsto.comp (h.lim y)
  have h3 : Tendsto (fun w => N29_4Fin.Gf c.halfCut 1 (hf c w)) (𝓝[H] (y : ℂ)) (𝓝 (y : ℂ)) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with w hw using (Gf_f h.at1 hw).symm
  have := neBot_uh y
  have h4 := tendsto_nhds_unique h2 h3
  obtain ⟨w, hw, hw'⟩ := (conf_at h.at1).2.surjOn h0
  have h5 : N29_4Fin.Gf c.halfCut 1 (hf c y) = w := by rw [← hw']; exact Gf_f h.at1 hw
  rw [h5] at h4
  have h6 : (0 : ℝ) < w.im := hw
  rw [h4] at h6; simp at h6

/-- The values at real points are real or on the curve. -/
theorem real_or (y : ℝ) (hy : 0 < (hf c y).im) : hf c y ∈ c.finiteTrace := by
  have := neBot_uh y
  have h2 : hf c y ∈ closure (ext c) := mem_closure_of_tendsto (h.lim y) (by
    filter_upwards [self_mem_nhdsWithin] with w hw using h.bij.mapsTo hw)
  have h3 : hf c y ∈ fillH c.finiteTrace := by
    by_contra hcon; exact h.real_notMem y ⟨hy, hcon⟩
  have h4 := InteractingSLE.mem_closure_of_mem_fillH_of_mem_closure h3 h2
  rwa [(isCompact_slit h.sub).isClosed.closure_eq] at h4

theorem cont : Continuous fun t : ℝ => hf c t :=
  h.near.cont.comp_continuous Complex.continuous_ofReal fun t => by simp

/-- **A limit of the exterior** is in the exterior or a value at a real point. -/
theorem closed_or {p : ℂ} (hp : p ∈ closure (ext c)) : p ∈ ext c ∨ ∃ t : ℝ, hf c t = p := by
  obtain ⟨u, hu, hup⟩ := mem_closure_iff_seq_limit.1 hp
  choose v hv hvu using fun n => h.bij.surjOn (hu n)
  obtain ⟨C, -, hC⟩ := h.near.near
  obtain ⟨R, hR⟩ := hup.norm.bddAbove_range
  have hb : ∀ n, v n ∈ closedBall (0 : ℂ) (R + C) ∩ Hc := fun n => by
    refine ⟨mem_closedBall_zero_iff.2 ?_, H_sub (hv n)⟩
    have h1 := hC (v n) (H_sub (hv n))
    rw [hvu] at h1
    have h2 : ‖u n‖ ≤ R := hR ⟨n, rfl⟩
    have h3 := norm_sub_norm_le (v n) (u n)
    rw [norm_sub_rev] at h3; linarith
  have hK : IsCompact (closedBall (0 : ℂ) (R + C) ∩ Hc) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hK.tendsto_subseq hb
  have h1 : Tendsto (fun n => hf c (v (φ n))) atTop (𝓝 (hf c w)) :=
    (h.near.cont w hw.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hb _).2⟩)
  have h2 : hf c w = p := tendsto_nhds_unique h1 (by simp only [hvu]; exact hup.comp hφ.tendsto_atTop)
  rcases (show (0 : ℝ) ≤ w.im from hw.2).eq_or_lt with h3 | h3
  · have h4 : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h3])
    exact Or.inr ⟨w.re, by rw [← h4]; exact h2⟩
  · exact Or.inl (h2 ▸ h.bij.mapsTo h3)

theorem ext_disj : Disjoint (ext c) c.finiteTrace := by
  refine Set.disjoint_left.2 fun w hw hw' => ?_
  exact (InteractingSLE.HalfPlaneSep.H_diff_fillH_subset_H_diff (isCompact_slit h.sub).isClosed hw).2 hw'

theorem ext_conn : IsPreconnected (ext c) := by
  rw [← h.bij.image_eq]
  exact N29_7Fin.convex_H.isPreconnected.image _ h.near.diff.continuousOn

/-- **Some value is not real.** -/
theorem exists_up : ∃ t : ℝ, 0 < (hf c t).im := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw, hw0⟩ := h.some
  have hcl : closure (ext c) ∩ H ⊆ ext c := fun p ⟨hp, hp0⟩ => (h.closed_or hp).resolve_right fun ⟨t, ht⟩ => by
    have h5 := hcon t
    rw [ht] at h5
    exact absurd (show 0 < p.im from hp0) (not_lt.2 h5)
  have hall : H ⊆ ext c := by
    refine N29_7Fin.convex_H.isPreconnected.subset_of_closure_inter_subset ?_ ?_ hcl
    · rw [← ext_eq h.sub]; exact h.at1.hull.isOpen
    · obtain ⟨p, hp⟩ : H.Nonempty := ⟨w, hw0⟩
      exact ⟨_, (h.bij.mapsTo hp).1, h.bij.mapsTo hp⟩
  exact Set.disjoint_left.1 h.ext_disj (hall hw0) hw

/-- The exterior is a component of the complement of the closed lower half-plane and the curve. -/
theorem comp : IsComp (halfᶜ ∪ c.trace)ᶜ (pt '' ext c) := by
  have hsub : pt '' ext c ⊆ (halfᶜ ∪ c.trace)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ hw'
    rcases hw' with h1 | h1
    · exact h1 (mem_half.2 hw.1)
    · exact Set.disjoint_left.1 h.ext_disj hw h1
  have hne : ((Complex.I : ℂ)) ∈ H := by show 0 < Complex.I.im; simp
  have h0 := h.bij.mapsTo hne
  refine ⟨pt (hf c Complex.I), hsub ⟨_, h0, rfl⟩, subset_antisymm ?_ ?_⟩
  · exact (h.ext_conn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn ⟨_, h0, rfl⟩ hsub
  · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ?_ ?_ ?_
    · refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
      rw [← ext_eq h.sub]; exact h.at1.hull.isOpen
    · exact ⟨_, mem_connectedComponentIn (hsub ⟨_, h0, rfl⟩), ⟨_, h0, rfl⟩⟩
    · rintro p ⟨hp, hp'⟩
      have h1 := connectedComponentIn_subset _ _ hp'
      have h2 : p ∈ half := by by_contra h3; exact h1 (Or.inl h3)
      obtain ⟨w, hw, rfl⟩ := h2
      have h3 : w ∈ closure (ext c) := by
        have h4 : pt w ∈ closure (pt '' ext c) := hp
        have h5 := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage h4
        rwa [show OnePoint.some ⁻¹' (pt '' ext c) = ext c from preimage_image_eq _ OnePoint.coe_injective] at h5
      rcases h.closed_or h3 with h4 | ⟨t, ht⟩
      · exact ⟨w, h4, rfl⟩
      · refine absurd (Or.inr ?_) h1
        have h5 := h.real_or t (by rw [ht]; exact hw)
        rw [ht] at h5; exact h5

/-- **At most two points lie over the landing point.** -/
theorem card_le : {v : ℝ | hf c v = x}.encard ≤ 2 := by
  have hyd := h.at1.hydro
  have hext : Extended c.hydroChart half (pt '' ext c) := by
    rw [← ext_eq h.sub]; exact hyd.1
  have hF : IsClosed (halfᶜ ∪ c.trace) :=
    N15_3Acc.isClosed_compl_half.union (isCompact_Icc.image (continuous_run c)).isClosed
  have hcomp : componentsOf ((halfᶜ ∪ c.trace) \ {realPt x}) ⊆
      {connectedComponentIn ((halfᶜ ∪ c.trace) \ {realPt x}) pole, connectedComponentIn ((halfᶜ ∪ c.trace) \ {realPt x}) (h.conn.nonempty.some)} := by
    rintro _ ⟨p, ⟨hp, hpx⟩, rfl⟩
    rcases hp with hp | hp
    · left
      refine (connectedComponentIn_eq ?_).symm
      exact ((N15_3Acc.isConnected_compl_half_diff x).isPreconnected.subset_connectedComponentIn
        ⟨N15_3Acc.pole_mem_compl_half, fun h => OnePoint.infty_ne_coe _ h⟩ (sdiff_subset_sdiff_left subset_union_left)) ⟨hp, hpx⟩
    · right
      refine (connectedComponentIn_eq ?_).symm
      exact (h.conn.isPreconnected.subset_connectedComponentIn h.conn.nonempty.some_mem
        (sdiff_subset_sdiff_left subset_union_right)) ⟨hp, hpx⟩
  have hfin : (componentsOf ((halfᶜ ∪ c.trace) \ {realPt x})).Finite := (Set.toFinite _).subset hcomp
  have hle := SectorSeparation.accesses_le hF h.comp (N46_2Fin.disc_ext hext) (realPt x) hfin
  have h2 : (accesses (c.hydroChart ∘ T.symm) (realPt x)).encard ≤ 2 :=
    hle.trans ((encard_le_encard hcomp).trans ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num)))
  refine le_trans ?_ h2
  have hinj : InjOn (fun v : ℝ => T (realPt v)) {v : ℝ | hf c v = x} := fun u _ v _ h1 =>
    Complex.ofReal_injective (OnePoint.coe_injective (T.injective h1))
  rw [← hinj.encard_image]
  refine encard_le_encard ?_
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨?_, ?_⟩
  · have h3 : T (realPt v) ∈ closure disc := by
      rw [← T_image_half, ← T.image_closure]; exact mem_image_of_mem T (pt_mem_closure (by simp))
    obtain ⟨w, hw, h4⟩ := SphereRiemann.closure_disc_subset h3
    refine ⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h5 => ?_)), h4⟩
    have h6 : T (realPt v) ∈ T '' half := by rw [T_image_half, ← h4]; exact ⟨w, mem_ball_zero_iff.2 h5, rfl⟩
    obtain ⟨p', hp', h7⟩ := h6
    rw [T.injective h7] at hp'
    have h8 : (0 : ℝ) < ((v : ℂ)).im := mem_half.1 hp'
    simp at h8
  · rw [Function.comp_apply, T.symm_apply_apply, h.f_pt, show hf c v = x from hv]; rfl

/-- An end of an interval of points with values which are not real lies over the landing point. -/
theorem edge {t : ℝ} (h0 : ¬ 0 < (hf c t).im) (h1 : t ∈ closure {s : ℝ | 0 < (hf c s).im}) : hf c t = x := by
  have h2 : hf c t ∈ closure c.finiteTrace :=
    h.cont.closure_preimage_subset c.finiteTrace (closure_mono (fun s hs => h.real_or s hs) h1)
  rw [(isCompact_slit h.sub).isClosed.closure_eq] at h2
  exact (h.inner _ h2).resolve_right h0

/-- **The corners.** -/
theorem exists_corners : ∃ l r : ℝ, l < r ∧ (∀ v : ℝ, hf c v = x ↔ v = l ∨ v = r) ∧ (∀ t ∈ Iio l, (hf c t).im = 0) ∧
    (∀ t ∈ Ioi r, (hf c t).im = 0) := by
  set A : Set ℝ := {s : ℝ | 0 < (hf c s).im} with hA
  have hAo : IsOpen A := isOpen_lt continuous_const (Complex.continuous_im.comp h.cont)
  have hAb : ∃ R : ℝ, ∀ t ∈ A, |t| ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_slit h.sub).isBounded.exists_norm_le
    obtain ⟨C, -, hC⟩ := h.near.near
    refine ⟨R + C, fun t ht => ?_⟩
    have h1 := hR _ (h.real_or t ht)
    have h2 := hC t (by simp)
    have h3 := norm_sub_norm_le (t : ℂ) (hf c t)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h3
    linarith
  -- the component of a point
  have key : ∀ t ∈ A, ∃ l r : ℝ, l < t ∧ t < r ∧ hf c l = x ∧ hf c r = x := by
    intro t ht
    obtain ⟨R, hR⟩ := hAb
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR t ht)
    have hS1 : IsCompact {s ∈ Icc t (R + 1) | s ∉ A} := isCompact_Icc.inter_right hAo.isClosed_compl
    have hS2 : IsCompact {s ∈ Icc (-(R + 1)) t | s ∉ A} := isCompact_Icc.inter_right hAo.isClosed_compl
    have ht1 := abs_le.1 (hR t ht)
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := hS1.exists_isLeast ⟨R + 1, ⟨by linarith, le_rfl⟩, fun h => by
      have := (abs_le.1 (hR _ h)).2; linarith⟩
    obtain ⟨l, ⟨h4, h5⟩, h6⟩ := hS2.exists_isGreatest ⟨-(R + 1), ⟨le_rfl, by linarith⟩, fun h => by
      have := (abs_le.1 (hR _ h)).1; linarith⟩
    have htr : t < r := lt_of_le_of_ne h1.1 fun h => h2 (h ▸ ht)
    have hlt : l < t := lt_of_le_of_ne h4.2 fun h => h5 (h ▸ ht)
    refine ⟨l, r, hlt, htr, h.edge h5 ?_, h.edge h2 ?_⟩
    · refine closure_mono (s := Ioc l t) (fun s hs => ?_) (by rw [closure_Ioc hlt.ne]; exact ⟨le_rfl, hlt.le⟩)
      by_contra hcon
      exact absurd (h6 ⟨⟨h4.1.trans hs.1.le, hs.2⟩, hcon⟩) (not_le.2 hs.1)
    · refine closure_mono (s := Ico t r) (fun s hs => ?_) (by rw [closure_Ico htr.ne]; exact ⟨htr.le, le_rfl⟩)
      by_contra hcon
      exact absurd (h3 ⟨⟨hs.1, hs.2.le.trans h1.2⟩, hcon⟩) (not_le.2 hs.2)
  obtain ⟨t, ht⟩ := h.exists_up
  obtain ⟨l, r, hl, hr, h1, h2⟩ := key t ht
  have hlr : l < r := hl.trans hr
  have hset : {v : ℝ | hf c v = x} = {l, r} := by
    symm
    refine (Set.toFinite _).eq_of_subset_of_encard_le (by rintro _ (rfl | rfl) <;> assumption) ?_
    rw [encard_pair hlr.ne]; exact h.card_le
  have htip : ∀ v : ℝ, hf c v = x ↔ v = l ∨ v = r := fun v => Set.ext_iff.1 hset v
  have hout : ∀ s : ℝ, s < l ∨ r < s → (hf c s).im = 0 := fun s hs => by
    by_contra hne
    have hsA : s ∈ A := lt_of_le_of_ne (h.im_nonneg s) (Ne.symm hne)
    obtain ⟨l', r', a1, a2, a3, a4⟩ := key s hsA
    rcases (htip l').1 a3 with rfl | rfl <;> rcases (htip r').1 a4 with rfl | rfl <;> rcases hs with hs | hs <;> linarith
  exact ⟨l, r, hlr, htip, fun t ht => hout t (Or.inl ht), fun t ht => hout t (Or.inr ht)⟩

/-- **The corners in the sense of the node.** -/
theorem corner_facts : ∃ l r : ℝ, l < r ∧ {v : ℝ | c.hydroChart (realPt v) = realPt x} = {l, r} ∧
    BijOn (fun v => (value (c.hydroChart (realPt v))).re) (Iio l) (Iio x) ∧
    BijOn (fun v => (value (c.hydroChart (realPt v))).re) (Ioi r) (Ioi x) := by
  obtain ⟨l, r, hlr, htip, hl, hr⟩ := h.exists_corners
  obtain ⟨Λ, hΛ⟩ := h.near.exists_secArg
  have hup : MapsTo (hf c) QH QH := fun w hw => (h.bij.mapsTo hw).1
  have e : (fun v : ℝ => (value (c.hydroChart (realPt v))).re) = fun v : ℝ => (hf c v).re := rfl
  have hg : Continuous fun v : ℝ => (hf c v).re := Complex.continuous_re.comp h.cont
  obtain ⟨C, -, hC⟩ := h.near.near
  have hC' : ∀ t : ℝ, |(hf c t).re - t| ≤ C := fun t => by
    have h1 := (Complex.abs_re_le_norm (hf c t - t)).trans (hC t (by simp))
    simpa using h1
  refine ⟨l, r, hlr, ?_, ?_, ?_⟩
  · ext v
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    rw [← htip, h.f_pt]
    exact ⟨fun h => OnePoint.coe_injective h, fun h => by rw [h]; rfl⟩
  · have h1 := bij_left hg hC' fun a => (N43_3Fin.Rst.outer h.near hup hΛ (a := a) (b := l) fun t ht => hl t ht.2).1
    rw [e]; simpa [(htip l).2 (Or.inl rfl)] using h1
  · have h1 := bij_right hg hC' fun b => (N43_3Fin.Rst.outer h.near hup hΛ (a := r) (b := b) fun t ht => hr t ht.1).1
    rw [e]; simpa [(htip r).2 (Or.inr rfl)] using h1

end Pre

/-- **A landed ray has corners.** -/
theorem atCorners_of {a : Arrival} (hz : a.z ∈ H) (h : Wlk a.z a.ray a.stem (realPt a.x)) :
    a.atCorners a.corners.1 a.corners.2 := by
  obtain ⟨l, r, h1, h2, h3, h4⟩ := (pre_of_wlk h hz).corner_facts
  have hex : ∃ p : ℝ × ℝ, a.atCorners p.1 p.2 := ⟨(l, r), h1, exists_hydro h hz, h2, h3, h4⟩
  exact Classical.epsilon_spec hex

end IGBlueprint.Lib.N62_1Fin
