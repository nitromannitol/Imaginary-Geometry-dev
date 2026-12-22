import IGBlueprint.Lib.N15_8FinMirror

/-!
# Node 15.8: the gaps of the future are the gaps of the reflected past

`inside`: a gap of the reflected past lies in the image of the left domain. `gaps_eq`: the equality of the
two families of gaps, for a pair and a reflected pair of the shape of the strip arms.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {a : Arms} {E E' : Curve}

theorem undo_strip (h : landed a.1) :
    StripChart (undo a) (onSphere (incident a.1 (-1)).dom) (realPt (-1)) (pt 0) := by
  have hi := exists_inc h
  have h1 := N17_2Comp.stripChart_comp (fun h => not_pole_half (N6_6Region.dom_in hi.spec.1 h).1)
    hi.strip strip_up Subset.rfl
  rw [hi.strip.1.1.1.2.2.1.image_eq, hi.mark_one, hi.pole'] at h1
  exact h1

theorem undo_half (h : landed a.1) : undo a '' half = onSphere (incident a.1 (-1)).dom :=
  (undo_strip h).1.1.1.2.2.1.image_eq

/-- An open connected set off a curve, closed off the curve, contains each connected set it meets. -/
theorem absorb {A B W : Set Sph} (hB : IsPreconnected B) (hW : IsOpen W) (hBA : B ⊆ A)
    (hcl : closure W ∩ A ⊆ W) (hne : (B ∩ W).Nonempty) : B ⊆ W :=
  hB.subset_of_closure_inter_subset hW hne fun _ hz => hcl ⟨hz.1, hBA hz.2⟩

theorem rim_mem {U : Region} {s t : Sph} {L R : Curve} (hS : Span U s t L R) {z : Sph}
    (hz : z ∈ closure U) (hn : z ∉ U) : z ∈ L.trace ∪ R.trace := by
  have h1 : z ∈ frontier U := by rw [hS.region.1.frontier_eq]; exact ⟨hz, hn⟩
  rw [hS.rim] at h1
  exact union_subset_union (between_sub hS.left) (between_sub hS.right) h1

theorem sm_open {U : Set Sph} (h : IsOpen U) : IsOpen (stripMirror '' U) := by
  have e : stripMirror '' U = stripMirror ⁻¹' U := by
    ext z
    exact ⟨by rintro ⟨w, hw, rfl⟩; show stripMirror (stripMirror w) ∈ U; rwa [sm_invol],
      fun h => ⟨stripMirror z, h, sm_invol z⟩⟩
  rw [e]; exact h.preimage sm_cont

theorem ray_off {z : Sph} (hz : z ∈ half) : z ∉ (alongRay .right).trace := by
  obtain ⟨w, -, rfl⟩ := id hz
  intro h
  obtain ⟨y, hy⟩ := ray_sub h
  exact N15_6P.realPt_not_half y (hy ▸ hz)

section Main

variable (h : Shape a E) (h' : Shape (reflectArms a) E')
include h h'

omit h in
theorem reflected_land : ∃ y < -1, N15_6P.Land (reflectArms a).1 y := by
  obtain ⟨y, hy, hf⟩ := (lands_of h'.land).finish
  have hL := lands_of h'.land
  exact ⟨y, hy, hL.simple, hL.start, hf.symm, hy, hL.before⟩

omit h in
/-- A gap of the reflected past misses the domain over `-1`, so it misses the second arm. -/
theorem off_second {U : Region} {s t : Sph}
    (hS : Span U s t (escaping (reflectArms a).1) (alongRay .right)) :
    Disjoint U (onSphere (incident (reflectArms a).1 (-1)).dom) ∧
      stripMirror '' U ⊆ half \ a.1.trace := by
  have hi := exists_inc h'.land
  obtain ⟨y, hy, hL⟩ := reflected_land h'
  set D' := onSphere (incident (reflectArms a).1 (-1)).dom
  have hD' := hi.spec.1
  have hDe : D' = incomingChart (reflectArms a).1 '' half := hi.strip.1.1.1.2.2.1.image_eq.symm
  have hUoff : U ⊆ half \ (reflectArms a).1.trace := fun z hz =>
    ⟨(hS.off hz).1, fun h1 => (hS.off hz).2 (Or.inl (hL.trace_sub_esc h1))⟩
  have hUcl : closure U ∩ (half \ (reflectArms a).1.trace) ⊆ U := by
    rintro z ⟨hz, hzh, hzt⟩
    by_contra hn
    rcases rim_mem hS hz hn with h1 | h1
    · rcases hL.mem_esc h1 with h2 | h2 | ⟨x, -, h2⟩
      · exact hzt h2
      · exact not_pole_half (h2 ▸ hzh)
      · exact N15_6P.realPt_not_half x (h2 ▸ hzh)
    · exact ray_off hzh h1
  have hdis : Disjoint U D' := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    have e : U = D' := N6_6Region.region_eq hS.region (N6_6Region.dom_region hD') hUoff
      (N6_6Region.dom_in hD') hUcl (N6_6Region.dom_closed hD') hne
    have h1 : realPt (-1) ∈ closure D' := by
      rw [← hi.mark_one, hDe]
      exact (hi.cont.image_closure) ⟨_, N9_8.realPt_mem_closure_half 1, rfl⟩
    rw [← e] at h1
    rcases rim_mem hS h1 (fun h2 => N15_6P.realPt_not_half _ (hS.off h2).1) with h2 | h2
    · rcases hL.mem_esc h2 with h3 | h3 | ⟨x, hx, h3⟩
      · exact hi.off (by norm_num) le_rfl h3
      · exact OnePoint.coe_ne_infty _ h3
      · have := N9_8.realPt_injective h3
        linarith
    · have := ray_mem.1 h2
      linarith
  refine ⟨hdis, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨sm_half (hS.off hz).1, fun h1 => ?_⟩
  have h2 : z ∈ (reflectArms a).2.trace := by
    show z ∈ (a.1.rev.map stripMirror).trace
    rw [N6_3Fin.map_trace_of sm_cont, N14_1.trace_rev_eq]
    exact ⟨_, h1, sm_invol z⟩
  have h3 : z ∈ closure D' := by
    rw [h'.second.1] at h2
    obtain ⟨w, hw, rfl⟩ := h2
    rw [hDe]
    exact hi.cont.image_closure ⟨w, h'.good.2.2.2 hw, rfl⟩
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h3 U hS.region.1 hz
  exact disjoint_left.1 hdis hw1 hw2

/-- **A gap of the reflected past lies in the reflected left domain.** -/
theorem inside {U : Region} {s t : Sph}
    (hS : Span U s t (escaping (reflectArms a).1) (alongRay .right)) :
    stripMirror '' U ⊆ undo a '' half := by
  have hi := exists_inc h.land
  have hi' := exists_inc h'.land
  obtain ⟨y, hy, hL⟩ := reflected_land h'
  obtain ⟨hdis, hWoff⟩ := off_second h' hS
  set D := onSphere (incident a.1 (-1)).dom with hD
  have hDp := hi.spec.1
  rw [undo_half h.land]
  have hWo : IsOpen (stripMirror '' U) := sm_open hS.region.1
  have hWc : IsPreconnected (stripMirror '' U) :=
    (hS.region.2.isPreconnected).image _ sm_cont.continuousOn
  refine absorb hWc (N6_6Region.dom_region hDp).1 hWoff (N6_6Region.dom_closed hDp) ?_
  by_contra hne
  have hWD : ∀ z ∈ closure (stripMirror '' U), z ∉ D := fun z hz hzD => by
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz D (N6_6Region.dom_region hDp).1 hzD
    exact hne ⟨w, hw2, hw1⟩
  -- the arc of the left wall meets the open half-plane
  have hst := hS.ne hL.simple_esc (N7_3Fin.alongRay_simple .right)
  obtain ⟨u, hu, v, hv, huv, rfl, rfl⟩ := order_times hL.simple_esc hS.left hst
  set c := escaping (reflectArms a).1 with hc
  obtain ⟨e1, -⟩ := run_arc hL.simple_esc hu hv huv
  have hPcl : c.run '' Icc u v ⊆ closure U := by
    rw [← e1]
    refine subset_union_left.trans (hS.rim.symm.subset.trans frontier_subset_closure)
  obtain ⟨m, hm, hmh⟩ : ∃ m ∈ Icc u v, c.run m ∈ half := by
    by_contra hno
    push Not at hno
    have hcl : closure U ∩ half ⊆ U := by
      rintro z ⟨hz, hzh⟩
      by_contra hn
      have h1 : z ∈ frontier U := by rw [hS.region.1.frontier_eq]; exact ⟨hz, hn⟩
      rw [hS.rim, e1] at h1
      rcases h1 with ⟨m, hm, rfl⟩ | h1
      · exact hno m hm hzh
      · exact ray_off hzh (between_sub hS.right h1)
    have hUh : (half : Set Sph) ⊆ U := by
      obtain ⟨z, hz⟩ := hS.region.2.nonempty
      exact absorb N6_4Fin.half_conn hS.region.1 Subset.rfl hcl ⟨z, (hS.off hz).1, hz⟩
    obtain ⟨z, hz⟩ := (N6_6Region.dom_region hi'.spec.1).2.nonempty
    exact disjoint_left.1 hdis (hUh (N6_6Region.dom_in hi'.spec.1 hz).1) hz
  -- a whole arc lies in the open half-plane
  obtain ⟨u', v', huv', hsub, hin⟩ : ∃ u' v', u' < v' ∧ Icc u' v' ⊆ Icc u v ∧
      ∀ m ∈ Icc u' v', c.run m ∈ half := by
    have ho : IsOpen (c.run ⁻¹' half) := N1_2.isRegion_half.1.preimage (N17_2Window.continuous_run c)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho m hmh
    rcases hm.2.lt_or_eq with h1 | h1
    · refine ⟨m, min v (m + ε/2), lt_min h1 (by linarith), Icc_subset_Icc hm.1 (min_le_left _ _),
        fun x hx => hb ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2.trans (min_le_right _ _)]
    · refine ⟨max u (m - ε/2), m, max_lt (h1 ▸ huv) (by linarith), Icc_subset_Icc (le_max_left _ _) hm.2,
        fun x hx => hb ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
      linarith [(le_max_right _ _).trans hx.1]
  -- its points come from negative reals
  set J := InverseOn (incomingChart a.1) (closure half)
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hJc := N14_1.continuousOn_inverseOn hK hi.cont hi.strip.2
  have hpt : ∀ m ∈ Icc u' v', ∃ x < (0 : ℝ), realPt x ∈ E.trace ∧
      incomingChart a.1 (realPt x) = stripMirror (c.run m) := by
    intro m hm
    have h1 : c.run m ∈ (reflectArms a).1.trace := by
      rcases hL.mem_esc (N9_8.run_mem_trace c m) with h2 | h2 | ⟨x, -, h2⟩
      · exact h2
      · exact absurd (h2 ▸ hin m hm) not_pole_half
      · exact absurd (h2 ▸ hin m hm) (N15_6P.realPt_not_half x)
    rw [h.past.1, h.second.1] at h1
    obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := h1
    have he' : incomingChart a.1 w = stripMirror (c.run m) := by rw [← he, sm_invol]
    have h3 : incomingChart a.1 w ∈ half := by rw [he']; exact sm_half (hin m hm)
    have h4 : incomingChart a.1 w ∉ D := hWD _ (by
      rw [he']
      exact image_closure_subset_closure_image sm_cont
        ⟨_, hPcl ⟨m, hsub hm, rfl⟩, rfl⟩)
    have hwc := h.good.2.2.2 hw
    have h5 : w ∉ half := fun h5 => h4 (hi.strip.1.1.1.2.2.1.mapsTo h5)
    by_cases hwp : w = pole
    · rw [hwp, hi.pole', pt_zero'] at h3
      exact absurd h3 (N15_6P.realPt_not_half 0)
    · obtain ⟨x, rfl⟩ := N4_5B.frontier_real ⟨hwc, h5⟩ hwp
      refine ⟨x, ?_, hw, he'⟩
      by_contra hx
      rcases (not_lt.1 hx).lt_or_eq with h6 | h6
      · obtain ⟨T, hT, -⟩ := hi.climb
        rw [(hT x h6).1] at h3
        exact N15_6P.realPt_not_half _ h3
      · obtain ⟨x₀, -, hf, -⟩ := h.ends
        rw [← h6, ← pt_zero', hi.zero, hf] at h3
        exact N15_6P.realPt_not_half _ h3
  have hJe : ∀ m ∈ Icc u' v', ∃ x < (0 : ℝ), realPt x ∈ E.trace ∧ J (stripMirror (c.run m)) = realPt x ∧
      incomingChart a.1 (realPt x) = stripMirror (c.run m) := by
    intro m hm
    obtain ⟨x, hx, hxE, he⟩ := hpt m hm
    exact ⟨x, hx, hxE, by rw [← he]; exact N6_4Fin.inverseOn_eq hi.strip.2 (N9_8.realPt_mem_closure_half x),
      he⟩
  set M := (fun m => J (stripMirror (c.run m))) '' Icc u' v' with hM
  have hMc : IsPreconnected M := by
    refine isPreconnected_Icc.image _ (hJc.comp (sm_cont.comp (N17_2Window.continuous_run c)).continuousOn
      fun m hm => ?_)
    obtain ⟨x, -, -, he⟩ := hpt m hm
    exact ⟨_, N9_8.realPt_mem_closure_half x, he⟩
  have hMr : M ⊆ range realPt := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨x, -, -, he, -⟩ := hJe m hm
    exact ⟨x, he.symm⟩
  have hME : ∀ {x : ℝ}, realPt x ∈ M → x < 0 ∧ realPt x ∈ E.trace := by
    rintro x ⟨m, hm, he⟩
    obtain ⟨x', hx', hxE, he', -⟩ := hJe m hm
    have := N9_8.realPt_injective (he.symm.trans he')
    exact this ▸ ⟨hx', hxE⟩
  obtain ⟨x₁, -, -, i1, j1⟩ := hJe u' (left_mem_Icc.2 huv'.le)
  obtain ⟨x₂, -, -, i2, j2⟩ := hJe v' (right_mem_Icc.2 huv'.le)
  have hne12 : x₁ ≠ x₂ := by
    rintro rfl
    have h1 := sm_inj (j1.symm.trans j2)
    have hI : Icc u' v' ⊆ I := hsub.trans (Icc_subset_Icc hu.1 hv.2)
    have := hL.simple_esc (hI (left_mem_Icc.2 huv'.le)) (hI (right_mem_Icc.2 huv'.le)) h1
    linarith
  have m1 : realPt x₁ ∈ M := ⟨u', left_mem_Icc.2 huv'.le, i1⟩
  have m2 : realPt x₂ ∈ M := ⟨v', right_mem_Icc.2 huv'.le, i2⟩
  rcases hne12.lt_or_gt with h1 | h1
  · obtain ⟨ξ, hξ1, hξ2⟩ := exists_rat_btwn h1
    obtain ⟨h2, h3⟩ := hME (real_conn hMc hMr m1 m2 ⟨hξ1.le, hξ2.le⟩)
    exact h.miss ξ h2 h3
  · obtain ⟨ξ, hξ1, hξ2⟩ := exists_rat_btwn h1
    obtain ⟨h2, h3⟩ := hME (real_conn hMc hMr m2 m1 ⟨hξ1.le, hξ2.le⟩)
    exact h.miss ξ h2 h3

omit h h' in
/-- The reflected image of a chamber of the future. -/
theorem image_form (C : Chamber) : ((C.image (undo a)).flip.image stripMirror) =
    ⟨turnMap a '' C.U, turnMap a C.leave, turnMap a C.enter⟩ := by
  show (⟨stripMirror '' (undo a '' C.U), _, _⟩ : Chamber) = _
  rw [← image_comp]
  rfl

/-- **The gaps of the future are the gaps of the reflected past.** -/
theorem gaps_eq : (fun C : Chamber => C.flip.image stripMirror) '' actualFuture a =
    pastGaps (reflectArms a) := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := turn_facts h.land
  obtain ⟨w1, w2, w3, w4, w5⟩ := h.wall_facts h'.land
  obtain ⟨y, hy, hL⟩ := reflected_land h'
  have hwall := h.wall_image h'.land
  have hray := Shape.ray_image h.land
  have hAs := N7_3Fin.alongRay_simple .right
  have hAsub := N8_1Fin.along_sub .right
  have hA0 := N14_1.alongRay_start .right
  have hA1 := N14_1.alongRay_finish .right
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hun := undo_strip h.land
  have hDh : onSphere (incident a.1 (-1)).dom ⊆ half :=
    (N6_6Region.dom_in (exists_inc h.land).spec.1).trans sdiff_subset
  have hturn : ∀ S : Set Sph, turnMap a '' S = stripMirror '' (undo a '' S) := fun S => image_comp _ _ _
  ext C'
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    obtain ⟨⟨f, hf⟩, hS⟩ := gap_iff.1 (show C.gap (pathL a) (alongRay .right) from hC)
    have hUh : C.U ⊆ half := hS.off.trans sdiff_subset
    have hUi : undo a '' C.U ⊆ half := by
      rintro _ ⟨z, hz, rfl⟩
      exact hDh (hun.1.1.1.2.2.1.mapsTo (hUh hz))
    have hcomp := N17_2Comp.stripChart_comp (fun h => not_pole_half (hDh h)) hun hf hUh
    show Chamber.gap ((C.image (unroll a)).flip.image stripMirror) (escaping (reflectArms a).1) _
    rw [unroll_eq h.land, image_form]
    refine gap_iff.2 ⟨?_, ?_⟩
    · obtain ⟨g, hg⟩ := strip_sm hcomp hUi
      exact ⟨g, by rw [← hturn] at hg; exact hg⟩
    · refine span_move isClosed_closure t1 t2 w1 hL.simple_esc hAs hAs w3 hAsub hwall hray
        (by rw [w5, t5]; exact hL.esc_start) (by rw [hA0, hA1, t5]) hS (hUh.trans subset_closure) ?_ ?_
      · rw [hturn]
        exact sm_open (N17_2Comp.isOpen_image (fun h => not_pole_half (hDh h)) hun hS.region.1 hUh)
      · rw [hturn]
        rintro _ ⟨z, hz, rfl⟩
        exact sm_half (hUi hz)
  · intro hC
    obtain ⟨⟨f, hf⟩, hS⟩ := gap_iff.1 (show C'.gap (escaping (reflectArms a).1) (alongRay .right) from hC)
    have hUh : C'.U ⊆ half := hS.off.trans sdiff_subset
    have hin := inside h h' hS
    set Ψ := InverseOn (turnMap a) (closure half)
    have hΨ : ∀ z ∈ closure half, Ψ (turnMap a z) = z := fun z hz => N6_4Fin.inverseOn_eq t2 hz
    have hΨc := N14_1.continuousOn_inverseOn hK t1 t2
    have hΨi : InjOn Ψ (turnMap a '' closure half) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ e
      rw [hΨ u hu, hΨ w hw] at e
      rw [e]
    have hpull : ∀ S : Set Sph, S ⊆ closure half → Ψ '' (turnMap a '' S) = S := fun S hS => by
      rw [image_image]
      exact (image_congr fun z hz => hΨ z (hS hz)).trans (image_id' _)
    -- the end points
    obtain ⟨b', hb', eb⟩ : ∃ b' ∈ (alongRay .right).trace, turnMap a b' = C'.leave := by
      have := hS.right.1; rwa [hray] at this
    obtain ⟨a', ha', ea⟩ : ∃ a' ∈ (alongRay .right).trace, turnMap a a' = C'.enter := by
      have := hS.right.2.1; rwa [hray] at this
    have hU' : C'.U = turnMap a '' (half ∩ undo a ⁻¹' (stripMirror '' C'.U)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨w, hw, he⟩ := hin ⟨z, hz, rfl⟩
        exact ⟨w, ⟨hw, by show undo a w ∈ stripMirror '' C'.U; rw [he]; exact ⟨z, hz, rfl⟩⟩, by
          show stripMirror (undo a w) = z; rw [he, sm_invol]⟩
      · rintro ⟨w, ⟨-, z', hz', he⟩, rfl⟩
        show stripMirror (undo a w) ∈ C'.U
        rw [← he, sm_invol]; exact hz'
    set U := half ∩ undo a ⁻¹' (stripMirror '' C'.U) with hUd
    have hUU : Ψ '' C'.U = U := by
      rw [hU']; exact hpull _ (inter_subset_left.trans subset_closure)
    have hUo : IsOpen U := (hun.1.1.1.2.2.2.1).isOpen_inter_preimage N1_2.isRegion_half.1
      (sm_open hS.region.1)
    refine ⟨(Chamber.mk U b' a').image (unroll a), ⟨⟨U, b', a'⟩, ?_, rfl⟩, ?_⟩
    · show Chamber.gap ⟨U, b', a'⟩ (pathL a) (alongRay .right)
      refine gap_iff.2 ⟨?_, ?_⟩
      · obtain ⟨g, hg⟩ := strip_sm hf hUh
        rw [← ea, ← eb, show stripMirror (turnMap a b') = undo a b' from sm_invol _,
          show stripMirror (turnMap a a') = undo a a' from sm_invol _] at hg
        obtain ⟨g', hg', -⟩ := strip_pull hDh hun (by rw [← undo_half h.land]; exact hin)
          (hAsub hb') (hAsub ha') hg
        exact ⟨g', hg'⟩
      · have h1 := span_move (K := turnMap a '' closure half) (hK.image_of_continuousOn t1).isClosed
          hΨc hΨi hL.simple_esc w1 hAs hAs (by rw [hwall]; exact image_mono w3)
          (by rw [hray]; exact image_mono hAsub) (by rw [hwall, hpull _ w3])
          (by conv_rhs => rw [hray, hpull _ hAsub])
          (by
            rw [w4, show (escaping (reflectArms a).1).finish = pole from hL.esc_finish, ← t4]
            exact (hΨ _ (by rw [pt_zero']; exact N9_8.realPt_mem_closure_half 0)).symm)
          (by
            rw [hA0, hA1, ← t4]
            exact (hΨ _ (by rw [pt_zero']; exact N9_8.realPt_mem_closure_half 0)).symm)
          hS (by rw [hU']; exact image_mono (inter_subset_left.trans subset_closure))
          (by rw [hUU]; exact hUo) (by rw [hUU]; exact inter_subset_left)
        rw [hUU, ← ea, ← eb] at h1
        change Span U (Ψ (turnMap a a')) (Ψ (turnMap a b')) _ _ at h1
        rw [hΨ _ (hAsub ha'), hΨ _ (hAsub hb')] at h1
        exact h1
    · show ((Chamber.mk U b' a').image (unroll a)).flip.image stripMirror = C'
      rw [unroll_eq h.land, image_form]
      show (⟨turnMap a '' U, turnMap a a', turnMap a b'⟩ : Chamber) = C'
      rw [← hU', ea, eb]

end Main

end IGBlueprint.Lib.N15_8Fin
