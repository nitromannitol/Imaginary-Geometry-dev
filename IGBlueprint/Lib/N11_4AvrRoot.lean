import IGBlueprint.Lib.N11_4AvrWalk

/-!
# Node 11.4, the arrival, part A6: room from the tip to the end in the longer tube, uniformly in the key

`cross_parts`: the slit is its crossing and what comes after. `slit_route`: the route of the models for a crossing.
`slit_local`: this route gives room, with one `δ`, for all slits whose crossing is near the given one. `roomStepA`: a
finite cover of the compact family of crossings. The pattern is `rear_local` and `rearRoomC` of `N11_4FrW*`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N11_4R (boxValid)
open IGBlueprint.Lib.N11_4Fre (near_sub)

variable {J : Junction} {k : Key}

theorem turn_closed_half (e : End) {p : Sph} (h : p ∈ closure half) : e.turn p ∈ closure half := by
  cases e with
  | bottom => exact h
  | top => exact N11_4FrV.exchange_cl h

/-- What a route avoids besides the far levels. -/
def shun (J : Junction) : Set Sph := zone (J.box .free).F.box ∪ backs J

theorem shun_closed (hJ : J.OK) : IsClosed (shun J) := (zone_closed (box_near hJ).1).union (backs_closed hJ)

/-- **The slit is its crossing and what comes after it.** -/
theorem cross_parts (hJ : J.OK) (hk : SlitKey J k) :
    (k.2.through (J.box .free).F.box.w).trace ⊆ k.2.trace ∧
    k.2.trace ⊆ (k.2.through (J.box .free).F.box.w).trace ∪ shun J ∧
    (k.2.through (J.box .free).F.box.w).start = k.2.start := by
  have hE := (box_near hJ).1
  have hc := N11_3Fin.run_cont k.2
  obtain ⟨T, σ, d, -, -⟩ := N11_3Fin.exists_cut hE k.2
  have h1 : k.2.through (J.box .free).F.box.w = N11_3Fin.seg k.2.run 0 T := d.toW
  have h2 := slit_rear hJ hk
  rw [d.fromW, N11_3Fin.seg_trace hc d.T_mem N11_3Fin.I1, uIcc_of_le d.T_mem.2] at h2
  rw [h1, N11_3Fin.seg_trace hc N11_3Fin.I0 d.T_mem, uIcc_of_le d.T_mem.1]
  refine ⟨image_mono (Icc_subset_Icc le_rfl d.T_mem.2), ?_, (N11_3Fin.seg_ends hc N11_3Fin.I0 d.T_mem).1⟩
  rintro _ ⟨u, hu, rfl⟩
  rcases le_total u T with h | h
  · exact Or.inl ⟨u, ⟨hu.1, h⟩, rfl⟩
  · exact Or.inr (h2 ⟨u, ⟨h, hu.2⟩, rfl⟩)

/-- **The route of the models** for the crossing `x`. -/
theorem slit_route (hJ : J.OK)
    (hu : ∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) {x : Curve}
    (hx : x ∈ (J.box .free).F.K) :
    ∃ ρ : Curve, Route (J.box .free).X.longer J.e (J.box .free).F.box J.δ x ρ ∧ ρ.trace ⊆ closure half ∧
      Disjoint ρ.trace (shun J ∪ far J) := by
  have hbox := hJ.models.midBox J.i
  have hex : ∀ s, ∃ y : Curve, J.e.wallValue (J.p.wall s) ≠ 0 → y ∈ (J.edge J.h s).K := fun s => by
    by_cases h : J.e.wallValue (J.p.wall s) ≠ 0
    · obtain ⟨c, h1, h2, h3⟩ := hu s h
      exact ⟨_, fun _ => (hJ.models.edgeBox J.h s h).crossing c h1 h2 h3⟩
    · exact ⟨x, fun k => (h k).elim⟩
  choose y hy using hex
  obtain ⟨ρ, q, hR, -⟩ := hJ.models.routed J.i J.h J.j J.a J.b hJ.fits x hx y hy
  have hR' : Route (J.box .free).X.longer J.e (J.box .free).F.box J.δ x ρ := by
    rw [box_eq hJ]; exact hR
  have hxs : x.start ∈ half := cross_half hbox.valid hx ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hcl : ρ.trace ⊆ closure half := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with rfl | h0
    · exact subset_closure ((show ρ.run 0 = x.start from hR.start) ▸ hxs)
    rcases hu.2.eq_or_lt with rfl | h1
    · exact (show ρ.run 1 = _ from hR.finish) ▸ turn_closed_half J.e (mem_closure_pt.2 (by simp))
    · exact subset_closure (hR.inside ⟨u, ⟨h0, h1⟩, rfl⟩)
  have hfol : (J.A.mid J.i).longer.follows ρ := by
    obtain ⟨al, hal, h⟩ := hR.room
    refine ⟨al, hal, fun i hi z hz => h i hi z hz ⟨?_, hcl ?_⟩⟩
    · show sdist z z < J.δ
      rw [CurveBorel.sdist_self]; exact hJ.models.pos
    · have h1 := div_mem hal i hi.le
      have h2 := div_mem hal (i + 1) hi
      have h3 : (ρ.part (al i) (al (i + 1))).trace = ρ.run '' uIcc (al i) (al (i + 1)) :=
        N11_3Fin.seg_trace (N11_3Fin.run_cont ρ) h1 h2
      rw [h3] at hz
      obtain ⟨w, hw, e⟩ := hz
      exact ⟨w, ordConnected_Icc.uIcc_subset h1 h2 hw, e⟩
  have hz : Disjoint ρ.trace (zone (J.box .free).F.box) := by
    have := hR'.out.2
    rwa [N14_1.trace_rev_eq] at this
  obtain ⟨h1, h2⟩ := route_off hJ (hJ.models.narrower J.i ρ hfol) hcl hz
  refine ⟨ρ, hR', hcl, disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨hz, h1⟩, disjoint_left.2 fun p hp hf => ?_⟩⟩
  exact hf (near_sub J.e (by linarith [hJ.pos]) (h2 hp))

/-- **Room for all slits whose crossing is near a given one.** -/
theorem slit_local (hJ : J.OK) {x ρ : Curve} (hx : x ∈ (J.box .free).F.K)
    (hR : Route (J.box .free).X.longer J.e (J.box .free).F.box J.δ x ρ) (hρh : ρ.trace ⊆ closure half)
    (hρZ : Disjoint ρ.trace (shun J ∪ far J)) (r : Side → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ (k : Key) (a : ChordData) (b ℓs : Side → ℝ), SlitKey J k →
      SlitChart J r k a b ℓs → x.fd (k.2.through (J.box .free).F.box.w) < η →
        ∀ δ, 0 < δ → δ ≤ δ0 → (J.box .free).X.longer.room a r δ := by
  have hbox := hJ.models.midBox J.i
  have hv : boxValid (J.box .free).F J.N J.H := hbox.valid
  have hE := hv.1
  have hδr := hJ.models.pos
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ih : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hro : IsOpen (half \ far J) := N17_2Far.isOpen_half.sdiff (far_closed J)
  have hrh : half \ far J ⊆ half := sdiff_subset
  have hbx : (J.box .free).F.box.F '' rc 0 2 1 ⊆ half \ far J := by
    rintro _ ⟨z, hz, rfl⟩
    have hf : z ∈ EndBox.frame := rc_frame (by norm_num) (by norm_num) (by norm_num) hz
    exact ⟨frame_half hE hf, fun h => h (near_sub J.e (by linarith [hJ.pos]) ((box_near hJ).2 ⟨z, hf, rfl⟩))⟩
  have hZc : IsClosed (shun J) := shun_closed hJ
  have hxb := cross_sub hv hx
  have hxh := (cross_half hv hx).trans subset_closure
  have hend : J.e.turn (pt 0) ∉ half := turn_line J.e
  -- the route
  have hρ0 : ρ.run 0 = x.run 0 := hR.start
  have hρ1 : ρ.run 1 = J.e.turn (pt 0) := hR.finish
  have hρf : ∀ u ∈ Icc (0:ℝ) 1, ρ.run u ∉ far J := fun u hu h => disjoint_left.1 hρZ ⟨u, hu, rfl⟩ (Or.inr h)
  have hρ0r : ρ.run 0 ∈ half \ far J := hρ0 ▸ hbx (hxb ⟨0, i0, rfl⟩)
  have hρI : ∀ u ∈ Ico (0:ℝ) 1, ρ.run u ∈ half \ far J := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · exact hρ0r
    · exact ⟨hR.inside ⟨u, ⟨h, hu.2⟩, rfl⟩, hρf u ⟨hu.1, hu.2.le⟩⟩
  have hρc : IsCompact ρ.trace := trace_compact ρ
  have hxc : IsCompact x.trace := trace_compact x
  set β := dpath ρ with hβ
  have hβc : ContinuousOn β (Icc 0 1) := dpath_cont hρh
  have hβi : InjOn β (Icc 0 1) := dpath_inj hρh hR.simple
  obtain ⟨m1, hm1, G1⟩ := gap hρc (hZc.union (far_closed J)) hρh hρZ
  obtain ⟨m2, hm2, G2⟩ := balls (A := {ρ.run 0}) isCompact_singleton hro hrh (singleton_subset_iff.2 hρ0r)
  replace G2 : ball (β 0) m2 ⊆ mob I '' (half \ far J) := G2 _ rfl
  have hoffx : ∀ u ∈ Ioc (0:ℝ) 1, ρ.run u ∉ x.trace := fun u hu h => by
    have h1 : ρ.run u = x.start := hR.off ⟨⟨u, Ioc_subset_Icc_self hu, rfl⟩, h⟩
    exact hu.1.ne (hR.simple i0 (Ioc_subset_Icc_self hu) (hρ0.trans h1.symm))
  obtain ⟨c, hc, G3⟩ := balls (A := {ρ.run (1 / 2)}) (O := (half \ far J) \ (shun J ∪ x.trace)) isCompact_singleton
    (hro.sdiff (hZc.union hxc.isClosed)) (sdiff_subset.trans hrh) (singleton_subset_iff.2
      ⟨hρI _ ⟨by norm_num, by norm_num⟩, fun h => h.elim (fun h' => disjoint_left.1 hρZ ⟨_, ih, rfl⟩ (Or.inl h'))
        (hoffx _ ⟨by norm_num, by norm_num⟩)⟩)
  replace G3 : ball (β (1 / 2)) c ⊆ mob I '' ((half \ far J) \ (shun J ∪ x.trace)) := G3 _ rfl
  have G3' : ∀ p ∈ closure half, p ∈ shun J ∪ x.trace → c ≤ ‖mob I p - β (1 / 2)‖ := fun p hp hpz => by
    by_contra hcon
    obtain ⟨p', hp', e'⟩ := G3 (mem_ball.2 (by rw [dist_eq_norm]; exact not_le.1 hcon))
    have e2 := dsc_inj (subset_closure (hrh hp'.1)) hp e'
    exact hp'.2 (e2 ▸ hpz)
  have hcorn : ∀ t : Side, corner J t ∈ closure half := fun t => turn_closed_half J.e (N2_9.realPt_mem_closure_half _)
  obtain ⟨m3, hm3, G4⟩ : ∃ m3 : ℝ, 0 < m3 ∧ ∀ t : Side, m3 ≤ ‖β 1 - mob I (corner J t)‖ := by
    have hne : ∀ t : Side, 0 < ‖β 1 - mob I (corner J t)‖ := fun t => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      have h2 : ρ.run 1 = corner J t := dsc_inj (hρh ⟨1, i1, rfl⟩) (hcorn t) h
      exact hρf 1 i1 (h2 ▸ level_off (corner_level J t))
    refine ⟨min ‖β 1 - mob I (corner J .left)‖ ‖β 1 - mob I (corner J .right)‖, lt_min (hne _) (hne _), fun t => ?_⟩
    cases t
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨al, hal, hpat⟩ := hR.room
  obtain ⟨e1, he1, U1⟩ := ez_unif hδr
  have hal01 := div_mem hal
  -- the numbers
  set ε := min (m2 / 4) (min (m3 / 2) (e1 / 2)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ε1 : ε ≤ m2 / 4 := min_le_left _ _
  have ε2 : ε ≤ m3 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ε3 : ε ≤ e1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set ε' := min (ε / 2) (min (1 / 2) (c / 6)) with hε'
  have hε'0 : 0 < ε' := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have a1 : ε' ≤ ε / 2 := min_le_left _ _
  have a2 : ε' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : ε' ≤ c / 6 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ0, hρ0', hmod⟩ := N74_1Mod.arc_modulus' (K_compact hv.2.2.2.2.2.2.1) (fun A hA => (hv.2.2.2.2.2.2.2.1 A hA).1)
    (show (0:ℝ) < ε' / 72 by positivity)
  obtain ⟨ℓ1, hℓ1, L1⟩ := ez_unif hρ0'
  have hBc : IsCompact ((J.box .free).F.box.F '' rc 0 2 1) :=
    (rc_compact _ _ _).image_of_continuousOn (hE.1.mono (rc_frame (by norm_num) (by norm_num) (by norm_num)))
  have hBh := hbx.trans hrh
  obtain ⟨m0, hm0, G5⟩ : ∃ m0 : ℝ, 0 < m0 ∧ ∀ p ∈ (J.box .free).F.box.F '' rc 0 2 1, ‖mob I p‖ + m0 ≤ 1 := by
    obtain ⟨p, hp, hmax⟩ := hBc.exists_isMaxOn ⟨_, hxb ⟨0, i0, rfl⟩⟩
      ((dsc_cont.mono (hBh.trans subset_closure)).norm)
    refine ⟨1 - ‖mob I p‖, sub_pos.2 (dsc_lt (hBh hp)), fun q hq => ?_⟩
    have : ‖mob I q‖ ≤ ‖mob I p‖ := hmax hq
    linarith
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := first_time (J.box .free).X.longer.n fun i hi => (hal01 i hi.le).1
  obtain ⟨κ', hκ', G6⟩ := leave hβc hβi hτ
  set κ := min (κ' / 2) (min (m1 / 4) (min (m2 / 8) (e1 / 4))) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have b1 : κ ≤ κ' / 2 := min_le_left _ _
  have b2 : κ ≤ m1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have b3 : κ ≤ m2 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : κ ≤ e1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨κ₁, hκ₁, hκ₁κ, G7⟩ := tip_scale hv hκ0
  obtain ⟨s₁, hs0, hs1, hsβ⟩ : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ ‖β s₁ - β 0‖ < κ₁ / 2 := by
    obtain ⟨σ, hσ, h⟩ := Metric.continuousWithinAt_iff.1 (hβc 0 i0) (κ₁ / 2) (by positivity)
    have h1 : 0 < min (σ / 2) 1 := lt_min (by positivity) one_pos
    refine ⟨min (σ / 2) 1, h1, min_le_right _ _, ?_⟩
    have := h (x := min (σ / 2) 1) ⟨h1.le, min_le_right _ _⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos h1]
      linarith [min_le_left (σ / 2) 1])
    rwa [dist_eq_norm] at this
  obtain ⟨g, hg, G8⟩ := gap (A := ρ.run '' Icc s₁ 1) (B := x.trace)
    (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont ρ).mono (Icc_subset_Icc_left hs0.le))) hxc.isClosed
    (by rintro _ ⟨u, hu, rfl⟩; exact hρh ⟨u, ⟨hs0.le.trans hu.1, hu.2⟩, rfl⟩)
    (disjoint_left.2 (by rintro _ ⟨u, hu, rfl⟩; exact hoffx u ⟨hs0.trans_le hu.1, hu.2⟩))
  set ℓ := min (ε' / 6) (min (ℓ1 / 2) (min (1 / 16) (min (m0 / 4) (m1 / 4)))) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity))))
  have c1 : ℓ ≤ ε' / 6 := min_le_left _ _
  have c2 : ℓ ≤ ℓ1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : ℓ ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have c4 : ℓ ≤ m0 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c5 : ℓ ≤ m1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set η := min (κ₁ / 18) (min (c / 18) (g / 18)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have d1 : η ≤ κ₁ / 18 := min_le_left _ _
  have d2 : η ≤ c / 18 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : η ≤ g / 18 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ0, hδ0, HT⟩ := room_of_walk (c₀ := c / 2) (ℓ := ℓ) (ε' := ε') (ε := ε) hℓ0 hε0 (by linarith) (by linarith) a2
    (by linarith) (by linarith)
  have RS : RouteSet J (J.box .free).X.longer (shun J) β al (c / 2) ℓ ε' ε κ m1 m2 := by
    refine ⟨hβc, hβi, fun u hu => ⟨_, hρI u hu, rfl⟩, congrArg (mob I) hρ1,
      fun u hu p hp hpZ => (G1 _ ⟨u, hu, rfl⟩ p hp hpZ).le, G2, fun y hy => ?_, fun p hp hpZ => ?_, hal, ?_, ?_,
      fun s => by linarith [G4 s], hκ0, by linarith, by linarith, hε0.le⟩
    · exact image_mono sdiff_subset (G3 (ball_subset_ball (by linarith) hy))
    · linarith [G3' p hp (Or.inl hpZ)]
    · intro i hi u hu z hz hzu
      have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨(hal01 i hi.le).1.trans hu.1, hu.2.trans (hal01 (i + 1) hi).2⟩
      refine hpat i hi (ρ.run u) ?_ ⟨?_, hz⟩
      · have h1 := N11_3Fin.seg_trace (N11_3Fin.run_cont ρ) (hal01 i hi.le) (hal01 (i + 1) hi)
        have h2 : (ρ.part (al i) (al (i + 1))).trace = ρ.run '' uIcc (al i) (al (i + 1)) := h1
        rw [h2, uIcc_of_le (hu.1.trans hu.2)]
        exact mem_image_of_mem _ hu
      · exact U1 _ (hρh ⟨u, hu1, rfl⟩) z hz (by rw [norm_sub_rev]; exact hzu.trans (by linarith))
    · intro v hvI hvb
      rw [mem_ball, dist_eq_norm] at hvb
      have h1 := G6 v hvI (hvb.trans_le (by linarith))
      exact ⟨h1.trans_le hτ1, fun i hi hiv => hτ2 i hi (hiv.trans_lt h1)⟩
  refine ⟨η, hη0, δ0, hδ0, fun k a b ℓs hk C hxk δ hδ hδδ => ?_⟩
  obtain ⟨t1, t2, t3⟩ := cross_parts hJ hk
  have hqK := hk.crossing
  set q := k.2.through (J.box .free).F.box.w with hq
  obtain ⟨n1, n2⟩ := curve_near hxk
  have hkh := (cross_half hv hqK).trans subset_closure
  have hkb := cross_sub hv hqK
  have hnear : ‖dpath q 0 - β 0‖ < κ₁ / 2 := by
    have h1 : ‖dpath q 0 - β 0‖ ≤ 9 * sdist (q.run 0) (ρ.run 0) := dsc_lip (hkh ⟨0, i0, rfl⟩) (hρh ⟨0, i0, rfl⟩)
    have h2 : sdist (q.run 0) (ρ.run 0) < η := by rw [hρ0, CurveBorel.sdist_comm]; exact n1
    linarith
  have hclose : ∀ p ∈ q.trace, ∃ q' ∈ x.trace, ‖mob I p - mob I q'‖ < 9 * η := fun p hp => by
    obtain ⟨q', hq', h1⟩ := n2 p hp
    refine ⟨q', hq', (dsc_lip (hkh hp) (hxh hq')).trans_lt ?_⟩
    rw [CurveBorel.sdist_comm]
    linarith
  obtain ⟨s, hs, h1, h2⟩ := G7 q hqK
  have hpoint : a.f pole = J.e.turn (pt 0) := by
    have h : a.goal = J.e.turn (pt 0) := by
      rw [C.goal]
      show (J.mid J.i).endAt.turn (pt 0) = _
      rw [hbox.side]
    exact h
  obtain ⟨lam, HTr⟩ := slit_walk (q := q) RS C (by positivity) hpoint hk.half
    (fun h => h.elim hend fun h' => hρf 1 i1 (hρ1 ▸ h')) t1 t2 t3 (hv.2.2.2.2.2.2.2.1 q hqK).1
    (hmod q hqK) L1 (fun p hp => G5 p (hkb hp)) hℓ0 (by linarith) c2 c3 (by linarith) hκ₁ hκ₁κ hs h1 h2 hs0 hs1
    (by
      rw [mem_ball, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (β s₁) (β 0) (dpath q 0)
      rw [norm_sub_rev (β 0)] at this
      linarith)
    (by linarith) (fun w hw p hp e2 => by
      obtain ⟨q', hq', h3⟩ := hclose p hp
      have h4 := G8 _ ⟨w, hw, rfl⟩ q' (hxh hq') hq'
      rw [norm_sub_rev, e2] at h3
      have h5 : ‖mob I q' - mob I (ρ.run w)‖ < 9 * η := h3
      linarith)
    (fun p hp => by
      obtain ⟨q', hq', h3⟩ := hclose p hp
      have h4 := G3' q' (hxh hq') (Or.inr hq')
      have := norm_sub_le_norm_sub_add_norm_sub (mob I q') (mob I p) (β (1 / 2))
      rw [norm_sub_rev (mob I q') (mob I p)] at this
      linarith)
  exact HT δ hδ hδδ _ a r b lam al HTr

/-- **A6.** -/
theorem roomStepA : RoomStepA := by
  intro J hJ _ hu r
  have hv : boxValid (J.box .free).F J.N J.H := (hJ.models.midBox J.i).valid
  have loc : ∀ x ∈ (J.box .free).F.K, ∃ η : ℝ, 0 < η ∧ ∃ δ0 : ℝ, 0 < δ0 ∧
      ∀ (k : Key) (a : ChordData) (b ℓs : Side → ℝ), SlitKey J k → SlitChart J r k a b ℓs →
        x.fd (k.2.through (J.box .free).F.box.w) < η → ∀ δ, 0 < δ → δ ≤ δ0 → (J.box .free).X.longer.room a r δ := by
    intro x hx
    obtain ⟨ρ, h1, h2, h3⟩ := slit_route hJ hu hx
    exact slit_local hJ hx h1 h2 h3 r
  choose! ηf hηf δf hδf hloc using loc
  obtain ⟨t, htK, ht⟩ : ∃ t : Finset Curve, (∀ x ∈ t, x ∈ (J.box .free).F.K) ∧
      ∀ k ∈ (J.box .free).F.K, ∃ x ∈ t, x.fd k < ηf x := cover (hv.2.2.2.2.2.2.1) hηf
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ t, δ ≤ δf x := by
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, h1⟩ := t.exists_min_image δf h
      exact ⟨δf x, hδf x (htK x hx), h1⟩
  refine ⟨δ, hδ, fun k a b ℓs hk _ C => ?_⟩
  obtain ⟨x, hx, hxk⟩ := ht _ hk.crossing
  exact hloc x (htK x hx) k a b ℓs hk C hxk δ hδ (hδt x hx)

end IGBlueprint.Lib.N11_4Arv
