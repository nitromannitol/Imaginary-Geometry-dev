import IGBlueprint.Lib.N5_3FinGap

/-!
# `ArcPart` of node 79.1: the plane topology

`apart_of_miss`: a curve pasted on one side of a good chord has no arc on the chord, when in one chart of each pocket the branch misses all rational points `≠ 0` of the real line.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedRwa
open IGBlueprint IGBlueprint.Lib.N5_3Fin N6_6Region

variable {σ : Side} {c y : Curve} {p : Pocket}

/-- A simple curve which is real on an interval of times passes through a rational point `≠ 0`. -/
theorem rational_hit {b : Curve} (hb : Good b) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (H : ∀ r ∈ Ioo s t, b.run r ∈ closure half ∧ b.run r ∉ half) : ∃ x : ℚ, (x : ℝ) ≠ 0 ∧ realPt x ∈ b.trace := by
  have h01 : ∀ r ∈ Ioo s t, r ∈ Ioo (0:ℝ) 1 := fun r hr => ⟨hs.trans_lt hr.1, hr.2.trans_le ht⟩
  have hx : ∀ r ∈ Ioo s t, ∃ x : ℝ, b.run r = realPt x := fun r hr => by
    rcases half_cases (H r hr).1 with h | h | h
    · exact ((H r hr).2 h).elim
    · refine absurd (hb.1 (Ioo_subset_Icc_self (h01 r hr)) (right_mem_Icc.2 zero_le_one) (h.trans ?_)) (h01 r hr).2.ne
      exact hb.2.2.1.symm
    · exact h
  set f : ℝ → ℝ := fun r => (value (b.run r)).re with hf
  have hfx : ∀ r ∈ Ioo s t, b.run r = realPt (f r) := fun r hr => by
    obtain ⟨x, h⟩ := hx r hr
    have : f r = x := by simp only [hf, h]; rfl
    rw [this, h]
  have hc : ContinuousOn f (Ioo s t) := fun r hr => by
    have h1 : ContinuousAt value (b.run r) := by
      rw [hfx r hr]; exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact (Complex.continuous_re.continuousAt.comp (h1.comp (N17_2Window.continuous_run b).continuousAt)).continuousWithinAt
  obtain ⟨m, hm1, hm2⟩ := exists_between hst
  obtain ⟨n, hn1, hn2⟩ := exists_between hm2
  have im : m ∈ Ioo s t := ⟨hm1, hm2⟩
  have in' : n ∈ Ioo s t := ⟨hm1.trans hn1, hn2⟩
  have hsub : uIcc m n ⊆ Ioo s t := (convex_Ioo s t).ordConnected.uIcc_subset im in'
  have hne : f m ≠ f n := fun e => hn1.ne (hb.1 (Ioo_subset_Icc_self (h01 m im)) (Ioo_subset_Icc_self (h01 n in')) (by rw [hfx m im, hfx n in', e]))
  have hq : ∃ x : ℚ, (x : ℝ) ∈ uIcc (f m) (f n) := by
    obtain ⟨x, h1, h2⟩ := exists_rat_btwn (min_lt_max.2 hne)
    exact ⟨x, h1.le, h2.le⟩
  obtain ⟨x, hxq⟩ := hq
  obtain ⟨r, hr, e⟩ := intermediate_value_uIcc (hc.mono hsub) hxq
  have hr' := hsub hr
  have e2 : b.run r = realPt x := by rw [hfx r hr', e]
  refine ⟨x, fun h0 => ?_, r, Ioo_subset_Icc_self (h01 r hr'), e2⟩
  refine (h01 r hr').1.ne' (hb.1 (Ioo_subset_Icc_self (h01 r hr')) (left_mem_Icc.2 zero_le_one) (e2.trans ?_))
  rw [h0, show realPt 0 = pt 0 by simp [realPt]]
  exact hb.2.1.symm

/-- The part of the curve in one closed pocket. -/
theorem pocket_hit (h : Pasted c y σ) (hp : p.ofChord c) (hs : p.side = σ) {u v : ℝ} (huv : u < v)
    (hu : clk y p.entry ≤ u) (hv : v ≤ clk y p.exit) (H : ∀ t ∈ Icc u v, y.run t ∈ c.trace) :
    ∃ x : ℚ, (x : ℝ) ≠ 0 ∧ realPt x ∈ (p.branch y).trace := by
  have hb := branch_good h hp hs
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h.2.2.2.1 p hp hs
  have a0 : 0 ≤ clk y p.entry := (N17_2Step.firstTime_spec h1).1.1
  have b1 : clk y p.exit ≤ 1 := (N17_2Step.firstTime_spec h2).1.2
  have hI : ∀ t ∈ Icc (clk y p.entry) (clk y p.exit), t ∈ unitInterval := fun t ht => ⟨a0.trans ht.1, ht.2.trans b1⟩
  have back : ∀ t ∈ Icc (clk y p.entry) (clk y p.exit), ∃ s ∈ unitInterval, p.chart ((p.branch y).run s) = y.run t := fun t ht => by
    have : y.run t ∈ p.chart '' (p.branch y).trace := by rw [branch_run h hp hs]; exact ⟨t, ht, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := this
    exact ⟨s, hs, e⟩
  have forth : ∀ s ∈ unitInterval, ∃ t ∈ Icc (clk y p.entry) (clk y p.exit), p.chart ((p.branch y).run s) = y.run t := fun s hs' => by
    have : p.chart ((p.branch y).run s) ∈ y.run '' Icc (clk y p.entry) (clk y p.exit) := by
      rw [← branch_run h hp hs]; exact mem_image_of_mem _ ⟨s, hs', rfl⟩
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, e.symm⟩
  have iu : u ∈ Icc (clk y p.entry) (clk y p.exit) := ⟨hu, huv.le.trans hv⟩
  have iv : v ∈ Icc (clk y p.entry) (clk y p.exit) := ⟨hu.trans huv.le, hv⟩
  obtain ⟨s, js, es⟩ := back u iu
  obtain ⟨t, jt, et⟩ := back v iv
  have hst : s < t := by
    rcases lt_trichotomy s t with h3 | h3 | h3
    · exact h3
    · subst h3
      exact absurd (h.2.1 (hI u iu) (hI v iv) (es.symm.trans et)) huv.ne
    · exact absurd (branch_clock h hp hs jt js (hI v iv) (hI u iu) et es h3) huv.not_gt
  refine rational_hit hb js.1 hst jt.2 fun r hr => ?_
  have jr : r ∈ unitInterval := ⟨js.1.trans hr.1.le, hr.2.le.trans jt.2⟩
  obtain ⟨w, iw, ew⟩ := forth r jr
  have w1 := branch_clock h hp hs js jr (hI u iu) (hI w iw) es ew hr.1
  have w2 := branch_clock h hp hs jr jt (hI w iw) (hI v iv) ew et hr.2
  refine ⟨hb.2.2.2 ⟨r, jr, rfl⟩, fun hh => ?_⟩
  exact (dom_in hp (hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo hh)).2 (ew ▸ H w ⟨w1.le, w2.le⟩)

/-- **No common arc.** -/
theorem apart_of_miss (hc : Good c) (h : Pasted c y σ)
    (H : ∀ (i : Disks σ c) (x : ℚ), (x : ℝ) ≠ 0 → realPt x ∉ ((representative i).branch y).trace) :
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ t ∈ Ioo u v, y.run t ∉ c.trace := by
  intro u v hu huv hv
  by_contra hn
  push Not at hn
  obtain ⟨m, hm⟩ := exists_between huv
  have im : m ∈ unitInterval := ⟨hu.trans hm.1.le, hm.2.le.trans hv⟩
  have hK : IsClosed (y.run '' (Icc 0 1 \ Ioo u v)) :=
    ((isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run y)).isClosed
  have hmK : y.run m ∈ (y.run '' (Icc 0 1 \ Ioo u v))ᶜ := by
    rintro ⟨w, hw, e⟩
    exact hw.2 (h.2.1 hw.1 im e ▸ hm)
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (h.2.2.2.2.2 ⟨m, im, rfl⟩) _ hK.isOpen_compl hmK
  obtain ⟨p, ⟨hp, hs⟩, hz'⟩ := mem_iUnion₂.1 hz'
  -- the chosen chart of the pocket
  obtain ⟨hr, hrs, hrd⟩ := rep_info (⟨p.dom, p, hp, hs, rfl⟩ : Disks σ c)
  obtain ⟨e1, e2⟩ := same_ends hp hr hc.1 (congrArg onSphere hrd.symm)
  set i : Disks σ c := ⟨p.dom, p, hp, hs, rfl⟩
  rw [e1, e2, between_trace h hr hrs] at hz'
  obtain ⟨w, hw, rfl⟩ := hz'
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h.2.2.2.1 _ hr hrs
  obtain ⟨i1, r1⟩ := N17_2Step.firstTime_spec h1
  obtain ⟨i2, r2⟩ := N17_2Step.firstTime_spec h2
  have iw : w ∈ unitInterval := ⟨i1.1.trans hw.1, hw.2.trans i2.2⟩
  have hwo : w ∈ Ioo u v := by
    by_contra h3; exact hz ⟨w, ⟨iw, h3⟩, rfl⟩
  have hAB : clk y (representative i).entry < clk y (representative i).exit := by
    refine (hw.1.trans hw.2).lt_of_ne fun e => ?_
    have h3 : (representative i).entry = (representative i).exit := by rw [← r1, ← r2]; exact congrArg y.run e
    exact OnePoint.coe_ne_infty _ (chart_inj hr zero_half N17_2Chart.pole_mem h3)
  have hlt : max u (clk y (representative i).entry) < min v (clk y (representative i).exit) :=
    max_lt (lt_min huv (hwo.1.trans_le hw.2)) (lt_min (hw.1.trans_lt hwo.2) hAB)
  obtain ⟨a, ha, ha'⟩ := exists_between hlt
  obtain ⟨b, hb, hb'⟩ := exists_between ha'
  obtain ⟨x, hx, hx'⟩ := pocket_hit h hr hrs hb ((le_max_right _ _).trans ha.le) (hb'.le.trans (min_le_right _ _)) fun t ht =>
    hn t ⟨((le_max_left _ _).trans_lt ha).trans_le ht.1, ht.2.trans_lt (hb'.trans_le (min_le_left _ _))⟩
  exact H i x hx hx'

end IGBlueprint.Lib.N79_1FedRwa
