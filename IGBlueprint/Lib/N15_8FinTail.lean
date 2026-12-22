import IGBlueprint.Lib.N15_8FinChart
import IGBlueprint.Lib.N14_2Mark

/-!
# Node 15.8: the two charts of the remaining region

`tail_charts`: `x` and `y` are the two lines, `v` the path in the pocket of `y` up to its visit, `r` the
arm in the pocket of `x`. The chart of the region left by `v`, sent into the pocket of `y`, and the chart
of the pocket of `r`, sent into the pocket of `x`, agree up to a dilation, which carries the end of the
right side of `v` to `1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N17_2Chart
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

theorem extreme_mem {c : Curve} (h0 : c.start = pt 0) :
    realPt (rayExtreme c 0) ∈ c.trace ∧ 0 ≤ rayExtreme c 0 := by
  have hS : insert 0 (c.realTrace ∩ Ici 0) = c.realTrace ∩ Ici 0 := by
    refine insert_eq_of_mem ⟨?_, show (0 : ℝ) ≤ 0 from le_rfl⟩
    show realPt 0 ∈ c.trace
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hc : IsCompact (c.realTrace ∩ Ici 0) ∨ ¬ BddAbove (c.realTrace ∩ Ici 0) := by
    by_cases h : BddAbove (c.realTrace ∩ Ici 0)
    · refine Or.inl (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
      · exact ((N9_8.isClosed_trace c).preimage contReal).inter isClosed_Ici
      · exact (Metric.isBounded_Icc (0 : ℝ) (sSup (c.realTrace ∩ Ici 0))).subset
          fun x hx => ⟨hx.2, le_csSup h hx⟩
    · exact Or.inr h
  unfold rayExtreme
  rw [hS]
  have hne : (c.realTrace ∩ Ici 0).Nonempty := ⟨0, by rw [← hS]; exact mem_insert _ _⟩
  rcases hc with h | h
  · have := h.sSup_mem hne
    exact ⟨this.1, this.2⟩
  · rw [Real.sSup_of_not_bddAbove h]
    exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩, le_rfl⟩

theorem out_real {x : Curve} {p : Pocket} (h : Out x p) {t : ℝ} (h1 : -1 < t) (h2 : t < 0) :
    ∃ u < 1, out x (realPt t) = realPt u := by
  have hr : ∀ {u : ℝ}, 0 < u → u ∈ p.side.ray := fun {u} hu => by
    show 0 < p.side.sign * u
    rw [h.sign, one_mul]; exact hu
  have hb := N5_3Fin.coord_base h.spec.1 (hr (show 0 < t + 1 by linarith))
  have hm := N5_3Fin.atReal_mono h.spec.1 (hr (show 0 < t + 1 by linarith)) (hr one_pos)
    (show t + 1 < 1 by linarith)
  have h3 : p.atReal 1 = 1 := by
    have h4 := h.spec.2.2.1
    rw [h.sign] at h4
    exact N9_8.realPt_injective ((N5_3Fin.coord_base h.spec.1 (hr one_pos)).1.symm.trans h4)
  rw [h3] at hm
  refine ⟨_, hm, ?_⟩
  rw [h.eq]
  show p.chart (up (realPt t)) = _
  rw [up_real, hb.1]

theorem inn_real {y : Curve} {p : Pocket} (h : Inn y p) {t : ℝ} (h1 : -1 < t) :
    ∃ u < 1, up (inn y (realPt t)) = realPt u := by
  have hn : -(t + 1)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 (by linarith))
  have hr : -(t + 1)⁻¹ ∈ p.side.ray := by
    show 0 < p.side.sign * _
    rw [h.sign]; linarith
  have hb := N5_3Fin.coord_base h.spec.1 hr
  have h6 : 0 < p.side.sign * p.atReal (-(t + 1)⁻¹) := hb.2.2
  rw [h.sign] at h6
  refine ⟨p.atReal (-(t + 1)⁻¹) + 1, by linarith, ?_⟩
  rw [h.eq]
  show up (p.chart (turn (realPt t))) = _
  rw [turn_real h1.ne', hb.1, up_real]

theorem out_mark {x : Curve} {p : Pocket} (h : Out x p) : out x (realPt (-1)) ∈ x.trace := by
  rw [h.eq]
  show p.chart (up (realPt (-1))) ∈ _
  rw [up_real, show (-1 : ℝ) + 1 = 0 by norm_num, show realPt 0 = pt 0 from rfl,
    N5_3Fin.chart_zero h.spec.1]
  exact N9_8.run_mem_trace x _

theorem comp_eqOn {f g h : SphereMap} {d : ℝ}
    (e : EqOn f (g ∘ dilation d) (closure half)) {s : ℝ} (hs : f = h) :
    h (realPt s) = g (realPt (d * s)) := by
  rw [← hs, e (N9_8.realPt_mem_closure_half s)]
  show g (dilation d (pt (s : ℂ))) = g (pt ((d * s : ℝ) : ℂ))
  rw [N15_6P.dil_pt]
  push_cast
  rfl

/-- **The two charts of the remaining region.** -/
theorem tail_charts {y v x r : Curve} {p₁ p₂ q : Pocket} {υ σ τ : ℝ} (h1 : Inn y p₁)
    (hav : ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ y.trace) (h2 : Out x p₂) (hq : Inc r q) (hv : Good v)
    (hc : Cut v υ) (hJ : Joined x (y.map up) σ τ)
    (hs : (v.part 0 υ).map (up ∘ inn y) = x.part 0 σ)
    (hr : r.map (out x) = (y.map up).part 0 τ) {U : Region} {f : SphereMap} {a : ℝ}
    (hU : IsComp (half \ (v.part 0 υ).trace) U) (hf : ChordChart f U (v.part 0 υ).finish pole)
    (hm : CarriesMark f (v.part 0 υ) 0 a) :
    ∃ d : ℝ, 0 < d ∧ d * a = 1 ∧
      EqOn ((up ∘ inn y) ∘ f) ((out x ∘ incomingChart r) ∘ dilation d) (closure half) := by
  set c := v.part 0 υ with hcdef
  set F := up ∘ inn y with hF
  have hcs : c.trace ⊆ closure half := part_sub hv.2.2.2 le_rfl hc.mem.1.le hc.mem.2.le
  have hct : F '' c.trace = x.run '' Icc 0 σ := by
    rw [← N6_4Fin.trace_map_on isClosed_closure.isCompact hcs h1.pcont, hs,
      N15_1.trace_part x le_rfl hJ.s.1.le hJ.s.2.le]
  have hrt : out x '' r.trace = (y.map up).run '' Icc 0 τ := by
    rw [← N6_4Fin.trace_map_on isClosed_closure.isCompact hq.land.sub h2.cont, hr,
      N15_1.trace_part (y.map up) le_rfl hJ.t.1.le hJ.t.2.le]
  have hsplit : ∀ {c : Curve} {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      c.trace = c.run '' Icc 0 s ∪ c.run '' Icc s 1 := fun {c s} hs => by
    rw [← image_union, Icc_union_Icc_eq_Icc hs.1.le hs.2.le]; rfl
  have htl : x.run '' Icc σ 1 = (y.map up).run '' Icc τ 1 := by
    rw [← N15_1.trace_part x hJ.s.1.le hJ.s.2.le le_rfl, hJ.tail,
      N15_1.trace_part (y.map up) hJ.t.1.le hJ.t.2.le le_rfl]
  set T := x.trace ∪ (y.map up).trace with hT
  have hTx : x.trace ∪ out x '' r.trace = T := by
    rw [hrt, hT, hsplit (c := x) hJ.s, hsplit (c := y.map up) hJ.t, ← htl]
    ext z; simp only [mem_union]; tauto
  have hTy : (y.map up).trace ∪ F '' c.trace = T := by
    rw [hct, hT, hsplit (c := x) hJ.s, hsplit (c := y.map up) hJ.t, htl]
    ext z; simp only [mem_union]; tauto
  have hTc : IsClosed T := (N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)
  obtain ⟨s1, s2, s3⟩ := h1.strip hav
  obtain ⟨t1, t2, t3⟩ := h2.strip
  obtain ⟨u1, u2⟩ := comp_closed hU
  obtain ⟨a1, a2⟩ := region_off h1.pcont h1.pinj s2 s3 hcs u1 u2
  obtain ⟨b1, b2⟩ := region_off h2.cont h2.inj t2 t3 hq.land.sub (N6_6Region.dom_in hq.spec.1)
    (N6_6Region.dom_closed hq.spec.1)
  rw [hTy] at a1 a2
  rw [hTx] at b1 b2
  have hnp : pole ∉ F '' half := fun h => not_pole_half (s2 h).1
  have hnp' : pole ∉ out x '' half := fun h => not_pole_half (t2 h).1
  have hC1 := strip_chord_comp hnp s1 hf (u1.trans sdiff_subset)
  have hC2 := N17_2Comp.stripChart_comp hnp' t1 hq.strip
    ((N6_6Region.dom_in hq.spec.1).trans sdiff_subset)
  have e1 : F c.finish = x.run σ := by
    rw [← N31_6.finish_part x 0 σ, ← hs]
    exact (N6_4Fin.finish_map_on hcs h1.pcont).symm
  have e2 : out x r.finish = x.run σ := by
    have := congrArg Curve.finish hr
    rw [N6_4Fin.finish_map_on hq.land.sub h2.cont, N31_6.finish_part] at this
    rw [this, ← hJ.meet]
  have e3 : F pole = realPt 1 := by
    show up (inn y pole) = _
    rw [h1.end hav, up_zero]
  have hC1 : ChordChart (F ∘ f) (F '' U) (x.run σ) (realPt 1) := e1 ▸ e3 ▸ hC1
  rw [e2, h2.zero] at hC2
  obtain ⟨m0, m1, m2⟩ := hm
  have hc0 : c.start = pt 0 := by rw [hcdef, N31_6.start_part]; exact hv.2.1
  obtain ⟨x1, x2⟩ := extreme_mem hc0
  -- the reading of the first chart behind the mark
  have key1 : ∀ s, a < s → ∃ t : ℝ, 0 < t ∧ realPt t ∉ c.trace ∧ f (realPt s) = realPt t := by
    intro s hs
    obtain ⟨t, ht, he⟩ := m2.mapsTo hs
    have ht' : rayExtreme c 0 < t := ht
    refine ⟨t, x2.trans_lt ht', fun hmem => ?_, he.symm⟩
    have hb : BddAbove (insert 0 (c.realTrace ∩ Ici 0)) := by
      by_contra hn
      have hne : ∀ K : ℝ, ∃ z ∈ c.realTrace, K < z := by
        intro K
        rw [not_bddAbove_iff] at hn
        obtain ⟨z, hz, hzK⟩ := hn (max K 0)
        rcases hz with rfl | hz
        · exact absurd hzK (not_lt.2 (le_max_right _ _))
        · exact ⟨z, hz.1, (le_max_left _ _).trans_lt hzK⟩
      have hp : pole ∈ c.trace := by
        refine (N9_8.isClosed_trace c).closure_subset (mem_closure_iff_nhds.2 fun V hV => ?_)
        obtain ⟨K, hK⟩ := ((tendsto_real_top.mono_right
          nhdsWithin_le_nhds).eventually hV).exists_forall_of_atTop
        obtain ⟨z, hz, hzK⟩ := hne K
        exact ⟨realPt z, hK z hzK.le, hz⟩
      obtain ⟨u, hu, he⟩ := (N15_1.trace_part v le_rfl hc.mem.1.le hc.mem.2.le ▸ hp :
        pole ∈ v.run '' Icc 0 υ)
      have := hv.1 (show u ∈ Icc (0 : ℝ) 1 from ⟨hu.1, hu.2.trans hc.mem.2.le⟩) ⟨zero_le_one, le_rfl⟩
        (he.trans hv.2.2.1.symm)
      linarith [hu.2, hc.mem.2]
    exact absurd (le_csSup hb (mem_insert_of_mem _ ⟨hmem, (x2.trans_lt ht').le⟩)) (not_le.2 ht')
  have hoff1 : ∀ {t : ℝ}, 0 < t → realPt t ∉ c.trace → F (realPt t) ∉ T := by
    intro t ht hnt
    rw [← hTy]
    rintro (h5 | ⟨w, hw, he⟩)
    · rw [trace_map_up] at h5
      obtain ⟨w, hw, he⟩ := h5
      exact h1.off (Or.inr ⟨t, by show (-1 : ℝ) < t; linarith, rfl⟩) (inj_up he ▸ hw)
    · exact hnt (h1.pinj (hcs hw) (N9_8.realPt_mem_closure_half t) he ▸ hw)
  have key2 : ∀ s, 1 < s → (∃ u < 1, (out x ∘ incomingChart r) (realPt s) = realPt u) ∧
      (out x ∘ incomingChart r) (realPt s) ∉ T := by
    intro s hs
    obtain ⟨t, ht, he, hh, -, -⟩ := hq.real (zero_lt_one.trans hs)
    have h6 := hh hs
    show (∃ u < 1, out x (incomingChart r (realPt s)) = realPt u) ∧ out x (incomingChart r (realPt s)) ∉ T
    rw [he]
    refine ⟨out_real h2 h6 ht, ?_⟩
    rw [← hTx]
    rintro (h5 | ⟨w, hw, he'⟩)
    · exact h2.off (Or.inr ⟨t, h6, rfl⟩) h5
    · exact hq.off ht h6.le (h2.inj (hq.land.sub hw) (N9_8.realPt_mem_closure_half t) he' ▸ hw)
  obtain ⟨d, hd, hE⟩ := match_charts hTc hC1 hC2 a1 b1 a2 b2 (a := a) (b := 1) (fun s hs => by
    obtain ⟨t, ht, -, he⟩ := key1 s hs
    show ∃ u < 1, F (f (realPt s)) = realPt u
    rw [he]
    exact inn_real h1 (by linarith)) key2
  refine ⟨d, hd, ?_, hE⟩
  have hread : ∀ s, F (f (realPt s)) = out x (incomingChart r (realPt (d * s))) := fun s =>
    comp_eqOn hE (h := F ∘ f) rfl
  refine le_antisymm ?_ ?_
  · by_contra hn
    refine (key2 (d * a) (not_le.1 hn)).2 ?_
    show out x (incomingChart r (realPt (d * a))) ∈ T
    rw [← hread, m1, ← hTy]
    exact Or.inr ⟨_, x1, rfl⟩
  · refine le_of_forall_gt fun b hb => ?_
    -- behind the mark the reading is off the traces
    have hs : a < b / d := by rw [lt_div_iff₀ hd]; linarith
    obtain ⟨t, ht, hnt, he⟩ := key1 _ hs
    have h7 := hoff1 ht hnt
    rw [← he, hread, mul_div_cancel₀ _ hd.ne'] at h7
    by_contra hn
    have hb1 : b ≤ 1 := not_lt.1 hn
    have hb0 : 0 < b := lt_of_le_of_lt (mul_nonneg hd.le m0) hb
    apply h7
    rw [hT]
    refine Or.inl ?_
    rcases hb1.lt_or_eq with h8 | h8
    · obtain ⟨t', -, he', -, -, h9⟩ := hq.real hb0
      rw [he']
      obtain ⟨s, -, hs⟩ := h2.on (h9 h8)
      rw [hs]
      exact N9_8.run_mem_trace x s
    · rw [h8, hq.mark_one]
      exact out_mark h2

end IGBlueprint.Lib.N15_8Fin
