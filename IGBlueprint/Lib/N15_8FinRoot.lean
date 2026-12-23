import IGBlueprint.Lib.N15_8FinReal

/-!
# Node 15.8: the left domain of the first line

`root_charts`: the left domain of the first line `x`, in the coordinate of its chart, is the image under
the chart of the pocket of `y` of the pocket of the first line `c` read there; the two charts agree up
to a dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N17_2Chart
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- The chart of a left pocket in its own plane. -/
theorem Inn.plain {y : Curve} {p : Pocket} (h : Inn y p) :
    inn y '' half = onSphere p.dom ∧
      StripChart (inn y) (onSphere p.dom) (inn y (pt 0)) (inn y pole) := by
  have hp := h.spec.1
  have hd : pole ∉ onSphere p.dom := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have h1 := N17_2Comp.stripChart_comp hd (DefectA03.stripChart_exchange hp.2.2.2.2.1) strip_up
    Subset.rfl
  have hi : inn y = p.chart ∘ exchange ∘ up := h.eq
  have e : inn y '' half = onSphere p.dom := by
    rw [hi, ← Function.comp_assoc, image_comp, strip_up.1.1.1.2.2.1.image_eq, image_comp,
      DefectA03.bijOn_exchange.image_eq, N9_8.image_half hp]
  have h3 : (p.chart ∘ exchange) '' half = onSphere p.dom := by
    rw [image_comp, DefectA03.bijOn_exchange.image_eq, N9_8.image_half hp]
  rw [h3, Function.comp_assoc, ← hi] at h1
  exact ⟨e, ⟨h1.1.1, rfl, rfl⟩, h1.2⟩

theorem left_incident {y : Curve} (h : N15_5Fin.Open .left y) : N15_7Fin.Left y (incident y (-1)) :=
  N15_7Fin.left_of h h.spec.1 (N15_5Fin.spec_side h.spec)

/-- The bank behind the visit belongs to the tail. -/
theorem bank_tail {y c x : Curve} {a : Arms} {υ σ τ : ℝ} (h : Fact x a y c) (hD : Data x a y c υ σ τ)
    {t tυ : ℝ} (htυ : realPt tυ = c.run υ) (ht : t ∈ Icc tυ (-1)) :
    (up ∘ inn y) (realPt t) ∈ x.trace := by
  have hI := h.inn
  have hY := simple_up h.gy.1 h.gy.2.2.2
  obtain ⟨hr1, hr2⟩ := hI.real_pole h.y1
  have htυ1 : tυ < -1 := by
    obtain ⟨z, hz, hze⟩ := hD.cut.hit
    rw [← hze] at htυ
    rw [N9_8.realPt_injective htυ]; exact hz
  have hsub : ∀ T ≤ (-1 : ℝ), up '' (inn y '' insert pole (realPt '' Iic T)) ⊆ (y.map up).run '' Icc 0 1 := by
    intro T hT
    show _ ⊆ (y.map up).trace
    rw [trace_map_up]
    exact image_mono ((image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 hT)))).trans hr1)
  obtain ⟨s, hs, hse⟩ := hsub t ht.2 ⟨_, ⟨realPt t, Or.inr ⟨t, mem_Iic.2 le_rfl, rfl⟩, rfl⟩, rfl⟩
  have hτ : (y.map up).run τ = (up ∘ inn y) (realPt tυ) := by
    rw [← hD.join.meet, hD.meet, htυ]
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hD.join.t.1.le, hD.join.t.2.le⟩
  have hsτ : τ ≤ s := by
    by_contra hn
    have hlt := not_le.1 hn
    have hseg := N6_4Fin.arc_sub hY ((hr2 tυ).image up cont_up.continuousOn) (hsub tυ htυ1.le)
      (s := 0) (t := τ) ⟨le_rfl, zero_le_one⟩ hτI ⟨_, ⟨pole, Or.inl rfl, rfl⟩, by
        rw [hI.end h.y1]
        show _ = (y.map up).start
        rw [N6_3Fin.map_start_of cont_up, show y.start = pt 0 from h.gy.2.1]⟩
      ⟨_, ⟨realPt tυ, Or.inr ⟨tυ, mem_Iic.2 le_rfl, rfl⟩, rfl⟩, hτ.symm⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hze⟩ := hseg ⟨s, ⟨hs.1, hlt.le⟩, rfl⟩
    have hzc : z ∈ closure half := by
      rcases hz with rfl | ⟨r, -, rfl⟩
      · exact pole_mem
      · exact N9_8.realPt_mem_closure_half r
    have e1 : z = realPt t := hI.pinj hzc (N9_8.realPt_mem_closure_half t) (hze.trans hse)
    rcases hz with rfl | ⟨r, hr, rfl⟩
    · exact OnePoint.coe_ne_infty _ e1.symm
    · have e2 := N9_8.realPt_injective e1
      have e3 : t = tυ := le_antisymm (e2 ▸ hr) ht.1
      exact hlt.ne (hY hs hτI (hse.trans ((congrArg (fun r => up (inn y (realPt r))) e3).trans hτ.symm)))
  have hm : (y.map up).run s ∈ x.run '' Icc σ 1 := by
    rw [hD.join.tail_run]; exact ⟨s, ⟨hsτ, hs.2⟩, rfl⟩
  rw [show (up ∘ inn y) (realPt t) = (y.map up).run s from hse.symm]
  exact image_mono (Icc_subset_Icc hD.join.s.1.le le_rfl) hm

theorem hLc {p : Pocket} {c : Curve} (hp : p.ofChord c) : ContinuousOn p.chart (closure half) :=
  hp.2.2.2.2.1.1.1.2

/-- **The left domain of the first line.** -/
theorem root_charts {y c x : Curve} {a : Arms} (h : Fact x a y c) (hc1 : ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ c.trace)
    (hy : N15_5Fin.Open .left y) (hx : N15_5Fin.Open .left x) :
    ∃ d : ℝ, 0 < d ∧ EqOn ((up ∘ inn y) ∘ inn c) (incomingChart x ∘ dilation d) (closure half) := by
  obtain ⟨υ, σ, τ, hD⟩ := h.data
  have hI := h.inn
  have hIc : Inn c (incident c (-1)) := exists_inn h.gv (hc1 (-1) ⟨le_rfl, by norm_num⟩)
  set p := incident c (-1) with hpdef
  have hp := hIc.spec.1
  have hLx := left_incident hx
  have hLy := left_incident hy
  set q := incident x (-1) with hqdef
  set G := up ∘ inn y with hG
  have hK := isClosed_closure (s := half) |>.isCompact
  obtain ⟨s1, s2, s3⟩ := hI.strip h.y1
  have hnp : pole ∉ G '' half := fun hh => not_pole_half (s2 hh).1
  obtain ⟨pe, ps⟩ := hIc.plain
  have hVh : onSphere p.dom ⊆ half := (N6_6Region.dom_in hp).trans sdiff_subset
  have hS := N17_2Comp.stripChart_comp hnp s1 ps hVh
  have hlast := hIc.last_le hD.cut
  have hxsplit : x.trace = x.run '' Icc 0 σ ∪ x.run '' Icc σ 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc hD.join.s.1.le hD.join.s.2.le]; rfl
  -- the image of the pocket of `c` misses the first line
  have hin : G '' onSphere p.dom ⊆ half \ x.trace := by
    rintro _ ⟨z, hz, rfl⟩
    have hzh := hVh hz
    refine ⟨(s2 ⟨z, hzh, rfl⟩).1, fun hm => ?_⟩
    rw [hxsplit, hD.head, hD.join.tail_run] at hm
    rcases hm with ⟨w, ⟨u, hu, rfl⟩, he⟩ | ⟨u, hu, he⟩
    · have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hD.cut.mem.2.le⟩
      have := hI.pinj (h.gv.2.2.2 ⟨u, huI, rfl⟩) (subset_closure hzh) he
      exact (N6_6Region.dom_in hp hz).2 (this ▸ ⟨u, huI, rfl⟩)
    · exact (s2 ⟨z, hzh, rfl⟩).2 ⟨u, ⟨hD.join.t.1.le.trans hu.1, hu.2⟩, he⟩
  -- it is relatively closed off the first line
  have hcl : closure (G '' onSphere p.dom) ∩ (half \ x.trace) ⊆ G '' onSphere p.dom := by
    rintro w ⟨hw, hwh, hwx⟩
    have hcK : IsCompact (G '' closure (onSphere p.dom)) :=
      isClosed_closure.isCompact.image_of_continuousOn (hI.pcont.mono (closure_mono hVh))
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono subset_closure) hcK.isClosed hw
    rcases N6_6Region.closed_cases hp hz with h1 | h1 | ⟨u, hu, rfl⟩
    · exact ⟨z, h1, rfl⟩
    · exfalso
      obtain ⟨t, ht, hte⟩ := hp.2.2.2.2.2.1 h1
      have ht0 : t < 0 := by
        have h2 : 0 < p.side.sign * t := ht
        rw [hIc.sign] at h2; linarith
      rcases lt_or_ge (-1) t with h3 | h3
      · -- between the seeds the image is real
        obtain ⟨u, -, hu⟩ := inn_real hI h3
        rw [← hte] at hwh
        exact (N4_5B.realPt_mem_frontier u).2 (show realPt u ∈ half from hu ▸ hwh)
      · obtain ⟨tυ, htυ, hυe⟩ := hD.cut.hit
        refine hwx ?_
        rw [← hte]
        refine bank_tail h hD hυe ⟨?_, h3⟩
        -- the base ends before the visit
        by_contra hn
        have hυI : υ ∈ I := ⟨hD.cut.mem.1.le, hD.cut.mem.2.le⟩
        have htυ' : tυ < -1 := htυ
        have hcon : υ ∈ N5_3Fin.contacts .left c := ⟨hυI, by
          show c.run υ ∈ N5_3Fin.shore .left
          rw [← hυe]
          exact subset_closure ⟨tυ, by show 0 < (-1 : ℝ) * tυ; linarith, rfl⟩⟩
        have h4 : heightOf z ∈ heightOf '' p.base := ⟨z, h1, rfl⟩
        rw [N5_3Fin.height_base h.gv hp hIc.side] at h4
        have h5 : heightOf (c.run p.last) ≤ heightOf (c.run υ) :=
          (N5_3Fin.contact_order h.gv).monotoneOn (N5_3Fin.left_contacts hp hIc.side).2 hcon hlast
        have h6 : heightOf (realPt tυ) < heightOf (realPt t) := N5_3Fin.height_abs (by
          rw [abs_of_neg ht0, abs_of_neg (by linarith)]; linarith [not_le.1 hn])
        rw [hte, hυe] at h6
        linarith [h4.2]
    · exfalso
      refine hwx ?_
      have h1 : G (c.run u) ∈ x.run '' Icc 0 σ := by
        rw [hD.head]
        exact ⟨_, ⟨u, ⟨hp.1.trans hu.1, hu.2.trans hlast⟩, rfl⟩, rfl⟩
      exact image_mono (Icc_subset_Icc le_rfl hD.join.s.2.le) h1
  -- a common real boundary point
  have hray : ∀ {u : ℝ}, u < 0 → u ∈ p.side.ray := fun {u} hu => by
    show 0 < p.side.sign * u
    rw [hIc.sign]; linarith
  have hb := N5_3Fin.coord_base hp (hray (show (-1/2 : ℝ) < 0 by norm_num))
  have hm := N5_3Fin.atReal_mono hp (hray (show (-1 : ℝ) < 0 by norm_num))
    (hray (show (-1/2 : ℝ) < 0 by norm_num)) (show (-1 : ℝ) < -1/2 by norm_num)
  have hm1 : p.atReal (-1) = -1 := by
    have h4 := hIc.spec.2.2.1
    rw [hIc.sign] at h4
    exact N9_8.realPt_injective ((N5_3Fin.coord_base hp (hray (by norm_num))).1.symm.trans h4)
  rw [hm1] at hm
  set u := p.atReal (-1/2) with hu
  have hu0 : u < 0 := by
    have : 0 < p.side.sign * u := hb.2.2
    rw [hIc.sign] at this; linarith
  have hGu : ∃ s < 0, G (realPt u) = realPt s := by
    have hn : -(u + 1)⁻¹ < -1 := by
      have : 1 < (u + 1)⁻¹ := (one_lt_inv₀ (by linarith)).2 (by linarith)
      linarith
    have hr : ∀ {t : ℝ}, t < 0 → t ∈ (incident y (-1)).side.ray := fun {t} ht => by
      show 0 < (incident y (-1)).side.sign * t
      rw [hI.sign]; linarith
    have h1 := N5_3Fin.coord_base hI.spec.1 (hr (show -(u + 1)⁻¹ < 0 by linarith))
    have h2 := N5_3Fin.atReal_mono hI.spec.1 (hr (show -(u + 1)⁻¹ < 0 by linarith))
      (hr (show (-1 : ℝ) < 0 by norm_num)) hn
    have h3 : (incident y (-1)).atReal (-1) = -1 := by
      have h4 := hI.spec.2.2.1
      rw [hI.sign] at h4
      exact N9_8.realPt_injective ((N5_3Fin.coord_base hI.spec.1 (hr (by norm_num))).1.symm.trans h4)
    rw [h3] at h2
    refine ⟨(incident y (-1)).atReal (-(u + 1)⁻¹) + 1, by linarith, ?_⟩
    show up (inn y (realPt u)) = _
    rw [hI.eq]
    show up ((incident y (-1)).chart (turn (realPt u))) = _
    rw [turn_real (by linarith), h1.1, up_real]
  obtain ⟨s, hs, hse⟩ := hGu
  have hsx : realPt s ∉ x.trace := hLx.off s hs
  have hcE : realPt s ∈ closure (G '' onSphere p.dom) := by
    have h1 : realPt u ∈ closure (onSphere p.dom) := by
      rw [← hb.1, ← N9_8.image_half hp]
      exact (hLc hp).image_closure ⟨_, N9_8.realPt_mem_closure_half _, rfl⟩
    rw [← hse]
    exact (hI.pcont.mono (closure_mono hVh)).image_closure ⟨_, h1, rfl⟩
  have hcD : realPt s ∈ closure (onSphere q.dom) := by
    obtain ⟨t, -, ht⟩ := hLx.onto s hs
    rw [← ht, ← N9_8.image_half hLx.pocket]
    exact hLx.cont.image_closure ⟨_, N9_8.realPt_mem_closure_half _, rfl⟩
  have hdom := region_at (N9_8.isClosed_trace x) hS.1.1.1.2.1 (N6_6Region.dom_region hLx.pocket) hin
    (N6_6Region.dom_in hLx.pocket) hcl (N6_6Region.dom_closed hLx.pocket) hsx hcE hcD
  have hX := DefectA03.stripChart_exchange hLx.pocket.2.2.2.2.1
  have e0 : G (inn c (pt 0)) = x.run q.last := by
    rw [hIc.zero]
    show up (inn y (realPt (-1))) = _
    rw [hI.eq]
    show up ((incident y (-1)).chart (turn (realPt (-1)))) = _
    rw [turn_mark, hLy.pole, ← N5_3Fin.chart_pole hLx.pocket, hLx.pole, up_pole]
  have e1 : G (inn c pole) = x.run q.first := by
    rw [hIc.end hc1, show G (pt 0) = pt 0 from hI.pzero, ← N5_3Fin.chart_zero hLx.pocket, hLx.zero]
  have hS : StripChart ((up ∘ inn y) ∘ inn c) (onSphere q.dom) (x.run q.last) (x.run q.first) :=
    e0 ▸ e1 ▸ hdom ▸ hS
  exact stripChart_unique (fun hh => not_pole_half (N6_6Region.dom_in hLx.pocket hh).1) hS hX

end IGBlueprint.Lib.N15_8Fin
