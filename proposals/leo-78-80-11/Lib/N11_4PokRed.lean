import IGBlueprint.Lib.N11_4PokSlit
import IGBlueprint.Lib.S2_N11_4ProtectedMid
import IGBlueprint.Lib.N9_4FinCnjB
import IGBlueprint.Lib.N13_1FinXi
import IGBlueprint.Lib.N13_1FinFrame
import IGBlueprint.Lib.N27_4ClearTransfer
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N11_3FinRes

/-!
# Node 11.4, `pastOk`: almost every departure of a simple chord

`departure`: let `d₀` be a good legal chord from `0` to infinity whose law charges only simple curves with interior in
the half plane.  For almost every departure `u` the path is accepted at the box, it is a simple path from `0` into the
half plane, and the domain after it starts at its end and does not meet it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Pok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N11_3Fin

/-- What is asked of almost every curve of the chord. -/
def Inner (c : Curve) : Prop := c.Simple ∧ c.start = pt 0 ∧ c.openTrace ⊆ half

/-- The first part of such a curve up to a closed set of the half plane. -/
theorem stub_part {c : Curve} (hc : Inner c) {Z : Set Sph} (hf : (c.through Z).finish ∈ half) : Stub (c.through Z) := by
  obtain ⟨s, hs, e⟩ := N11_3Fin.through_pre c Z
  rw [← e] at hf ⊢
  have r1 : (c.part 0 s).finish = c.run s := by
    show (c.part 0 s).run 1 = _
    rw [N17_1Fin.part_run c hs ⟨zero_le_one, le_rfl⟩, mul_one]
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun h0 => ?_
    rw [r1, ← h0, show c.run 0 = pt 0 from hc.2.1] at hf
    exact N15_1.pt_notMem_half (z := 0) rfl hf
  refine ⟨fun a ha b hb hab => ?_, ?_, ?_⟩
  · rw [N17_1Fin.part_run c hs ha, N17_1Fin.part_run c hs hb] at hab
    exact mul_left_cancel₀ hs0.ne' (hc.1 ⟨mul_nonneg hs.1 ha.1, by nlinarith [hs.1, hs.2, ha.1, ha.2]⟩
      ⟨mul_nonneg hs.1 hb.1, by nlinarith [hs.1, hs.2, hb.1, hb.2]⟩ hab)
  · show (c.part 0 s).run 0 = _
    rw [N17_1Fin.part_run c hs ⟨le_rfl, zero_le_one⟩, mul_zero]
    exact hc.2.1
  · rintro _ ⟨r, hr, rfl⟩
    rw [N17_1Fin.part_run c hs ⟨hr.1.le, hr.2⟩]
    have p0 : 0 < s * r := mul_pos hs0 hr.1
    have p1 : s * r ≤ 1 := by nlinarith [hs.1, hs.2, hr.1, hr.2]
    rcases p1.lt_or_eq with h | h
    · exact hc.2.2 ⟨s * r, ⟨p0, h⟩, rfl⟩
    · have hr1 : r = 1 := by nlinarith [hs.2, hr.2, hr.1]
      rw [hr1, mul_one, ← r1]
      exact hf

theorem stub_zoom {P : Curve} (hP : Stub P) (e : End) (h : ℝ) : Stub (zoomEnd e h P) := by
  have hc := cont_zoom e h
  have hm : MapsTo (dilation (Real.exp (-(e.sign * h)))) half half :=
    (extended_dil (Real.exp_pos _)).1.2.2.1.mapsTo
  refine ⟨simple_zoom e h hP.simple, ?_, ?_⟩
  · rw [zoom_apply, N62_6Fin.start_map' hc.continuousOn, hP.start]
    show pt (((Real.exp (-(e.sign * h)) : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  · intro q hq
    have hs := simple_zoom e h hP.simple
    have ht : q ∈ (zoomEnd e h P).trace := by
      obtain ⟨r, hr, rfl⟩ := hq
      exact ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩
    have hne : q ≠ (zoomEnd e h P).start := by
      obtain ⟨r, hr, rfl⟩ := hq
      intro h0
      exact hr.1.ne' (hs ⟨hr.1.le, hr.2⟩ ⟨le_rfl, zero_le_one⟩ h0)
    rw [zoom_apply, N62_6Fin.trace_map' hc.continuousOn] at ht
    obtain ⟨p, ⟨r, hr, rfl⟩, rfl⟩ := ht
    refine hm (hP.sub ⟨r, ⟨lt_of_le_of_ne hr.1 fun h0 => hne ?_, hr.2⟩, rfl⟩)
    rw [zoom_apply, N62_6Fin.start_map' hc.continuousOn, ← h0]
    rfl

theorem inner_zoom {c : Curve} (hc : Inner c) (e : End) (h : ℝ) : Inner (zoomEnd e h c) := by
  have hd := cont_zoom e h
  have hm : MapsTo (dilation (Real.exp (-(e.sign * h)))) half half :=
    (extended_dil (Real.exp_pos _)).1.2.2.1.mapsTo
  have hs := simple_zoom e h hc.1
  refine ⟨hs, ?_, ?_⟩
  · rw [zoom_apply, N62_6Fin.start_map' hd.continuousOn, hc.2.1]
    show pt (((Real.exp (-(e.sign * h)) : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  · rw [N9_3Fin.openTrace_simple hs]
    rintro q ⟨ht, hq⟩
    rw [zoom_apply, N62_6Fin.trace_map' hd.continuousOn] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    refine hm ?_
    rcases N9_3Fin.trace_split c hp with h1 | h1 | h1
    · exact hc.2.2 h1
    · refine absurd (Or.inl ?_) hq
      rw [zoom_apply, N62_6Fin.start_map' hd.continuousOn, h1]
    · refine absurd (Or.inr ?_) hq
      rw [mem_singleton_iff, zoom_apply, N62_6Fin.finish_map' hd.continuousOn, h1]

/-- The domain after the cut path does not meet the path. -/
theorem region_off {d : ChordData} (hd : d.good) (hgoal : d.goal ∉ half) {y u : Curve} (hy : StageOf d.w y)
    (hyc : y.trace ⊆ closure half) (e : y.map d.f = u) :
    (d.f ∘ segChart y) '' half ⊆ half \ u.trace := by
  obtain ⟨c, t, hc, -, ht, -, rfl⟩ := hy
  obtain ⟨U, hU, hch⟩ := segChart_chord hc ht
  have hUs : U ⊆ half \ (c.segment t).trace := by
    obtain ⟨z, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  rw [image_comp, hch.1.1.2.2.1.image_eq]
  rintro _ ⟨q, hq, rfl⟩
  have hqr : d.f q ∈ d.region := mem_image_of_mem _ (hUs hq).1
  refine ⟨hd.2.2 hqr, fun hu => ?_⟩
  rw [← e, N62_6Fin.trace_map' (hd.2.1.2.mono hyc)] at hu
  obtain ⟨p, hp, hpq⟩ := hu
  by_cases hph : p ∈ half
  · rw [hd.2.1.1.2.2.1.injOn hph (hUs hq).1 hpq] at hp
    exact (hUs hq).2 hp
  · by_cases hpp : p = pole
    · rw [hpp] at hpq
      exact hgoal (by show d.f pole ∈ half; rw [hpq]; exact hd.2.2 hqr)
    · exact boundary_off hd (hyc hp) hph hpp (hpq ▸ hqr)

/-- **Almost every departure of a simple chord.** -/
theorem departure {k : ℝ} (hk : ordinary k) {d₀ : ChordData} (good : d₀.good) (hleg : d₀.w.legal)
    (hl : d₀.launch = pt 0) (hg : d₀.goal = pole) (hin : ∀ᵐ c ∂d₀.law k, Inner c) {J₀ : Junction} (ok₀ : J₀.OK) (D₀ : ℝ) :
    ∀ᵐ u ∂fr k J₀ d₀ D₀, (box₀ J₀).front u ∧ Stub (zoomEnd J₀.e (-(h₀ J₀ D₀)) u) ∧
      (sd k J₀ d₀ D₀ u).launch = (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish ∧
      (sd k J₀ d₀ D₀ u).region ⊆ half \ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace := by
  set dd : ChordData := dz J₀ d₀ D₀ with hdd
  set F : BoxData := box₀ J₀ with hF
  have hV : N11_4R.boxValid F J₀.N J₀.H := (ok₀.models.midBox J₀.i).valid
  have hEb : F.box.valid := hV.1
  have dgood : dd.good := good_zoom good _ _
  have hlaunch : dd.launch = pt 0 := by
    show dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.launch = pt 0
    rw [hl]
    show pt (((Real.exp (-(J₀.e.sign * h₀ J₀ D₀)) : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  have hgoal : dd.goal = pole := by
    show dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.goal = pole
    rw [hg]
    rfl
  have h0w : dd.launch ∉ F.box.w := by
    rw [hlaunch]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hEb.2.2 ⟨z, hz, h⟩)
  have hgw : dd.goal ∉ F.box.w := by
    rw [hgoal]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pole_notMem_half (hEb.2.2 ⟨z, hz, h⟩)
  have hZ : IsClosed F.box.w := N11_3Fin.w_closed hEb
  have hZH : F.box.w ⊆ half := fun q hq => hEb.2.2 (image_mono (sep_subset _ _) hq)
  obtain ⟨L', -, -, hae⟩ := gate_markov_stage k hk dd dgood dgood.1 F.box.w hZ hZH h0w hgw
  have hArcs : N11_3Fin.Arcs F.box.w {c | F.front c} := front_arcsR hV
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hEb
  have hpass : ∀ᵐ c ∂dd.law k, c ∈ F.startEvent → c.through F.box.w ≠ c := by
    filter_upwards [N11_3Fin.ae_ends hk dgood (show dd.w.legal from hleg)] with c hc hs he
    have : (F.box.toW c).finish ∈ F.box.w := hs.2.1
    rw [show F.box.toW c = c from he, hc.2] at this
    exact hgw this
  have hac : fr k J₀ d₀ D₀ ≪ ((dd.law k).restrict
      {c | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c}).map (fun c => c.through F.box.w) := by
    refine Measure.absolutelyContinuous_of_le (Measure.map_mono ?_ mW)
    have hset : (dd.law k).restrict F.startEvent =
        (dd.law k).restrict (F.startEvent ∩ {c | c.through F.box.w ≠ c}) := by
      refine Measure.restrict_congr_set (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hpass] with c hc
      exact ⟨fun hs => ⟨hs, hc hs⟩, fun hs => hs.1⟩
    change (dd.law k).restrict F.startEvent ≤ _
    rw [hset]
    have hsub : F.startEvent ∩ {c : Curve | c.through F.box.w ≠ c} ⊆
        {c : Curve | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c} :=
      fun c hc => ⟨(show F.front (F.box.toW c) from hc.1).2.1, hc.2⟩
    exact Measure.restrict_mono hsub le_rfl
  have hfront : ∀ᵐ u ∂fr k J₀ d₀ D₀, F.front u := by
    refine (ae_map_iff mW.aemeasurable hArcs.meas).2 ?_
    have mS : MeasurableSet F.startEvent := hArcs.meas.preimage mW
    exact (ae_restrict_mem mS).mono fun c hc => hc
  have hstub : ∀ᵐ u ∂fr k J₀ d₀ D₀, Stub u := by
    have : IsProbabilityMeasure (dd.law k) := law_prob hk dgood
    have hin' : ∀ᵐ c ∂dd.law k, Inner c := by
      rw [show dd.law k = (d₀.law k).map (zoomEnd J₀.e (h₀ J₀ D₀)) from zoom_law' hk good _ _]
      refine (zoomEquiv J₀.e (h₀ J₀ D₀)).measurableEmbedding.ae_map_iff.2 ?_
      exact hin.mono fun c hc => inner_zoom hc _ _
    have mS : MeasurableSet F.startEvent := hArcs.meas.preimage mW
    refine AeFactor.ae_map_of_ae mW ?_
    filter_upwards [ae_restrict_of_ae hin', ae_restrict_mem mS] with c h1 h2
    exact stub_part h1 (hZH (show F.front (F.box.toW c) from h2).2.1)
  filter_upwards [hac.ae_le hae, hfront, hstub] with u hu hfu hsu
  obtain ⟨⟨-, -, -, -, ulaunch, -, -⟩, hst, huy, hyc⟩ := hu
  have hz := cont_zoom J₀.e (-(h₀ J₀ D₀))
  refine ⟨hfu, stub_zoom hsu _ _, ?_, ?_⟩
  · rw [zoom_apply, N62_6Fin.finish_map' hz.continuousOn]
    show dilation _ ((gateData k dd F.box.w u).launch) = _
    rw [ulaunch]
  · rw [N14_4.mapOnTrace_apply hyc] at huy
    have h1 := region_off dgood (by rw [hgoal]; exact N15_1.pole_notMem_half) hst hyc huy
    rw [zoom_apply, N62_6Fin.trace_map' hz.continuousOn]
    have e : (sd k J₀ d₀ D₀ u).region = dilation (Real.exp (-(J₀.e.sign * -(h₀ J₀ D₀)))) ''
        ((dd.f ∘ segChart (gateBack k dd F.box.w u)) '' half) :=
      image_comp (dilation (Real.exp (-(J₀.e.sign * -(h₀ J₀ D₀))))) (dd.f ∘ segChart (gateBack k dd F.box.w u)) half
    rw [e]
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨(extended_dil (Real.exp_pos _)).1.2.2.1.mapsTo (h1 hq).1, ?_⟩
    rintro ⟨p, hp, hpq⟩
    exact (h1 hq).2 (inj_zoom _ _ hpq ▸ hp)

/-- The chord between two shields charges only simple curves with interior in the half plane. -/
theorem between_inner {k : ℝ} (hk : ordinary k) {S : Shields} (hS : usable S) :
    ∀ᵐ c ∂(⟨.adjacent (avoid k) (avoid k), betweenChart S.1 S.2⟩ : ChordData).law k, Inner c := by
  have B := btw_of_usable hS
  have Fi := Fine.of_emb B.emb B.zero
  show ∀ᵐ c ∂(adjLaw k (avoid k) (avoid k)).map (fun c => c.map (betweenChart S.1 S.2)), Inner c
  have hmid := N9_4Fin.adj_mid hk
  have : IsProbabilityMeasure (adjLaw k (avoid k) (avoid k)) := by
    have hg : (⟨.adjacent (avoid k) (avoid k), id⟩ : ChordData).w.ready := by
      have : -2 < avoid k := by unfold avoid; linarith [hk.1]
      exact IGBlueprint.Lib.N37_3.adjacent_ready this this
    exact StageLaw.isProbabilityMeasure_chordal hk.1 hg.1
  have hfm : AEMeasurable (fun c : Curve => c.map (betweenChart S.1 S.2)) (adjLaw k (avoid k) (avoid k)) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact Fi.cont (hmid.mono fun c hc => hc.1.2.2)
  refine AeFactor.ae_map_of_aemeasurable hfm ?_
  filter_upwards [hmid] with c hc
  obtain ⟨h1, h2, -, -, h5⟩ := Fi.path hc
  exact ⟨h1, h2.trans B.zero, h5.trans B.emb.up.image_subset⟩

end IGBlueprint.Lib.N11_4Pok

end
