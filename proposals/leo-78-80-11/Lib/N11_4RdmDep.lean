import IGBlueprint.Lib.N11_4PokRed
import IGBlueprint.Lib.N59_1FinLeg
import IGBlueprint.Lib.S2_WallChangeA

/-!
# Node 11.4: the redrawn chord stays in its region, and its departures

* `open_trace`: almost every redrawn chord between two usable shields has its open trace in the region of the redrawn
  data. This is the hypothesis which `read_up_redraw` leaves open. Both walls are required (`p.one = none`).
* `departed`: after almost every departure the domain is that of a stage of the word, read by the chart of the
  redrawn chord, and the path of the stage is a simple path from `0` into the half plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Rdm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.StrongMarkov
open IGBlueprint.R11w.Redrawn IGBlueprint.Lib.N11_4Pok

/-- Almost every redrawn chord is a simple chord with its open trace in the region. -/
theorem redraw_inner {k : ℝ} (hk : ordinary k) {p : Profile} (h1 : p.one = none) {S : Shields} (hS : usable S) :
    ∀ᵐ c ∂(redrawData k p S).law k, IGBlueprint.Lib.N11_4Pok.Inner c ∧ c.finish = pole ∧
      c.openTrace ⊆ (redrawData k p S).region := by
  have hrw : ∀ s, p.redrawWeight k s = avoid k := fun s => ite_eq_left (Or.inl h1)
  have B := btw_of_usable hS
  have Fi := Fine.of_emb B.emb B.zero
  have e : (redrawData k p S).law k = (adjLaw k (avoid k) (avoid k)).map fun c => c.map (betweenChart S.1 S.2) := by
    unfold redrawData
    rw [hrw, hrw]
    rfl
  rw [e]
  have hmid := N9_4Fin.adj_mid hk
  have : IsProbabilityMeasure (adjLaw k (avoid k) (avoid k)) := N9_4Fin.adj_prob hk
  have hfm : AEMeasurable (fun c : Curve => c.map (betweenChart S.1 S.2)) (adjLaw k (avoid k) (avoid k)) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact Fi.cont (hmid.mono fun c hc => hc.1.2.2)
  refine AeFactor.ae_map_of_aemeasurable hfm ?_
  filter_upwards [hmid] with c hc
  obtain ⟨h1, h2, h3, -, h5⟩ := Fi.path hc
  exact ⟨⟨h1, h2.trans B.zero, h5.trans B.emb.up.image_subset⟩, h3.trans B.emb.inf, h5⟩

/-- **The redrawn chord stays in the region of the redrawn data.** -/
theorem open_trace {k : ℝ} (hk : ordinary k) {p : Profile} (h1 : p.one = none) {S : Shields} (hS : usable S) :
    ∀ᵐ x ∂p.redraw k S, x.openTrace ⊆ (redrawData k p S).region := by
  rw [← redrawData_law]
  exact (redraw_inner hk h1 hS).mono fun c hc => hc.2.2

theorem zero_mem : (pt 0 : Sph) ∈ closure half := by
  have := N9_8.realPt_mem_closure_half 0
  simpa [realPt] using this

/-- The domain after the departure `u`, as the domain of a stage. -/
def Departed (J₀ : Junction) (d₀ : ChordData) (D₀ : ℝ) (u : Curve) (d : ChordData) : Prop :=
  (box₀ J₀).front u ∧ d.good ∧ d.launch = (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish ∧ d.goal = pole ∧
  (∀ (N : ℕ) (B : ℝ), d₀.bounded N B → d.bounded N B) ∧
  ∃ (c : Stage) (t : ℝ≥0), c ∈ GoodSt ∧ c ∈ wordM d₀.w ∧ 0 < t ∧ Stub (c.segment t) ∧
    d = ⟨c.reword d₀.w t, d₀.f ∘ segChart (c.segment t)⟩ ∧
    (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace = d₀.f '' (c.segment t).trace ∧
    (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish = d₀.f (c.segment t).finish

/-- A path whose image is a simple path from `0` in the image of the half plane. -/
theorem stub_of_map {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    (h0 : f (pt 0) = pt 0) {y u : Curve} (hy : y.trace ⊆ closure half) (e : y.map f = u) (hu : u.Simple)
    (hs : u.start = pt 0) (ht : u.trace ⊆ {pt 0} ∪ f '' half) : Stub y := by
  have hc : ContinuousOn f y.trace := hf.mono hy
  have m0 : y.start ∈ y.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have m1 : y.finish ∈ y.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have e0 : f y.start = u.start := by rw [← e, N62_6Fin.start_map' hc]
  have e1 : f y.finish = u.finish := by rw [← e, N62_6Fin.finish_map' hc]
  have st : y.start = pt 0 := hi (hy m0) zero_mem (by rw [e0, hs, h0])
  have sim : y.Simple := by
    refine N59_1Fin.simple_of_map hc (hi.mono hy) (by rw [e]; exact hu) fun h => ?_
    have h2 : u.run 0 = u.run 1 := e0.symm.trans ((congrArg f (h m0 m1)).trans e1)
    exact zero_ne_one (hu ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h2)
  refine ⟨sim, st, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have mr : y.run r ∈ y.trace := ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩
  have hfr : f (y.run r) ∈ u.trace := by
    rw [← e, N62_6Fin.trace_map' hc]
    exact mem_image_of_mem f mr
  rcases ht hfr with h | ⟨q, hq, h⟩
  · have h2 : y.run r = y.run 0 := (hi (hy mr) zero_mem ((mem_singleton_iff.1 h).trans h0.symm)).trans st.symm
    exact absurd (sim ⟨hr.1.le, hr.2⟩ ⟨le_rfl, zero_le_one⟩ h2) hr.1.ne'
  · rw [← hi (subset_closure hq) (hy mr) h]
    exact hq

/-- **Almost every departure of the redrawn chord.** -/
theorem departed {k : ℝ} (hk : ordinary k) {d₀ : ChordData} (good : d₀.good) (hleg : d₀.w.legal)
    (hl : d₀.launch = pt 0) (hg : d₀.goal = pole) (hinj : InjOn d₀.f (closure half))
    (hin : ∀ᵐ c ∂d₀.law k, IGBlueprint.Lib.N11_4Pok.Inner c ∧ c.finish = pole ∧ c.openTrace ⊆ d₀.region)
    {J₀ : Junction} (ok₀ : J₀.OK) (D₀ : ℝ) :
    ∀ᵐ u ∂fr k J₀ d₀ D₀, Departed J₀ d₀ D₀ u (sd k J₀ d₀ D₀ u) := by
  set dd : ChordData := dz J₀ d₀ D₀ with hdd
  set F : BoxData := box₀ J₀ with hF
  set δ : SphereMap := dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) with hδ
  have hδc : Continuous δ := cont_zoom _ _
  have hδi : Function.Injective δ := inj_zoom _ _
  have hδ0 : δ (pt 0) = pt 0 := by
    show pt (((Real.exp (-(J₀.e.sign * h₀ J₀ D₀)) : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  have hV : N11_4R.boxValid F J₀.N J₀.H := (ok₀.models.midBox J₀.i).valid
  have hEb : F.box.valid := hV.1
  have dgood : dd.good := good_zoom good _ _
  have hlaunch : dd.launch = pt 0 := by
    show δ d₀.launch = pt 0
    rw [hl, hδ0]
  have hgoal : dd.goal = pole := by
    show δ d₀.goal = pole
    rw [hg]
    rfl
  have hreg : dd.region = δ '' d₀.region := by
    show (δ ∘ d₀.f) '' half = _
    exact image_comp _ _ _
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
  have mS : MeasurableSet F.startEvent := hArcs.meas.preimage mW
  have hac : fr k J₀ d₀ D₀ ≪ ((dd.law k).restrict
      {c | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c}).map (fun c => c.through F.box.w) := by
    refine Measure.absolutelyContinuous_of_le (Measure.map_mono ?_ mW)
    refine Measure.restrict_mono_ae ?_
    filter_upwards [N11_3Fin.ae_ends hk dgood (show dd.w.legal from hleg)] with c hc hs
    have hf : (F.box.toW c).finish ∈ F.box.w := hs.2.1
    refine ⟨hf, fun he => ?_⟩
    rw [show F.box.toW c = c from he, hc.2] at hf
    exact hgw hf
  have hfront : ∀ᵐ u ∂fr k J₀ d₀ D₀, F.front u :=
    (ae_map_iff mW.aemeasurable hArcs.meas).2 ((ae_restrict_mem mS).mono fun c hc => hc)
  have hstub : ∀ᵐ u ∂fr k J₀ d₀ D₀, Stub u ∧ u.trace ⊆ {pt 0} ∪ dd.region := by
    have : IsProbabilityMeasure (dd.law k) := N11_3Fin.law_prob hk dgood
    have hin' : ∀ᵐ c ∂dd.law k, IGBlueprint.Lib.N11_4Pok.Inner c ∧ c.trace ⊆ {pt 0} ∪ {pole} ∪ dd.region := by
      rw [show dd.law k = (d₀.law k).map (zoomEnd J₀.e (h₀ J₀ D₀)) from zoom_law' hk good _ _]
      refine (zoomEquiv J₀.e (h₀ J₀ D₀)).measurableEmbedding.ae_map_iff.2 ?_
      refine hin.mono fun c hc => ⟨inner_zoom hc.1 _ _, ?_⟩
      show (zoomEnd J₀.e (h₀ J₀ D₀) c).trace ⊆ _
      rw [zoom_apply, N62_6Fin.trace_map' hδc.continuousOn]
      rintro _ ⟨q, hq, rfl⟩
      rcases N9_3Fin.trace_split c hq with h | h | h
      · exact Or.inr (hreg ▸ mem_image_of_mem δ (hc.2.2 h))
      · rw [h, hc.1.2.1]
        exact Or.inl (Or.inl hδ0)
      · rw [h, hc.2.1]
        exact Or.inl (Or.inr rfl)
    refine AeFactor.ae_map_of_ae mW ?_
    filter_upwards [ae_restrict_of_ae hin', ae_restrict_mem mS] with c h1 h2
    have hs : Stub (F.box.toW c) := stub_part h1.1 (hZH (show F.front (F.box.toW c) from h2).2.1)
    refine ⟨hs, fun q hq => ?_⟩
    have hqc : q ∈ c.trace := by
      obtain ⟨s, hs, e⟩ := N11_3Fin.through_pre c F.box.w
      have hq' : q ∈ (c.part 0 s).trace := by rw [e]; exact hq
      rw [N15_1.trace_part c le_rfl hs.1 hs.2] at hq'
      obtain ⟨r, hr, rfl⟩ := hq'
      exact ⟨r, ⟨hr.1, hr.2.trans hs.2⟩, rfl⟩
    rcases h1.2 hqc with (h | h) | h
    · exact Or.inl h
    · exfalso
      obtain ⟨r, hr, e⟩ := hq
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0] at e
        have : pt 0 = pole := hs.start.symm.trans (e.trans h)
        exact OnePoint.coe_ne_infty _ this
      · exact N15_1.pole_notMem_half ((e.trans h) ▸ hs.sub ⟨r, ⟨h0, hr.2⟩, rfl⟩)
    · exact Or.inr h
  filter_upwards [hac.ae_le hae, hfront, hstub] with u hu hfu hsu
  obtain ⟨⟨-, ugood, -, -, ulaunch, ugoal, ubd⟩, hst, huy, hyc⟩ := hu
  set y := gateBack k dd F.box.w u with hy
  obtain ⟨c, t, hc, hm, ht, hsw, hys⟩ := hst
  have hz := cont_zoom J₀.e (-(h₀ J₀ D₀))
  have huy' : y.map dd.f = u := by rwa [N14_4.mapOnTrace_apply hyc] at huy
  have hdc : ContinuousOn dd.f (closure half) := dgood.2.1.2
  have hsy : Stub y := stub_of_map hdc (fun a ha b hb h => hinj ha hb (hδi h)) hlaunch hyc huy' hsu.1.simple
    hsu.1.start hsu.2
  have back : ∀ x : Sph, dilation (Real.exp (-(J₀.e.sign * -(h₀ J₀ D₀)))) (δ x) = x := by
    intro x
    rw [hδ, dil_dil, ← Real.exp_add, show -(J₀.e.sign * -(h₀ J₀ D₀)) + -(J₀.e.sign * h₀ J₀ D₀) = 0 by ring,
      Real.exp_zero, dil_one]
  have esd : sd k J₀ d₀ D₀ u = ⟨c.reword d₀.w t, d₀.f ∘ segChart (c.segment t)⟩ := by
    have e1 : (gateData k dd F.box.w u) = ⟨c.reword d₀.w t, δ ∘ d₀.f ∘ segChart (c.segment t)⟩ := by
      show (⟨segWord dd.w y, dd.f ∘ segChart y⟩ : ChordData) = _
      rw [hsw, ← hys]
      rfl
    show zoomData J₀.e (-(h₀ J₀ D₀)) (gateData k dd F.box.w u) = _
    rw [e1]
    show (⟨_, _⟩ : ChordData) = ⟨_, _⟩
    congr 1
    funext x
    exact back _
  refine ⟨hfu, good_zoom ugood _ _, ?_, ?_, fun N B hb => ubd N B hb, c, t, hc, hm, ht, hys ▸ hsy, esd, ?_, ?_⟩
  · rw [zoom_apply, N62_6Fin.finish_map' hz.continuousOn]
    show dilation _ ((gateData k dd F.box.w u).launch) = _
    rw [ulaunch]
  · show dilation _ ((gateData k dd F.box.w u).goal) = _
    rw [ugoal, hgoal]
    rfl
  · rw [zoom_apply, N62_6Fin.trace_map' hz.continuousOn, ← huy', N62_6Fin.trace_map' (hdc.mono hyc), ← hys]
    rw [image_image]
    exact image_congr fun x _ => back _
  · rw [zoom_apply, N62_6Fin.finish_map' hz.continuousOn, ← huy', N62_6Fin.finish_map' (hdc.mono hyc), ← hys]
    exact back _

end IGBlueprint.R11w.Rdm

end
