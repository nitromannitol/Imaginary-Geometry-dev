import IGBlueprint.Lib.N11_4Rdm2DefsA
import IGBlueprint.Lib.N11_4RgdCor
import IGBlueprint.Lib.S2_N11_4MiddleTest
import IGBlueprint.Lib.S2_N11_4ProtectedArr
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N11_4RdjLaw

/-! # Node 11.4: the arcs of a Borel family of middle chords are an analytic set

`arc_iff`: for an admissible chord `m` is an arc if and only if it runs in the region and passes tests which are Borel in the record. `arc_ana`: so, with `RunStep`,
the pairs of a state and an arc are an analytic set. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.Lib.N11_4Rgd

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem meas_same {X : Type} [MeasurableSpace X] {f g : X → Sph} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} :=
  measurableSet_eq_fun hf hg

end

variable {J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {m : Curve}

theorem first_of_read (hF : (J₁.box κ).F.box.valid) (h : midRead J₁ κ (x.record J₀ κ, m) = m) :
    (zoomEnd J₁.e (x.height₁ J₁ κ) m).trace ∩ (J₁.box κ).F.box.v ⊆ {(zoomEnd J₁.e (x.height₁ J₁ κ) m).finish} := by
  set t : ℝ := Real.exp (-(J₁.e.sign * x.height₁ J₁ κ)) with ht
  have hc : Continuous (dilation t) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have h0 : m.through (dilation t ⁻¹' (J₁.box κ).F.box.v) = m := h
  have h1 := N11_4ProtectedStroke.through_first m ((N11_3Fin.v_closed hF).preimage hc)
  rw [h0] at h1
  show (m.map (dilation t)).trace ∩ _ ⊆ {(m.map (dilation t)).finish}
  rw [N62_6Fin.trace_map' hc.continuousOn, N62_6Fin.finish_map' hc.continuousOn]
  rintro _ ⟨⟨q, hq, rfl⟩, hv⟩
  exact congrArg (dilation t) (h1 ⟨hq, hv⟩)

/-- **The arcs by tests which are Borel in the record.** -/
theorem arc_iff (hF : (J₁.box κ).F.box.valid) (hreg : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region)
    (tip : x.d.launch = x.P.finish) :
    x.Arc J₀ J₁ κ m ↔ m.openTrace ⊆ x.d.region ∧ midGood J₀ J₁ κ (x.record J₀ κ) m ∧ midRead J₁ κ (x.record J₀ κ, m) = m ∧ m.start = x.P.finish := by
  constructor
  · intro h
    have h1 := midRead_arc hF h
    have h2 : midGood J₀ J₁ κ (x.record J₀ κ) (midRead J₁ κ (x.record J₀ κ, m)) := midTest_of_arc hF hreg h
    rw [h1] at h2
    exact ⟨h.inside, h2, h1, h.start.trans tip⟩
  · rintro ⟨h1, ⟨g1, -, -, g4, g5, g6, g7, g8, g9⟩, h3, h4⟩
    exact ⟨g1, h4.trans tip.symm, h1, g4, first_of_read hF h3, g5, g6, g7, g9, g8⟩

/-- **The arcs of a Borel family are an analytic set.** -/
theorem arc_ana (hR : RunStep) (hE : MidChord.Ends J₀ J₁) {Q : Type} [MeasurableSpace Q] [StandardBorelSpace Q] {V : Set Q} {x : Q → MidChord}
    (F : ChordFam V fun q => (x q).d) (hr : Measurable fun q => (x q).record J₀ .redraw) (hP : Measurable fun q => (x q).P)
    (hreg : ∀ q ∈ V, IsComp (half \ ((⋃ t, ((x q).c t).trace) ∪ (x q).P.trace)) (x q).d.region)
    (tip : ∀ q ∈ V, (x q).d.launch = (x q).P.finish) :
    Ana {y : Q × Curve | y.1 ∈ V ∧ (x y.1).Arc J₀ J₁ .redraw y.2} := by
  have hF : (J₁.box .redraw).F.box.valid := (N11_4Rdj.box_ok hE.ok₁).1
  have mz : Measurable fun y : Q × Curve => (x y.1).record J₀ .redraw := hr.comp measurable_fst
  have m1 := measurableSet_midGood hE.ok₀ hE.ok₁ (κ := .redraw) trivial trivial mz measurable_snd
  have m2 : MeasurableSet {y : Q × Curve | midRead J₁ .redraw ((x y.1).record J₀ .redraw, y.2) = y.2} :=
    measurableSet_eq_fun ((measurable_midRead J₁ .redraw hF).comp (mz.prodMk measurable_snd)) measurable_snd
  have m3 : MeasurableSet {y : Q × Curve | y.2.start = (x y.1).P.finish} :=
    meas_same (N1_1.measurable_start.comp measurable_snd) (N1_1.measurable_finish.comp (hP.comp measurable_fst))
  refine (congrArg Ana (Set.ext fun y => ?_)).mp ((hR Q V _ F).inter ((m1.inter (m2.inter m3)).ana))
  constructor
  · rintro ⟨⟨hv, h1⟩, h2, h3, h4⟩
    exact ⟨hv, (arc_iff hF (hreg _ hv) (tip _ hv)).2 ⟨h1, h2, h3, h4⟩⟩
  · rintro ⟨hv, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (arc_iff hF (hreg _ hv) (tip _ hv)).1 h
    exact ⟨⟨hv, h1⟩, h2, h3, h4⟩

theorem stub_iff {y : Curve} : N13_1Fin.Stub y ↔ y.Simple ∧ y.start = pt 0 ∧ y.openTrace ⊆ half ∧ y.finish ∈ half := by
  constructor
  · intro h
    exact ⟨h.simple, h.start, fun q ⟨r, hr, e⟩ => h.sub ⟨r, ⟨hr.1, hr.2.le⟩, e⟩, h.sub ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    rcases hr.2.eq_or_lt with h | h
    · rw [h]; exact h4
    · exact h3 ⟨r, ⟨hr.1, h⟩, rfl⟩

theorem meas_stub : MeasurableSet {y : Curve | N13_1Fin.Stub y} := by
  have hh : IsOpen half := N1_1.isOpen_half
  refine (congrArg MeasurableSet (Set.ext fun y => stub_iff)).mpr ?_
  exact N15_6P.measurableSet_simple.inter ((meas_same N1_1.measurable_start measurable_const).inter
    ((measurableSet_openSubset hh).inter (N1_1.measurable_finish hh.measurableSet)))

end IGBlueprint.Lib.N11_4Rdm2
