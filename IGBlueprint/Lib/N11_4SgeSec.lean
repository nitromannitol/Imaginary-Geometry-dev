import IGBlueprint.Lib.N11_4SgeBes

/-!
# Node 11.4, `EnvStep`: the law of the second walk

`second_law`: for almost every first walk `y` the pair `(x, y)` is good, and the conditional law of the second walk is the law of one arc
along the turned remaining wall, under the chart `thr s x a`, `a = back s (x, y)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sge

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N7_4
open IGBlueprint.Lib.N11_4Strokes (upLaw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

variable {k : ℝ} {s : Side} {u : Wall} {x a y c : Curve}

/-- The picture beside `x`. -/
def pic (s : Side) (x c : Curve) : Curve := N42_1RecordOperations.mapCurve (wallChart s x) c

theorem meas_pic (s : Side) (x : Curve) : Measurable (pic s x) := by
  have h := measurable_curry_comp (f := N42_1RecordOperations.mapCurve) (g := fun _ : Curve => wallChart s x) (h := fun c : Curve => c)
    N42_1RecordOperations.measurable_mapCurve measurable_const measurable_id
  exact h

theorem pic_eq (hx : FreeChord s x) (hc : c.trace ⊆ closure half) : pic s x c = c.map (incident x s.sign).chart := mapCurve_free hx.1 hx.2.1 hx.2.2 hc

theorem turnC_eq (ha : FreeChord s.opp a) (hc : c.trace ⊆ closure half) : turnC s a c = (c.map exchange).map (incident a s.opp.sign).chart := by
  unfold turnC
  exact mapCurve_free ha.1 ha.2.1 ha.2.2 (trace_map_exchange hc)

theorem pic_turn (hx : FreeChord s x) (ha : FreeChord s.opp a) (hc : c.trace ⊆ closure half) : pic s x (turnC s a c) = c.map (thr s x a) := by
  have ca := continuousOn_incident_free ha.1 ha.2.1 ha.2.2
  have cx := continuousOn_incident_free hx.1 hx.2.1 hx.2.2
  have ce : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have h1 : turnC s a c = c.map ((incident a s.opp.sign).chart ∘ exchange) := by
    rw [turnC_eq ha hc, N17_2Chart.map_map K_cpt K_cpt hc ce ex_maps ca]
  have hm : MapsTo ((incident a s.opp.sign).chart ∘ exchange) (closure half) (closure half) := (chart_maps ha).comp ex_maps
  have h2 : (turnC s a c).trace ⊆ closure half := by
    rw [h1, N4_1.trace_map_compact K_cpt hc (ca.comp ce ex_maps)]
    rintro _ ⟨z, hz, rfl⟩; exact hm (hc hz)
  rw [pic_eq hx h2, h1, N17_2Chart.map_map K_cpt K_cpt hc (ca.comp ce ex_maps) hm cx]
  rfl

attribute [local irreducible] turnC upC remF pic

/-- The conditional law of the second walk. -/
def besK (k : ℝ) (hk : 0 < k) (s : Side) (u : Wall) (x y : Curve) : Measure Curve := (secK k hk s (inp s u (x, y))).map (pic s x)

theorem meas_besK (hk : 0 < k) (s : Side) (S : Sampler sampleStage) (u : Wall) (x : Curve) : Measurable (besK k hk s u x) := by
  have h1 : Measurable fun y : Curve => (x, y) := measurable_prodMk_left
  have h2 : Measurable fun y : Curve => inp s u (x, y) := (meas_inp s u).comp h1
  have h3 : Measurable fun y : Curve => secK k hk s (inp s u (x, y)) := (meas_secK hk s S).comp h2
  exact (Measure.measurable_map _ (meas_pic s x)).comp h3

/-- At a good pair the law is the picture of one pass. -/
theorem besK_eq (hk : ordinary k) (hx : FreeChord s x) (hG : (x, y) ∈ GoodB s u) :
    besK k hk.1 s u x y = (upLaw k s.opp (remF s (inp s u (x, y)))).map fun c => c.map (thr s x (back s (x, y))) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := hG
  have S : Sampler sampleStage := (h73 hk s _ h2.1).1
  have hv : (remF s (inp s u (x, y))).valid := by unfold remF; rw [flipCode_eq h2.1]; exact Wall.valid_flip h2.1
  unfold besK secK
  rw [Measure.map_map (meas_pic s x) (meas_turnC' s _)]
  have e : upLaw k s.opp (remF s (inp s u (x, y))) = upC k hk.1 s.opp (remF s (inp s u (x, y))) := (upC_eq hk hv).symm
  rw [e]
  refine Measure.map_congr ((upC_chord hk hv).mono fun c hc => ?_)
  exact pic_turn hx h1 hc.1.2.2

theorem inp_eq (hu : u.valid) (hx : FreeChord s x) (h1 : halfChord a) (h2 : a.Simple) :
    inp s u (x, a.map (incident x s.sign).chart) = (u.inSide (incident x s.sign), a) := by
  unfold inp
  rw [back_map hx h1 h2]
  exact Prod.ext (inSideCode_eq hu hx.1 hx.2.1 hx.2.2) rfl

/-- The arc of a good pass gives a good pair. -/
theorem good_pass (hu : u.valid) (hx : FreeChord s x) {h : HField} (g : (upPass k s (u.inSide (incident x s.sign)) h).good) :
    (x, (upPass k s (u.inSide (incident x s.sign)) h).arc.map (incident x s.sign).chart) ∈ GoodB s u := by
  obtain ⟨g1, g2⟩ := good_arc g
  have e := inp_eq (u := u) hu hx g1.2.1 g1.1
  have e' : back s (x, (upPass k s (u.inSide (incident x s.sign)) h).arc.map (incident x s.sign).chart) = _ := congrArg Prod.snd e
  refine ⟨?_, ?_⟩
  · rw [e]; refine ⟨g1, ?_⟩
    rw [remCode_eq_physRemaining g1.1 g1.2.1 g1.2.2 g2]; exact g2
  · show N42_1RecordOperations.mapCurve (wallChart s x) (back s _) = _
    rw [e']; exact mapCurve_free hx.1 hx.2.1 hx.2.2 g1.2.1.2.2

theorem given_beside (hk : ordinary k) (hu : u.valid) (hx : FreeChord s x) :
    Given (bufferedWalks k s u x) Prod.fst Prod.snd (besK k hk.1 s u x) := by
  have hv := inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
  obtain ⟨haem, hbuf⟩ := bufferedWalks_eq_map hk hu (h73 hk) hx.1 hx.2.1 hx.2.2
  obtain ⟨S, hP, hgood, -⟩ := h73 hk s _ hv
  have := hP
  have mB := meas_besK hk.1 s S u x
  have mP : Measurable fun q : Curve × Curve => pic s x q.2 := (meas_pic s x).comp measurable_snd
  have h0 : ∀ᵐ h ∂(passWord k s (u.inSide (incident x s.sign))).field k,
      (secK k hk.1 s (u.inSide (incident x s.sign), (upPass k s (u.inSide (incident x s.sign)) h).arc)).map (pic s x) =
        besK k hk.1 s u x (pic s x (upPass k s (u.inSide (incident x s.sign)) h).arc) := by
    filter_upwards [hgood] with h hg
    unfold besK
    rw [pic_eq hx hg.1.2.1.2.2, inp_eq hu hx hg.1.2.1 hg.1.2.2.1]
  have h1 := given_transport (given_direct hk hv) (Ψ := fun q : Curve × Curve => pic s x q.2) mP (g := pic s x) (meas_pic s x) mB
    (fun y => by have := prob_secK hk.1 s S (inp s u (x, y)); exact prob_map (meas_pic s x)) h0
  have h2 : Given ((passWord k s (u.inSide (incident x s.sign))).field k)
      (fun h => (upPass k s (u.inSide (incident x s.sign)) h).arc.map (incident x s.sign).chart)
      (fun h => (upPass k s (u.inSide (incident x s.sign)) h).downArc.map (incident x s.sign).chart) (besK k hk.1 s u x) :=
    RMk.given_congr h1 (hgood.mono fun h hg => pic_eq hx hg.1.2.1.2.2)
      (hgood.mono fun h hg => pic_eq hx (trace_map_retained hg.1 hg.2.1.2.1.2.2))
  rw [hbuf]
  exact given_map_aem haem measurable_fst measurable_snd mB h2

/-- **The law of the second walk.** -/
theorem second_law (hk : ordinary k) (hu : u.valid) (hx : FreeChord s x) [IsFiniteMeasure (bufferedWalks k s u x)] :
    ∀ᵐ y ∂(bufferedWalks k s u x).map Prod.fst, (x, y) ∈ GoodB s u ∧
      (bufferedWalks k s u x).condKernel y = (upLaw k s.opp (remF s (inp s u (x, y)))).map fun c => c.map (thr s x (back s (x, y))) := by
  have hv := inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
  obtain ⟨haem, hbuf⟩ := bufferedWalks_eq_map hk hu (h73 hk) hx.1 hx.2.1 hx.2.2
  obtain ⟨S, hP, hgood, -⟩ := h73 hk s _ hv
  have := hP
  have hp : IsProbabilityMeasure (bufferedWalks k s u x) := by rw [hbuf]; exact (Measure.isProbabilityMeasure_map_iff haem).2 hP
  have mG : MeasurableSet {y : Curve | (x, y) ∈ GoodB s u} := measurable_prodMk_left (meas_GoodB s u)
  have hG : ∀ᵐ y ∂(bufferedWalks k s u x).map Prod.fst, (x, y) ∈ GoodB s u := by
    refine (ae_map_iff measurable_fst.aemeasurable mG).2 ?_
    rw [hbuf]
    refine (ae_map_iff haem (measurable_fst mG)).2 ?_
    exact hgood.mono fun h hg => good_pass hu hx hg.1
  obtain ⟨κ, hκ, e, h3⟩ := N1_1.map_pair_eq_compProd (given_beside hk hu hx)
  have h4 : (bufferedWalks k s u x).map (fun W : Curve × Curve => (W.1, W.2)) = bufferedWalks k s u x := Measure.map_id
  rw [h4] at h3
  have h5 := eq_condKernel_of_measure_eq_compProd (ρ := bufferedWalks k s u x) κ h3
  filter_upwards [hG, e, h5] with y h6 h7 h8
  exact ⟨h6, by rw [← h8, h7, besK_eq hk hx h6]⟩

end IGBlueprint.Lib.N11_4Sge
