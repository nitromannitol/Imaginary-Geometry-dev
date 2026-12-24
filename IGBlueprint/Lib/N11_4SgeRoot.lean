import IGBlueprint.Lib.N11_4SgeSec
import IGBlueprint.Lib.N11_4SdgDefs

/-!
# Node 11.4: `EnvStep`

For almost every environment `(x, y)` the walk is the picture of one pass; its wall `wV` and its chart `phV` are Borel functions of what is seen
(`x` and `y` are read back from the view).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sge

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4 IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
  IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdp IGBlueprint.Lib.N11_4Sdg IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Strokes (upLaw)
open IGBlueprint.Lib.N3_2 (wallChart measurable_wallChart)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

variable {A : Scheme} {Φ : Strand A} {x y : Curve}

theorem middle_free {x : Curve} (h : Middle x) (s : Side) : FreeChord s x := by
  refine ⟨h.2.1, h.1, disjoint_left.2 fun r hr hs => ?_⟩
  have h1 : realPt r ∈ x.trace := hr
  rw [trace_eq_ends_union_openTrace, h.1.1, h.1.2.1] at h1
  rcases h1 with (h0 | h0) | h0
  · have h2 : r = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0)
    rw [h2] at hs; simp [Side.ray] at hs
  · exact OnePoint.coe_ne_infty _ h0
  · obtain ⟨w, hw, e⟩ := h.2.2 h0
    have h2 : w = (r : ℂ) := OnePoint.coe_injective e
    rw [h2] at hw; exact lt_irrefl _ (show (0 : ℝ) < ((r : ℂ)).im from hw)

/-! ### A chart as a Borel function of the curve and the point -/

/-- The chart beside `x`, constant off the closed half-plane. -/
def evl (s : Side) (q : Curve × Sph) : Sph := if h : q.2 ∈ closure half then wallChart s q.1 ⟨q.2, h⟩ else pole

theorem meas_evl (s : Side) : Measurable (evl s) := by
  have hS : MeasurableSet {q : Curve × Sph | q.2 ∈ closure half} := measurable_snd isClosed_closure.measurableSet
  refine Measurable.dite (s := {q : Curve × Sph | q.2 ∈ closure half}) (f := fun q => wallChart s q.1.1 ⟨q.1.2, q.2⟩) (g := fun _ => pole) ?_ measurable_const hS
  have h1 : Measurable fun q : {q : Curve × Sph | q.2 ∈ closure half} => wallChart s q.1.1 :=
    (measurable_wallChart s).comp (measurable_fst.comp measurable_subtype_coe)
  have h2 : Measurable fun q : {q : Curve × Sph | q.2 ∈ closure half} => (⟨q.1.2, q.2⟩ : N42_1ChartRead.K) :=
    (measurable_snd.comp measurable_subtype_coe).subtype_mk
  exact continuous_eval.measurable.comp (h1.prodMk h2)

theorem evl_eq {s : Side} (hx : FreeChord s x) {p : Sph} (hp : p ∈ closure half) : evl s (x, p) = (incident x s.sign).chart p := by
  unfold evl
  rw [dif_pos hp]; exact wallChart_free hx.1 hx.2.1 hx.2.2 ⟨p, hp⟩

/-! ### The wall and the chart of the walk -/

/-- The arc of the first walk, read from the view. -/
def arV (Φ : Strand A) (v : View) : Curve := back Φ.s (resX v, resY Φ.i v)

def wV (Φ : Strand A) (v : View) : Wall := if Φ.i then inSideCode Φ.s (Φ.u, resX v) else remF Φ.s (inp Φ.s Φ.u (resX v, resY Φ.i v))

def phV (Φ : Strand A) (v : View) : SphereMap := if Φ.i then pch Φ.s (resX v) else thr Φ.s (resX v) (arV Φ v)

def fV (Φ : Strand A) (q : View × Sph) : Sph :=
  if Φ.i then evl Φ.s (resX q.1, q.2) else evl Φ.s (resX q.1, evl Φ.s.opp (arV Φ q.1, exchange q.2))

theorem meas_pair (Φ : Strand A) : Measurable fun v : View => (resX v, resY Φ.i v) := meas_resX.prodMk (meas_resY Φ.i)

theorem meas_arV (Φ : Strand A) : Measurable (arV Φ) := (meas_back Φ.s).comp (meas_pair Φ)

theorem meas_wV (Φ : Strand A) : Measurable (wV Φ) := by
  unfold wV
  split_ifs
  · exact (measurable_inSideCode Φ.s).comp (measurable_const.prodMk meas_resX)
  · exact ((meas_remF Φ.s).comp (meas_inp Φ.s Φ.u)).comp (meas_pair Φ)

theorem meas_fV (Φ : Strand A) : Measurable (fV Φ) := by
  have h1 : Measurable fun q : View × Sph => resX q.1 := meas_resX.comp measurable_fst
  have h2 : Measurable fun q : View × Sph => arV Φ q.1 := (meas_arV Φ).comp measurable_fst
  have h3 : Measurable fun q : View × Sph => exchange q.2 := N17_2Rev.continuous_exchange.measurable.comp measurable_snd
  unfold fV
  split_ifs
  · exact (meas_evl Φ.s).comp (h1.prodMk measurable_snd)
  · exact (meas_evl Φ.s).comp (h1.prodMk ((meas_evl Φ.s.opp).comp (h2.prodMk h3)))

theorem fV_eq (hx : FreeChord Φ.s x) (ha : Φ.i = false → FreeChord Φ.s.opp (back Φ.s (x, y))) {v : View} (e1 : resX v = x) (e2 : resY Φ.i v = y) :
    EqOn (phV Φ v) (fun p => fV Φ (v, p)) (closure half) := fun p hp => by
  have e3 : arV Φ v = back Φ.s (x, y) := by unfold arV; rw [e1, e2]
  show phV Φ v p = fV Φ (v, p)
  unfold phV fV
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [ite_eq_left hi, ite_eq_left hi]
    show pch Φ.s (resX v) p = evl Φ.s (resX v, p)
    rw [e1, evl_eq hx hp]; rfl
  · have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
    rw [ite_eq_right hn, ite_eq_right hn]
    show thr Φ.s (resX v) (arV Φ v) p = evl Φ.s (resX v, evl Φ.s.opp (arV Φ v, exchange p))
    rw [e1, e3, evl_eq (ha hi) (ex_maps hp), evl_eq hx (chart_maps (ha hi) (ex_maps hp))]; rfl

/-! ### The two walks -/

/-- The first walk. -/
theorem bed_up (hu : Φ.u.valid) (hi : Φ.i = true) (hx : FreeChord Φ.s x) {v : View} (e1 : resX v = x) : BedOf Φ x y (wV Φ v) (phV Φ v) := by
  have ew : wV Φ v = Φ.u.inSide (incident x Φ.s.sign) := by unfold wV; rw [ite_eq_left hi, e1]; exact inSideCode_eq hu hx.1 hx.2.1 hx.2.2
  have ep : phV Φ v = pch Φ.s x := by unfold phV; rw [ite_eq_left hi, e1]
  have hS := incident_stripChart_free hx.1 hx.2.1 hx.2.2
  refine ⟨?_, ⟨?_, ?_⟩, ?_, fun _ => ⟨ew, ep⟩, fun h => Bool.noConfusion (hi.symm.trans h)⟩
  · rw [ew]; exact inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
  · rw [ep]; exact hS.2
  · rw [ep]; exact ⟨_, chart_ext hx, dom_half hx⟩
  · rw [ep]
    have ea : Φ.a = .bottom := by unfold Strand.a endA; rw [hi]; rfl
    rw [ea]; exact hS.1.2.1.trans (N11_4Sdj.turn_zero End.bottom).symm

/-- The second walk. -/
theorem bed_down (hu : Φ.u.valid) (hi : Φ.i = false) (hx : FreeChord Φ.s x) (hG : (x, y) ∈ GoodB Φ.s Φ.u) {v : View} (e1 : resX v = x)
    (e2 : resY Φ.i v = y) : BedOf Φ x y (wV Φ v) (phV Φ v) := by
  have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
  obtain ⟨⟨h1, h2⟩, h3⟩ := hG
  have ha : FreeChord Φ.s.opp (back Φ.s (x, y)) := h1
  have ew : wV Φ v = (remCode Φ.s (inp Φ.s Φ.u (x, y))).flip := by unfold wV; rw [ite_eq_right hn, e1, e2]; exact flipCode_eq h2.1
  have ep : phV Φ v = thr Φ.s x (back Φ.s (x, y)) := by unfold phV arV; rw [ite_eq_right hn, e1, e2]
  obtain ⟨-, a1, -, -, -, -, -, a2, -⟩ := incident_side_of_free ha.1 ha.2.1 ha.2.2
  refine ⟨?_, ⟨?_, ?_⟩, ?_, fun h => absurd h hn, fun _ => ⟨back Φ.s (x, y), remCode Φ.s (inp Φ.s Φ.u (x, y)), ?_, ew, ep⟩⟩
  · rw [ew]; exact Wall.valid_flip h2.1
  · rw [ep]; exact thr_inj hx ha
  · rw [ep]; exact thr_ext hx ha
  · rw [ep, thr_zero hx ha]
    have ea : Φ.a = .top := by unfold Strand.a endA; rw [hi]; rfl
    rw [ea]; exact (N11_4Sdj.turn_zero End.top).symm
  · have ei : (inp Φ.s Φ.u (x, y)).1 = Φ.u.inSide (incident x Φ.s.sign) := inSideCode_eq hu hx.1 hx.2.1 hx.2.2
    have h4 := h2.2.2
    rw [ei] at h4
    refine ⟨ha.2.1, ha.1, ?_, a1, a2, (mapCurve_free hx.1 hx.2.1 hx.2.2 ha.2.1.2.2).symm.trans h3, h2.1, h2.2.1, h4⟩
    exact disjoint_left.2 fun p hp ⟨r, hr, e⟩ => disjoint_left.1 ha.2.2 (show realPt r ∈ (back Φ.s (x, y)).trace from e ▸ hp) hr

theorem side_eq (h1 : Φ.p.one = none) (x : Curve) : Φ.p.sideKernel Φ.k Φ.s x = bufferedWalks Φ.k Φ.s Φ.u x := ite_eq_left (Or.inl h1)

/-- The law of the first walk. -/
theorem run_up (hk : ordinary Φ.k) (hu : Φ.u.valid) (h1 : Φ.p.one = none) (hi : Φ.i = true) (hx : FreeChord Φ.s x) {v : View} (e1 : resX v = x) :
    Φ.run x y = (upLaw Φ.k (sd Φ) (wV Φ v)).map fun c => c.map (phV Φ v) := by
  have hv := inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
  have ew : wV Φ v = Φ.u.inSide (incident x Φ.s.sign) := by unfold wV; rw [ite_eq_left hi, e1]; exact inSideCode_eq hu hx.1 hx.2.1 hx.2.2
  have ep : phV Φ v = pch Φ.s x := by unfold phV; rw [ite_eq_left hi, e1]
  have es : sd Φ = Φ.s := by unfold sd; rw [ite_eq_left hi]
  have mT := transport_aemeasurable hk hv (h73 hk) hx.1 hx.2.1 hx.2.2
  have mp := (meas_pic Φ.s x)
  have eu : upLaw Φ.k Φ.s (Φ.u.inSide (incident x Φ.s.sign)) = upC Φ.k hk.1 Φ.s (Φ.u.inSide (incident x Φ.s.sign)) := (upC_eq hk hv).symm
  have mc : AEMeasurable (fun c : Curve => c.map (pch Φ.s x)) (upLaw Φ.k Φ.s (Φ.u.inSide (incident x Φ.s.sign))) := by
    refine mp.aemeasurable.congr ?_
    rw [eu]; exact (upC_chord hk hv).mono fun c hc => pic_eq hx hc.1.2.2
  unfold Strand.run
  rw [ite_eq_left hi, side_eq h1, ew, ep, es]
  unfold bufferedWalks
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mT]
  unfold N11_4Strokes.upLaw at mc ⊢
  rw [AEMeasurable.map_map_of_aemeasurable mc measurable_fst.aemeasurable]
  rfl

/-- The law of the second walk. -/
theorem run_down (hk : ordinary Φ.k) (hu : Φ.u.valid) (h1 : Φ.p.one = none) (hi : Φ.i = false) (hx : FreeChord Φ.s x) :
    ∀ᵐ y ∂Φ.pre x, (x, y) ∈ GoodB Φ.s Φ.u ∧ ∀ v : View, resX v = x → resY Φ.i v = y →
      Φ.run x y = (upLaw Φ.k (sd Φ) (wV Φ v)).map fun c => c.map (phV Φ v) := by
  have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
  have hf : IsFiniteMeasure (bufferedWalks Φ.k Φ.s Φ.u x) := by
    have hv := inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
    obtain ⟨haem, hbuf⟩ := bufferedWalks_eq_map hk hu (h73 hk) hx.1 hx.2.1 hx.2.2
    have := (h73 hk Φ.s _ hv).2.1
    rw [hbuf]; infer_instance
  have h2 := second_law hk hu hx
  unfold Strand.pre firstLaw
  rw [ite_eq_right hn, side_eq h1]
  refine ae_restrict_of_ae (h2.mono fun y hy => ⟨hy.1, fun v e1 e2 => ?_⟩)
  have es : sd Φ = Φ.s.opp := by unfold sd; rw [ite_eq_right hn]
  have ew : wV Φ v = remF Φ.s (inp Φ.s Φ.u (x, y)) := by unfold wV; rw [ite_eq_right hn, e1, e2]
  have ep : phV Φ v = thr Φ.s x (back Φ.s (x, y)) := by unfold phV arV; rw [ite_eq_right hn, e1, e2]
  rw [ew, ep, es, ← hy.2]
  unfold Strand.run
  rw [ite_eq_right hn]
  simp only [side_eq h1]

/-- **`EnvStep`.** -/
theorem envStep : EnvStep := by
  intro A Φ hk hp h1 H hD
  have hu : Φ.u.valid := hp.1 Φ.s
  refine ⟨if Φ.i then univ else GoodB Φ.s Φ.u, wV Φ, phV Φ, fV Φ, ?_, meas_wV Φ, meas_fV Φ, fun x hx => ?_, fun x y hG hx hy hd => ?_⟩
  · split_ifs
    · exact MeasurableSet.univ.ana
    · exact (meas_GoodB Φ.s Φ.u).ana
  · have fx := middle_free hx.1 Φ.s
    rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
    · filter_upwards [pre_good H x] with y hy
      exact ⟨by rw [ite_eq_left hi]; trivial, run_up hk hu h1 hi fx (res_view H hD hx hy.1 hy.2).1⟩
    · have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
      filter_upwards [pre_good H x, run_down hk hu h1 hi fx] with y hy h2
      obtain ⟨e1, e2⟩ := res_view H hD hx hy.1 hy.2
      exact ⟨by rw [ite_eq_right hn]; exact h2.1, h2.2 _ e1 e2⟩
  · have fx := middle_free hx.1 Φ.s
    obtain ⟨e1, e2⟩ := res_view H hD hx hy hd
    rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
    · exact ⟨bed_up hu hi fx e1, fV_eq fx (fun h => Bool.noConfusion (hi.symm.trans h)) e1 e2⟩
    · have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
      rw [ite_eq_right hn] at hG
      exact ⟨bed_down hu hi fx hG e1 e2, fV_eq fx (fun _ => hG.1.1) e1 e2⟩

end IGBlueprint.Lib.N11_4Sge
