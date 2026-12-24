import IGBlueprint.Lib.N29_1X
import IGBlueprint.Lib.N77_4Chain
import IGBlueprint.Lib.N77_4Band
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N77_4Cells
import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N77_4Match
import IGBlueprint.Lib.N77_4Swap
import IGBlueprint.Lib.N77_4Flank
import IGBlueprint.Lib.N77_4Middle
import IGBlueprint.Lib.N77_4Image
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N77_4Exchange
import IGBlueprint.Lib.N77_4Surgery
import IGBlueprint.Lib.N77_4StripRibbons
import IGBlueprint.Lib.N77_4StubsSplit
import IGBlueprint.Lib.N77_4StubCut
import IGBlueprint.Lib.N77_4StubsNear
import IGBlueprint.Lib.N77_4FinCht
import IGBlueprint.Lib.N77_4FinTip
import IGBlueprint.Lib.N77_4SameHeights
import Mathlib.Analysis.Complex.CoveringMap
import IGBlueprint.Lib.N6_5FinRef
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.S76LimitData
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S78AnnulusData

/-!
# Node 77.4, the first situation: two retained stubs of the first path

`first_half` has the words of the first clause of `n77_4`; the second clause is `N77_4Second.second_half`. The
definitions of `keepsStubs`, `ribbonPair`, `pairSupport` and the annulus records are those of `S78AnnulusData` in the
text of 77.4 which is not yet on main.
-/

section N77_4First
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_4First
open scoped Topology
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.CurveMeas.sph_borel

/-! ## The times and parts of a path are measurable (from `Support77cMeas`) -/

theorem le_lastTime_iff (c : Curve) (x : Sph) {a : ℝ} (ha : 0 < a) :
    a ≤ c.lastTime x ↔ ∃ t : unitInterval, a ≤ (t : ℝ) ∧ c.rep t = x := by
  have hb : BddAbove (c.times x) := ⟨1, fun t ht => ht.1.2⟩
  constructor
  · intro h
    have hne : (c.times x).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      unfold Curve.lastTime at h
      rw [hn, Real.sSup_empty] at h
      linarith
    have hc : IsClosed (c.times x) :=
      (N17_2Window.continuous_run c).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := x))
    have hk : IsCompact (c.times x) := isCompact_Icc.of_isClosed_subset hc fun t ht => ht.1
    obtain ⟨hI, hx⟩ := hk.sSup_mem hne
    exact ⟨⟨_, hI⟩, h, by rw [← N1_2.run_eq_rep]; exact hx⟩
  · rintro ⟨t, hat, hx⟩
    exact hat.trans (le_csSup hb ⟨t.2, by rw [N1_2.run_eq_rep]; exact hx⟩)

theorem lastTime_nonneg (c : Curve) (x : Sph) : 0 ≤ c.lastTime x :=
  Real.sSup_nonneg fun _ ht => ht.1.1

theorem isClosed_late (x : Sph) (a : ℝ) :
    IsClosed {p : RawCurve | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ p t = x} := by
  have hC : IsClosed {q : RawCurve × unitInterval | a ≤ (q.2 : ℝ) ∧ q.1 q.2 = x} :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_eq continuous_eval continuous_const)
  have := isClosedMap_fst_of_compactSpace _ hC
  convert this using 1
  ext p
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]

theorem measurable_lastTime (x : Sph) : Measurable fun c : Curve => c.lastTime x := by
  refine measurable_of_Ici fun a => ?_
  rcases le_or_gt a 0 with ha | ha
  · have e : (fun c : Curve => c.lastTime x) ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun c => ha.trans (lastTime_nonneg c x)
    rw [e]
    exact MeasurableSet.univ
  · have e : (fun c : Curve => c.lastTime x) ⁻¹' Ici a =
        Curve.rep ⁻¹' {p : RawCurve | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ p t = x} := by
      ext c
      exact le_lastTime_iff c x ha
    rw [e]
    exact CurveRepMeasurable.measurable_rep (isClosed_late x a).measurableSet

theorem measurable_first (y : Sph) : Measurable fun c : Curve => c.firstTime {y} :=
  N37_3.measurable_firstTime isClosed_singleton

/-- The exterior part of the second path is a measurable function of the path. -/
theorem measurable_outerPart (x y : Sph) : Measurable fun c : Curve => c.outerPart x y :=
  CurveMeas.measurable_part.comp
    (measurable_id.prodMk ((measurable_lastTime x).prodMk (measurable_first y)))

/-- So are its pockets inside the two filled stubs. -/
theorem measurable_pocketPart (x y : Sph) : Measurable fun c : Curve => c.pocketPart x y :=
  (CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const.prodMk (measurable_lastTime x)))).prodMk
    (CurveMeas.measurable_part.comp (measurable_id.prodMk ((measurable_first y).prodMk measurable_const)))

/-- The map in the third clause of `pairSupport` is measurable. -/
theorem measurable_record (a b c d : Sph) :
    Measurable fun x : DirectedPair => (x.1.between a b, x.2.outerPart c d, x.2.pocketPart c d) := by
  have h0 : Measurable fun l : Curve => l.between a b :=
    CurveMeas.measurable_part.comp (measurable_id.prodMk ((measurable_first a).prodMk (measurable_first b)))
  have h1 : Measurable fun x : Curve × Curve => x.1.between a b := h0.comp measurable_fst
  have h2 : Measurable fun x : Curve × Curve => x.2.outerPart c d := (measurable_outerPart c d).comp measurable_snd
  have h3 : Measurable fun x : Curve × Curve => x.2.pocketPart c d := (measurable_pocketPart c d).comp measurable_snd
  exact h1.prodMk (h2.prodMk h3)


/-! ## The probability argument over abstract cells: both halves of the lemma are instances -/

open IGBlueprint.Lib.N77_4Cells

/-- Two ribbons about one model arc contain a third one. -/
theorem narrow_ribbon (B1 B2 : Ribbon) (R : Region) (h1 : B1.valid) (h2 : B2.valid) (f1 : ribbonFull B1 R)
    (f2 : ribbonFull B2 R) (hm : B1.model = B2.model) :
    ∃ B : Ribbon, B.valid ∧ ribbonFull B R ∧ B.outer ⊆ B1.outer ∧ B.outer ⊆ B2.outer ∧ B.model = B1.model := by
  obtain ⟨c1, s1, l1, k1, m1, a1, b1, o1⟩ := h1
  obtain ⟨c2, s2, l2, k2, m2, a2, b2, o2⟩ := h2
  obtain ⟨⟨p1, e1, q1⟩, ⟨-, r1, t1⟩, u1⟩ := f1
  obtain ⟨⟨p2, e2, q2⟩, ⟨-, r2, t2⟩, u2⟩ := f2
  have hx : B2.entry = B1.entry := by rw [← a2, ← hm, a1]
  have hy : B2.exit = B1.exit := by rw [← b2, ← hm, b1]
  have D1 : Lib.N77_4Narrow.Disk R B1.entry B1.exit B1.model B1.outer B1.inner B1.endFlanks B1.chart :=
    ⟨c1, s1, l1, k1, p1, o1, e1, q1, r1, t1, u1⟩
  have D2 : Lib.N77_4Narrow.Disk R B1.entry B1.exit B1.model B2.outer B2.inner B2.endFlanks B2.chart := by
    rw [hm, ← hx, ← hy]; exact ⟨c2, s2, l2, k2, p2, o2, e2, q2, r2, t2, u2⟩
  obtain ⟨U, N, E, f, D, hU, -⟩ := Lib.N77_4Narrow.narrow m1 a1 b1 D1 D2
  exact ⟨⟨N, U, f, B1.entry, B1.exit, E, B1.model⟩,
    ⟨D.chart, D.sub, D.clos, D.flanks, m1, a1, b1, D.arc⟩,
    ⟨⟨D.opn, D.ends, D.chord⟩, ⟨D.opn, D.onR, D.sector⟩, D.flank⟩, hU.trans inter_subset_left,
    hU.trans inter_subset_right, rfl⟩

/-! ## First half (stubs): the pieces -/

/-- A second path `E ∘ C.model ∘ F` which goes with some `A ∘ B.model ∘ D`; it depends on `C` alone. -/
def secondModel (A D : Curve) (j : ℤ) (C : Ribbon) : Curve :=
  Classical.epsilon fun Y => ∃ (B : Ribbon) (E F : Curve), ribbonPair B C A D j ∧ E.trace ⊆ innerFill A ∧
    F.trace ⊆ outerFill D ∧ E.finish = C.entry ∧ F.start = C.exit ∧ Y = (E.join C.model).join F ∧
    keepsStubs A D j ((A.join B.model).join D, Y)

theorem secondModel_spec (A D : Curve) (j : ℤ) (B C : Ribbon) (h : ribbonPair B C A D j) :
    ∃ (B0 : Ribbon) (E F : Curve), ribbonPair B0 C A D j ∧ E.trace ⊆ innerFill A ∧
      F.trace ⊆ outerFill D ∧ E.finish = C.entry ∧ F.start = C.exit ∧ secondModel A D j C = (E.join C.model).join F ∧
      keepsStubs A D j ((A.join B0.model).join D, secondModel A D j C) := by
  refine Classical.epsilon_spec (p := fun Y => ∃ (B : Ribbon) (E F : Curve), ribbonPair B C A D j ∧
    E.trace ⊆ innerFill A ∧ F.trace ⊆ outerFill D ∧ E.finish = C.entry ∧ F.start = C.exit ∧
    Y = (E.join C.model).join F ∧ keepsStubs A D j ((A.join B.model).join D, Y)) ?_
  have h' := h
  obtain ⟨-, -, -, -, -, -, -, -, E, F, h1, h2, h3, h4, h5⟩ := h'
  exact ⟨_, B, E, F, h, h1, h2, h3, h4, rfl, h5⟩

theorem stubs_disjoint {A D : Curve} (hdis : Disjoint (innerFill A) (outerFill D)) :
    Disjoint A.trace D.trace :=
  hdis.mono (fun _ hx hc => connectedComponentIn_subset A.traceᶜ pole hc hx)
    (fun _ hx hc => connectedComponentIn_subset D.traceᶜ (pt 0) hc hx)

theorem near_first_stubs (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (B C : Ribbon)
    (h : ribbonPair B C A D j) : ∃ ε > 0, ∀ X Y : Curve, keepsStubs A D j (X,Y) →
      ((A.join B.model).join D).fd X < ε → B.confined (X.between B.entry B.exit) := by
  obtain ⟨v, -, ⟨-, ⟨hopen, -, ε, hε, h0, h1⟩, -⟩, -, -, hout, hen, hex, -⟩ := h
  obtain ⟨-, hio, -, -, hsimp, hst, hfin, hin⟩ := v
  have hd := stubs_disjoint hdis
  have hUR : Disjoint B.inner (A.trace ∪ D.trace) := hout.mono_left (hio.trans subset_union_left)
  rw [← hst] at h0
  rw [← hfin] at h1
  obtain ⟨η, hη, H⟩ := IGBlueprint.Lib.N77_4Stubs.near_mid (A := A) (D := D) (β := B.model) (U := B.inner) hopen hd
    (IGBlueprint.Lib.N6_5Fin.rev_rev D) hsimp (hst.trans hen) (hfin.trans hex) hin hUR hε h0 h1
  refine ⟨η, hη, fun X Y hXY hfd => ?_⟩
  have hlog := IGBlueprint.Lib.N77_4Stubs.hasLog_of_lifts _ _ hXY.2.2.2.2.2.2.2.1.1 hXY.2.2.2.2.2.2.2.1.2
  have hmid := H X hlog hXY.1 hXY.2.1 hXY.2.2.1 hXY.2.2.2.1 hfd
  obtain ⟨t, -, t', -, -, -, -, hfA, hfD, hf1, hf2, -, -⟩ := IGBlueprint.Lib.N77_4Stubs.stubs_times hXY.1 hXY.2.1
    (IGBlueprint.Lib.N6_5Fin.rev_rev D) hXY.2.2.1 hXY.2.2.2.1 hd
  rw [hen, hex]
  refine ⟨?_, ?_, hmid.trans subset_union_left⟩
  · show (X.between A.finish D.start).start = B.entry
    unfold Curve.between
    rw [IGBlueprint.Lib.N1_1J.part_start, hf1, ← hfA, hen]
  · show (X.between A.finish D.start).finish = B.exit
    unfold Curve.between
    rw [IGBlueprint.Lib.N1_1J.part_finish, hf2, ← hfD, hex]

theorem isClosed_traceSub {S : Set Sph} (hS : IsClosed S) : IsClosed {c : Curve | c.trace ⊆ S} := by
  refine isClosed_of_closure_subset fun c hc => ?_
  show c.trace ⊆ S
  have e : c.trace = range c.rep := by
    conv_lhs => rw [← CurveMeas.ofRaw_rep c]
    exact IGBlueprint.Lib.N19_2.trace_ofRaw _
  rw [e]
  rintro _ ⟨u, rfl⟩
  rw [← hS.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨b, hb, hbc⟩ := Metric.mem_closure_iff.1 hc ε hε
  obtain ⟨g, hg, hfg⟩ := IGBlueprint.Lib.CurveBorel.exists_close c.rep b ε
    (by rw [CurveMeas.ofRaw_rep]; exact hbc)
  refine ⟨g u, hb ?_, (IGBlueprint.Lib.CurveBorel.dist_le_sdist _ _).trans_lt (hfg u)⟩
  rw [← hg, IGBlueprint.Lib.N19_2.trace_ofRaw]
  exact ⟨u, rfl⟩

/-- The cell of the second path: its exterior part is in the ribbon and its pockets stay in the filled stubs
(a visit of the opening from both sides of a pinch is excluded; POCKETS.md). -/
def secondCell (A D : Curve) (C : Ribbon) : Set Curve :=
  {Y | C.confined (Y.outerPart C.entry C.exit) ∧ (Y.pocketPart C.entry C.exit).1.trace ⊆ innerFill A ∧
    (Y.pocketPart C.entry C.exit).2.trace ⊆ outerFill D}

/-- The two logarithmic lines of an ordered pair, as the library wants them. -/
theorem lifted_of_ordered {x : DirectedPair} {p q : Passage} (h : orderedLifts p q x) :
    IGBlueprint.Lib.N77_4StubsNear.Lifted x.1 x.2 := by
  obtain ⟨hp, hq, h⟩ := h
  have h0 := h 0
  dsimp only at h0
  obtain ⟨hab, hbc, hs1, hs2, -⟩ := h0
  have e0 : ∀ a : Passage, a.translate 0 = a := by
    intro a
    have : deck 0 ∘ a.pos = a.pos := by
      funext t; simp [deck]
    unfold Passage.translate
    rw [this]
  have e1 : p.translate (0+1) = {p with pos := IGBlueprint.Lib.N77_4StubsGeom.sh 1 p.pos} := by
    have : deck (0+1) ∘ p.pos = IGBlueprint.Lib.N77_4StubsGeom.sh 1 p.pos := by
      funext t
      simp only [Function.comp, deck, fullTurn, IGBlueprint.Lib.N77_4StubsGeom.sh,
        IGBlueprint.Lib.N77_4StubsGeom.step]
      push_cast
      ring
    unfold Passage.translate
    rw [this]
  rw [e0, e0] at hab hs1
  rw [e0, e1] at hbc hs2
  exact ⟨p, q, hp.1, hp.2, hq.1, hq.2, hab.2.2.2, hbc.2.2.2, hs1, hs2⟩

/-- OPEN (topology). Model: c5's `near_second`; here with the LAST visit of the entry (`Curve.outerPart`). -/
theorem near_second_stubs (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (B C : Ribbon)
    (h : ribbonPair B C A D j) : ∃ ε > 0, ∀ X Y : Curve, keepsStubs A D j (X,Y) →
      (secondModel A D j C).fd Y < ε → Y ∈ secondCell A D C := by
  obtain ⟨B0, E, F, h0, hE, hF, hEγ, hFγ, hmod, hk⟩ := secondModel_spec A D j B C h
  rw [hmod] at hk ⊢
  obtain ⟨v0, v, -, ⟨-, ⟨hopen, -, ε, hε, hs0, hs1⟩, -⟩, -, hout, hen, hex, -⟩ := h0
  obtain ⟨-, hio0, -, -, -, hst0, hfin0, hin0⟩ := v0
  obtain ⟨-, hio, hcl, -, -, hst, hfin, hin⟩ := v
  obtain ⟨mA, mD, mvA, mvD, mAY, mDY, -, mol⟩ := hk
  have hR : Disjoint C.outer (A.trace ∪ D.trace) := hout.mono_left subset_union_right
  have hR0 : Disjoint B0.outer (A.trace ∪ D.trace) := hout.mono_left subset_union_left
  rw [← hst] at hs0 hEγ
  rw [← hfin] at hs1 hFγ
  obtain ⟨r, hr, H⟩ := IGBlueprint.Lib.N77_4StubsNear.near_second A D B0.model C.model E F B0.inner C.inner
    C.endFlanks hdis (hst0.trans hen) (hfin0.trans hex) hin0 (hR0.mono_left hio0) hin hopen (hR.mono_left hio)
    (fun q hq hqR => by
      by_contra hc
      exact Set.disjoint_left.1 hR (hcl ⟨hq, hc⟩) hqR)
    hε hs0 hs1 hE hF hEγ hFγ mA mD mvA mvD mAY mDY (lifted_of_ordered mol)
  refine ⟨r, hr, fun X Y hXY hfd => ?_⟩
  obtain ⟨xA, xD, xvA, xvD, -, -, -, xol⟩ := hXY
  obtain ⟨e1, e2, e3, e4, e5⟩ := H X Y xA xD xvA xvD (lifted_of_ordered xol) hfd
  rw [hst, hfin] at e1 e2 e3
  rw [hst] at e4
  rw [hfin] at e5
  exact ⟨⟨e1, e2, e3⟩, e4, e5⟩

/-- A connected set off a closed set, adherent to a point of a complementary component, lies in that component. -/
theorem sub_component {U T : Set Sph} {w p : Sph} (hU : IsPreconnected U) (hUT : Disjoint U T) (hT : IsClosed T)
    (hw : w ∈ closure U) (hwc : w ∈ connectedComponentIn Tᶜ p) : U ⊆ connectedComponentIn Tᶜ p := by
  obtain ⟨z, hzc, hzU⟩ := mem_closure_iff.1 hw _ hT.isOpen_compl.connectedComponentIn hwc
  rw [connectedComponentIn_eq hzc]
  exact hU.subset_connectedComponentIn hzU fun x hx hxT => disjoint_left.1 hUT hx hxT

/-- The middle of a three-fold join is the middle curve. -/
theorem join_middle {A β D : Curve} (h1 : A.finish = β.start) (h2 : β.finish = D.start) {t t' : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (ht' : t' ∈ Icc (0:ℝ) 1) (htt : t ≤ t')
    (hu : ∀ u ∈ Icc (0:ℝ) 1, ((A.join β).join D).run u = A.finish → u = t)
    (hu' : ∀ u ∈ Icc (0:ℝ) 1, ((A.join β).join D).run u = D.start → u = t') :
    (((A.join β).join D).part t t').trace ⊆ β.trace := by
  have hc := IGBlueprint.Lib.N77_4Stubs.continuousOn_three h1 h2
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hc
  have hr := hφ.run
  rw [← IGBlueprint.Lib.N77_4Stubs.join_join h1 h2] at hr
  have m1 : (1/3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m2 : (2/3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have v1 : IGBlueprint.Lib.N77_4Stubs.three A β D (1/3) = A.finish := by
    unfold IGBlueprint.Lib.N77_4Stubs.three
    rw [if_pos le_rfl, show (3:ℝ) * (1/3) = 1 by norm_num]
    rfl
  have v2 : IGBlueprint.Lib.N77_4Stubs.three A β D (2/3) = D.start := by
    unfold IGBlueprint.Lib.N77_4Stubs.three
    rw [if_neg (by norm_num), if_pos le_rfl, show (3:ℝ) * (2/3) - 1 = 1 by norm_num]
    exact h2
  have e1 : φ (1/3) = t := hu _ (hφ.maps m1) ((hr _ m1).trans v1)
  have e2 : φ (2/3) = t' := hu' _ (hφ.maps m2) ((hr _ m2).trans v2)
  rw [IGBlueprint.Lib.N15_1.trace_part _ ht.1 htt ht'.2]
  rintro _ ⟨u, hu1, rfl⟩
  obtain ⟨s, hs, rfl⟩ := hφ.surj (show u ∈ Icc (0:ℝ) 1 from ⟨ht.1.trans hu1.1, hu1.2.trans ht'.2⟩)
  rcases lt_or_ge s (1/3) with h | h
  · have e : φ s = φ (1/3) := le_antisymm (hφ.mono hs m1 h.le) (e1 ▸ hu1.1)
    rw [e, hr _ m1, v1, h1]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rcases lt_or_ge (2/3 : ℝ) s with h' | h'
  · have e : φ s = φ (2/3) := le_antisymm (e2 ▸ hu1.2) (hφ.mono m2 hs h'.le)
    rw [e, hr _ m2, v2, ← h2]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [hr s hs]
  rcases eq_or_lt_of_le h with h3 | h3
  · rw [← h3, v1, h1]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  unfold IGBlueprint.Lib.N77_4Stubs.three
  rw [if_neg (not_le.2 h3), if_pos h']
  exact ⟨3 * s - 1, ⟨by linarith, by linarith⟩, rfl⟩

/-- The second path misses the disk of the first ribbon. -/
theorem outer_miss (A D : Curve) (hdis : Disjoint (innerFill A) (outerFill D)) (B C : Ribbon)
    (hBv : B.valid) (hCv : C.valid) (hBC : Disjoint B.outer C.outer)
    (hBR : Disjoint (B.outer ∪ C.outer) (A.trace ∪ D.trace)) (hen : B.entry = A.finish)
    (hex : B.exit = D.start) (Y : Curve) (hY : Y ∈ secondCell A D C) :
    ∀ s ∈ Icc (0:ℝ) 1, Y.run s ∉ B.outer := by
  obtain ⟨⟨⟨⟨-, hO, -, -, -⟩, -⟩, -, -⟩, hio, -, -, -, hst, hfin, hin⟩ := hBv
  obtain ⟨⟨⟨⟨-, hOC, -, -, -⟩, -⟩, -, -⟩, hioC, -, hflC, -, -, -, -⟩ := hCv
  obtain ⟨hconf, hp1, hp2⟩ := hY
  have hcB := IGBlueprint.Lib.N5_2Fin.continuousOn_run B.model
  have cl : ∀ u ∈ Icc (0:ℝ) 1, B.model.run u ∈ closure B.outer := by
    intro u hu
    have h1 : u ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hu
    have h2 := ((hcB u hu).mono (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc 0 1)).mem_closure_image h1
    exact closure_mono (hin.trans hio) h2
  have hBA : Disjoint B.outer A.trace := hBR.mono subset_union_left subset_union_left
  have hBD : Disjoint B.outer D.trace := hBR.mono subset_union_left subset_union_right
  have hAm : A.finish ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hDm : D.start ∈ D.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hDc : D.start ∈ connectedComponentIn A.traceᶜ pole := by
    by_contra h
    exact disjoint_left.1 hdis h (fun hc => connectedComponentIn_subset D.traceᶜ (pt 0) hc hDm)
  have hAc : A.finish ∈ connectedComponentIn D.traceᶜ (pt 0) := by
    by_contra h
    exact disjoint_left.1 hdis (fun hc => connectedComponentIn_subset A.traceᶜ pole hc hAm) h
  have dD : D.start ∈ closure B.outer := by
    have h := cl 1 ⟨zero_le_one, le_rfl⟩
    rwa [show B.model.run 1 = D.start from (hfin.trans hex : B.model.finish = D.start)] at h
  have dA : A.finish ∈ closure B.outer := by
    have h := cl 0 ⟨le_rfl, zero_le_one⟩
    rwa [show B.model.run 0 = A.finish from (hst.trans hen : B.model.start = A.finish)] at h
  have s1 := sub_component hO.2.isPreconnected hBA
    (IGBlueprint.Lib.N19_2.isCompact_trace A).isClosed dD hDc
  have s2 := sub_component hO.2.isPreconnected hBD
    (IGBlueprint.Lib.N19_2.isCompact_trace D).isClosed dA hAc
  have k1 : ∀ w ∈ B.outer, w ∉ innerFill A := fun w hw h => h (s1 hw)
  have k2 : ∀ w ∈ B.outer, w ∉ outerFill D := fun w hw h => h (s2 hw)
  have kC : ∀ w ∈ B.outer, w ∉ C.inner ∪ C.endFlanks := by
    rintro w hw (h | h)
    · exact disjoint_left.1 hBC hw (hioC h)
    · exact disjoint_left.1 (hBC.closure_right hO.1) hw (frontier_subset_closure (hflC h))
  have key : ∀ s ∈ Icc (0:ℝ) 1, Y.run s ∉ B.outer := by
    intro s hs hw
    set L := Y.lastTime C.entry with hL
    set F := Y.firstTime {C.exit} with hF
    have hL0 : 0 ≤ L := Real.sSup_nonneg fun x hx => hx.1.1
    have hL1 : L ≤ 1 := Real.sSup_le (fun x hx => hx.1.2) zero_le_one
    have hF1 : F ≤ 1 := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert _ _)
      rintro x (rfl | hx)
      exacts [zero_le_one, hx.1.1]
    have hF0 : 0 ≤ F := by
      refine le_csInf (insert_nonempty _ _) ?_
      rintro x (rfl | hx)
      exacts [zero_le_one, hx.1.1]
    have q1 : ∀ x, 0 ≤ x → x ≤ L → Y.run x ∉ B.outer := by
      intro x hx0 hx h
      refine k1 _ h (hp1 ?_)
      show Y.run x ∈ (Y.part 0 L).trace
      rw [IGBlueprint.Lib.N15_1.trace_part Y le_rfl hL0 hL1]
      exact ⟨x, ⟨hx0, hx⟩, rfl⟩
    have q2 : ∀ x, F ≤ x → x ≤ 1 → Y.run x ∉ B.outer := by
      intro x hx hx1 h
      refine k2 _ h (hp2 ?_)
      show Y.run x ∈ (Y.part F 1).trace
      rw [IGBlueprint.Lib.N15_1.trace_part Y hF0 hF1 le_rfl]
      exact ⟨x, ⟨hx, hx1⟩, rfl⟩
    rcases le_or_gt s L with h1 | h1
    · exact q1 s hs.1 h1 hw
    rcases le_or_gt F s with h2 | h2
    · exact q2 s h2 hs.2 hw
    have hLF : 0 < F - L := by linarith
    set g : ℝ → Sph := fun v => Y.run (L + (F - L) * v) with hg
    have hgc : ContinuousOn g (Icc 0 1) := by
      refine (IGBlueprint.Lib.N5_2Fin.continuousOn_run Y).comp
        (by fun_prop : Continuous fun v : ℝ => L + (F - L) * v).continuousOn fun v hv => ?_
      have a1 : 0 ≤ (F - L) * v := mul_nonneg hLF.le hv.1
      have a2 : (F - L) * v ≤ F - L := mul_le_of_le_one_right hLF.le hv.2
      exact ⟨by linarith, by linarith⟩
    obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hgc
    have hr : ∀ v ∈ Icc (0:ℝ) 1, (Y.outerPart C.entry C.exit).run (φ v) = g v := hφ.run
    set v := (s - L) / (F - L) with hv
    have hv01 : v ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith) hLF.le, (div_le_one hLF).2 (by linarith)⟩
    have hgv : g v = Y.run s := by
      simp only [hg, hv]
      congr 1
      field_simp
      ring
    have hw' : (Y.outerPart C.entry C.exit).run (φ v) ∈ B.outer := by rw [hr v hv01, hgv]; exact hw
    have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases eq_or_lt_of_le (hφ.maps hv01).1 with e0 | e0
    · rw [← e0] at hw'
      have h3 := hr 0 z
      rw [hφ.toClk.zero] at h3
      rw [h3] at hw'
      simp only [hg, mul_zero, add_zero] at hw'
      exact q1 L hL0 le_rfl hw'
    rcases eq_or_lt_of_le (hφ.maps hv01).2 with e1 | e1
    · rw [e1] at hw'
      have h3 := hr 1 o
      rw [hφ.toClk.one] at h3
      rw [h3] at hw'
      simp only [hg, mul_one, add_sub_cancel] at hw'
      exact q2 F le_rfl hF1 hw'
    exact kC _ hw' (hconf.2.2 ⟨φ v, ⟨e0, e1⟩, rfl⟩)
  exact key

/-- The model of the first ribbon misses the second path. -/
theorem model_miss (A D : Curve) (hdis : Disjoint (innerFill A) (outerFill D)) (B C : Ribbon)
    (hBv : B.valid) (hCv : C.valid) (hBC : Disjoint B.outer C.outer)
    (hBR : Disjoint (B.outer ∪ C.outer) (A.trace ∪ D.trace)) (hen : B.entry = A.finish)
    (hex : B.exit = D.start) (Y : Curve) (hY : Y ∈ secondCell A D C)
    (hA : A.finish ∉ Y.trace) (hD : D.start ∉ Y.trace) : Disjoint B.model.trace Y.trace := by
  have key := outer_miss A D hdis B C hBv hCv hBC hBR hen hex Y hY
  obtain ⟨-, hio, -, -, -, hst, hfin, hin⟩ := hBv
  rw [disjoint_left]
  rintro w ⟨u, hu, rfl⟩ hwY
  rcases eq_or_lt_of_le hu.1 with e0 | e0
  · rw [← e0, show B.model.run 0 = A.finish from (hst.trans hen : B.model.start = A.finish)] at hwY
    exact hA hwY
  rcases eq_or_lt_of_le hu.2 with e1 | e1
  · rw [e1, show B.model.run 1 = D.start from (hfin.trans hex : B.model.finish = D.start)] at hwY
    exact hD hwY
  obtain ⟨s, hs, e⟩ := hwY
  refine key s hs ?_
  rw [e]
  exact hio (hin ⟨u, ⟨e0, e1⟩, rfl⟩)

/-- OPEN (topology). Model: c5's `cross_second` (same lemmas, `lines_lower`). -/
theorem cross_second_stubs (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (B C : Ribbon)
    (h : ribbonPair B C A D j) (X Y : Curve) (hY : Y ∈ secondCell A D C)
    (hXY : keepsStubs A D j (X,Y)) : keepsStubs A D j ((A.join B.model).join D, Y) := by
  obtain ⟨hBv, hCv, -, -, hBC, hBR, hen, hex, E, F, -, -, -, -, hE⟩ := h
  set X' := (A.join B.model).join D with hX'
  have hd := stubs_disjoint hdis
  have hrr := IGBlueprint.Lib.N6_5Fin.rev_rev D
  have hBmY : Disjoint B.model.trace Y.trace :=
    model_miss A D hdis B C hBv hCv hBC hBR hen hex Y hY hXY.2.2.2.2.1 hXY.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, hst, hfin, -⟩ := hBv
  have h1 : A.finish = B.model.start := (hst.trans hen).symm
  have h2 : B.model.finish = D.start := hfin.trans hex
  refine ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hXY.2.2.2.2.1, hXY.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, ?_⟩
  have ha' : (heldLift X').lifts X' := hE.2.2.2.2.2.2.2.1
  have ha : (heldLift X).lifts X := hXY.2.2.2.2.2.2.2.1
  have hq : (relativeLift (heldLift X) Y).lifts Y := hXY.2.2.2.2.2.2.2.2.1
  have hord := hXY.2.2.2.2.2.2.2.2.2
  set a' := heldLift X' with hae
  set a := heldLift X with haa
  set q := relativeLift a Y with hqq
  suffices hex' : ∃ b : Passage, b.lifts Y ∧ orderedLifts a' b (a'.packedLine.map expPacked, Y) by
    have h : orderedLifts a' (relativeLift a' Y) (a'.packedLine.map expPacked, Y) := (Classical.epsilon_spec hex').2
    rw [ha'.2] at h
    exact h
  obtain ⟨t, ht, t', ht', htt, -, -, -, -, f1, f2, u1, u2⟩ :=
    IGBlueprint.Lib.N77_4Stubs.stubs_times hE.1 hE.2.1 hrr hE.2.2.1 hE.2.2.2.1 hd
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨eq0, he0, hY0, hY1⟩ := IGBlueprint.Lib.N77_4Match.clock q Y hq.1 hq.2
  have hA0 : A.finish ≠ pt 0 := fun e => hXY.2.2.2.2.1 ⟨0, z, hY0.trans e.symm⟩
  have hD0 : D.start ≠ pole := fun e => hXY.2.2.2.2.2.1 ⟨1, ⟨zero_le_one, le_rfl⟩, hY1.trans e.symm⟩
  obtain ⟨k, s, r, hsr, hl, hr, hm⟩ := IGBlueprint.Lib.N77_4Match.match_lines (A := A) (D := D) (X1 := X')
    (X2 := X) (a1 := a') (a2 := a) ha'.1 ha.1 ha'.2 ha.2 hE.1 hE.2.1 hXY.1 hXY.2.1 hrr hE.2.2.1 hE.2.2.2.1
    hXY.2.2.1 hXY.2.2.2.1 hd hA0 hD0 (hE.2.2.2.2.2.2.1.trans hXY.2.2.2.2.2.2.1.symm)
  have hmid := join_middle h1 h2 ht ht' htt.le u1 u2
  rw [← hX', ← f1, ← f2] at hmid
  have lt : ∀ (p : Passage), p.line → ∀ i : ℤ, (p.translate i).line := by
    intro p hp i
    refine ⟨hp.1, ?_, ?_, ?_, ?_⟩
    · exact (show Continuous (deck i) by unfold deck; fun_prop).comp hp.2.1
    · exact (show Function.Injective (deck i) from fun x y h => by
        unfold deck at h; exact add_right_cancel h).comp hp.2.2.1
    · exact hp.2.2.2.1.congr fun u => by simp [Passage.translate, deck, fullTurn]
    · exact hp.2.2.2.2.congr fun u => by simp [Passage.translate, deck, fullTurn]
  have dd : ∀ (i j : ℤ) (w : ℂ), deck i (deck j w) = deck (j + i) w := by
    intro i j w
    unfold deck
    push_cast
    ring
  have ex : ∀ (i : ℤ) (w : ℂ), Complex.exp (deck i w) = Complex.exp w := by
    intro i w
    unfold deck
    rw [Complex.exp_add, show (fullTurn : ℂ) * i * Complex.I = i * (2 * Real.pi * Complex.I) by
      unfold fullTurn; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hbY : (q.translate k).lifts Y :=
    ⟨lt q hq.1 k, (IGBlueprint.Lib.N77_4Match.same_curve hq.1 (lt q hq.1 k) fun u => ex k (q.pos u)).trans hq.2⟩
  refine ⟨q.translate k, hbY, ⟨ha'.1, rfl⟩, hbY, fun i => ?_⟩
  have eb : (q.translate k).translate i = q.translate (k + i) := by
    unfold Passage.translate
    congr 1
    funext u
    exact dd i k (q.pos u)
  have step : ∀ (p : Passage) (i : ℤ), (p.translate (i + 1)).pos = deck 1 ∘ (p.translate i).pos := by
    intro p i
    funext u
    exact (dd 1 i (p.pos u)).symm
  have O := hord (k + i)
  have inr : ∀ u, a'.pos u ∈ range (deck k ∘ a.pos) → (a'.translate i).pos u ∈ range (a.translate (k + i)).pos := by
    rintro u ⟨v, hv⟩
    exact ⟨v, (dd i k (a.pos v)).symm.trans (congrArg (deck i) hv)⟩
  have e2 : (a.translate (k + i + 1)).pos = deck 1 ∘ (a.translate (k + i)).pos := step a (k + i)
  dsimp only
  rw [eb]
  have hbl : (q.translate (k + i)).line := lt q hq.1 _
  refine IGBlueprint.Lib.N77_4Swap.ordered_swap (a2 := a.translate (k + i)) (c2 := a.translate (k + i + 1))
    (lt a' ha'.1 i) (lt a ha.1 _) hbl (lt a' ha'.1 _) (lt a ha.1 _) (step a' i) e2 hsr.le
    (fun u hu => inr u (hl u hu)) (fun u hu => inr u (hr u hu)) ?_ O.1 O.2.1 O.2.2.1 O.2.2.2.1
  rintro u hu n ⟨v, hv⟩
  have h3 := hmid (hm u hu)
  have h4 : Complex.exp ((a'.translate i).pos u) = Complex.exp (a'.pos u) := ex i (a'.pos u)
  have h5 : Complex.exp (a'.pos u) = Complex.exp (q.pos v) := by
    rw [← h4, ← hv]
    exact (ex n _).trans (ex (k + i) (q.pos v))
  refine disjoint_left.1 hBmY h3 ?_
  rw [h5, ← he0 v]
  exact ⟨_, ⟨(eq0 v).2.1.le, (eq0 v).2.2.le⟩, rfl⟩

/-- The first path is the stubs joined with a chart image of a chord. -/
def ImgPath (A D : Curve) (B : Ribbon) (X : Curve) : Prop :=
  ∃ η : Curve, η.start = pt 0 ∧ η.finish = pole ∧ η.trace ⊆ closure half ∧ X = (A.join (η.map B.chart)).join D

theorem cross_first_stubs (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (B C : Ribbon)
    (h : ribbonPair B C A D j) (X Y : Curve) (hX : B.confined (X.between B.entry B.exit))
    (himg : ImgPath A D B X) (hXY : keepsStubs A D j (X,Y)) : keepsStubs A D j (X, secondModel A D j C) := by
  obtain ⟨B0, -, -, hpair0, -, -, -, -, -, hKS0⟩ := secondModel_spec A D j B C h
  have hcell : secondModel A D j C ∈ secondCell A D C := by
    obtain ⟨ε, hε, hn⟩ := near_second_stubs A D j hdis B0 C hpair0
    exact hn _ _ hKS0 (by rw [IGBlueprint.Lib.N1_1J.fd_self]; exact hε)
  have hKS := cross_second_stubs A D j hdis B C h _ _ hcell hKS0
  obtain ⟨hBv, hCv, hfull, -, hBC, hBR, hen, hex, -⟩ := h
  generalize secondModel A D j C = Y0 at hcell hKS ⊢
  have hmiss := outer_miss A D hdis B C hBv hCv hBC hBR hen hex Y0 hcell
  set X' := (A.join B.model).join D with hX'
  have hd := stubs_disjoint hdis
  have hrr := IGBlueprint.Lib.N6_5Fin.rev_rev D
  have ha' : (heldLift X').lifts X' := hKS.2.2.2.2.2.2.2.1
  have hq : (relativeLift (heldLift X') Y0).lifts Y0 := hKS.2.2.2.2.2.2.2.2.1
  have hord := hKS.2.2.2.2.2.2.2.2.2
  have ha : (heldLift X).lifts X := hXY.2.2.2.2.2.2.2.1
  set a2 := heldLift X' with ha2def
  set a := heldLift X with hadef
  set q := relativeLift a2 Y0 with hqdef
  suffices hex' : ∃ b : Passage, b.lifts Y0 ∧ orderedLifts a b (a.packedLine.map expPacked, Y0) by
    have h : orderedLifts a (relativeLift a Y0) (a.packedLine.map expPacked, Y0) := (Classical.epsilon_spec hex').2
    rw [ha.2] at h
    exact ⟨hXY.1, hXY.2.1, hXY.2.2.1, hXY.2.2.2.1, hKS.2.2.2.2.1, hKS.2.2.2.2.2.1, hXY.2.2.2.2.2.2.1, h⟩
  obtain ⟨t1, ht1, t2, ht2, htt, eA, eD, fA, fD, f1, f2, u1, u2⟩ :=
    IGBlueprint.Lib.N77_4Stubs.stubs_times hXY.1 hXY.2.1 hrr hXY.2.2.1 hXY.2.2.2.1 hd
  obtain ⟨t1', ht1', t2', ht2', htt', eA', eD', fA', fD', f1', f2', u1', u2'⟩ :=
    IGBlueprint.Lib.N77_4Stubs.stubs_times hKS.1 hKS.2.1 hrr hKS.2.2.1 hKS.2.2.2.1 hd
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨eq0, he0, hY0, hY1⟩ := IGBlueprint.Lib.N77_4Match.clock q Y0 hq.1 hq.2
  obtain ⟨-, -, hX0, hX1⟩ := IGBlueprint.Lib.N77_4Match.clock a X ha.1 ha.2
  obtain ⟨-, -, hX0', hX1'⟩ := IGBlueprint.Lib.N77_4Match.clock a2 X' ha'.1 ha'.2
  have hA0 : A.finish ≠ pt 0 := fun e => hKS.2.2.2.2.1 ⟨0, z, hY0.trans e.symm⟩
  have hD0 : D.start ≠ pole := fun e => hKS.2.2.2.2.2.1 ⟨1, o, hY1.trans e.symm⟩
  obtain ⟨k, e1, e2, s, t, s', t', r1, r2, es, et, es', et', hst, hk, hl, hr, hm⟩ :=
    IGBlueprint.Lib.N77_4Match.match_lines_at (A := A) (D := D) (X1 := X) (X2 := X') (a1 := a) (a2 := a2)
      ha.1 ha'.1 ha.2 ha'.2 hXY.1 hXY.2.1 hKS.1 hKS.2.1 hrr hXY.2.2.1 hXY.2.2.2.1 hKS.2.2.1 hKS.2.2.2.1 hd hA0 hD0
      (hXY.2.2.2.2.2.2.1.trans hKS.2.2.2.2.2.2.1.symm)
  have es1 : (e1 s : ℝ) = t1 := es.trans f1
  have et1 : (e1 t : ℝ) = t2 := et.trans f2
  have es2 : (e2 s' : ℝ) = t1' := es'.trans f1'
  have et2 : (e2 t' : ℝ) = t2' := et'.trans f2'
  have hst' : s' < t' := by
    have : e2 s' < e2 t' := by
      show (e2 s' : ℝ) < e2 t'
      rw [es2, et2]; exact htt'
    exact e2.lt_iff_lt.1 this
  have htrA : A.trace ⊆ X'.trace := by
    intro w hw
    rw [eA', IGBlueprint.Lib.N15_1.trace_part X' le_rfl ht1'.1 ht1'.2] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, ⟨hv.1, hv.2.trans ht1'.2⟩, rfl⟩
  have htrD : D.trace ⊆ X'.trace := by
    intro w hw
    rw [eD', IGBlueprint.Lib.N15_1.trace_part X' ht2'.1 ht2'.2 le_rfl] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, ⟨ht2'.1.trans hv.1, hv.2⟩, rfl⟩
  have h0A : pt 0 ∈ A.trace := by
    rw [eA, IGBlueprint.Lib.N15_1.trace_part X le_rfl ht1.1 ht1.2]
    exact ⟨0, ⟨le_rfl, ht1.1⟩, hX0⟩
  have h1D : pole ∈ D.trace := by
    rw [eD, IGBlueprint.Lib.N15_1.trace_part X ht2.1 ht2.2 le_rfl]
    exact ⟨1, ⟨ht2.2, le_rfl⟩, hX1⟩
  have hR : Disjoint B.outer (A.trace ∪ D.trace) := hBR.mono subset_union_left subset_rfl
  have h0o : pt 0 ∉ B.outer := fun h => disjoint_left.1 hR h (Or.inl h0A)
  have h1o : pole ∉ B.outer := fun h => disjoint_left.1 hR h (Or.inr h1D)
  have hfc : ContinuousOn B.chart (closure half) := hBv.1.1.2
  have hbij : BijOn B.chart half B.outer := hBv.1.1.1.2.2.1
  have hO : IsOpen B.outer := hBv.1.1.1.2.1.1
  have hc0 : B.chart (pt 0) = A.finish := hBv.1.2.1.trans hen
  have hc1 : B.chart pole = D.start := hBv.1.2.2.trans hex
  set F : ℂ → ℂ := fun w => value (B.chart (pt w)) with hF
  set W : Set ℂ := pt ⁻¹' B.outer with hW
  have hWo : IsOpen W := hO.preimage IGBlueprint.Lib.N1_1.continuous_pt
  have hfin : ∀ w ∈ B.outer, pt (value w) = w := by
    intro w hw
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (show w ≠ pole from fun h => h1o (h ▸ hw))
    rw [← hz]
    rfl
  have hmaps : ∀ w : ℂ, 0 < w.im → B.chart (pt w) ∈ B.outer := fun w hw => hbij.mapsTo ⟨w, hw, rfl⟩
  have hFW : MapsTo F {w : ℂ | 0 < w.im} W := by
    intro w hw
    show pt (value (B.chart (pt w))) ∈ B.outer
    rw [hfin _ (hmaps w hw)]
    exact hmaps w hw
  have hFh : ContinuousOn F {w : ℂ | 0 < w.im} := by
    intro w hw
    have hv : ContinuousAt value (B.chart (pt w)) := by
      rw [← hfin _ (hmaps w hw)]; exact IGBlueprint.Lib.N1_1.continuousAt_value _
    have hc : ContinuousWithinAt (fun w => B.chart (pt w)) {w : ℂ | 0 < w.im} w :=
      (hfc.mono subset_closure _ (show pt w ∈ half from ⟨w, hw, rfl⟩)).comp
        IGBlueprint.Lib.N1_1.continuous_pt.continuousWithinAt fun v hv => ⟨v, hv, rfl⟩
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => B.chart (pt w)) hv hc
  have hAf : A.finish = pt (Complex.exp (a.pos s)) := by rw [fA, ← es1, r1]
  have h0c : ContinuousWithinAt F {w : ℂ | 0 ≤ w.im} 0 := by
    have hv : ContinuousAt value (B.chart (pt 0)) := by
      rw [hc0, hAf]; exact IGBlueprint.Lib.N1_1.continuousAt_value _
    have hc : ContinuousWithinAt (fun w => B.chart (pt w)) {w : ℂ | 0 ≤ w.im} 0 :=
      (hfc _ (IGBlueprint.Lib.N14_1.mem_closure_half_of_im le_rfl)).comp
        IGBlueprint.Lib.N1_1.continuous_pt.continuousWithinAt
        fun v hv => IGBlueprint.Lib.N14_1.mem_closure_half_of_im hv
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => B.chart (pt w)) hv hc
  have hz0 : Complex.exp (a.pos s) = F 0 := by
    show _ = value (B.chart (pt 0))
    rw [hc0, hAf]
    rfl
  have hW0 : (0:ℂ) ∉ W := h0o
  obtain ⟨T, ⟨x0, hx0⟩, hTc, hTW, HT⟩ := IGBlueprint.Lib.N77_4Flank.lift_closure hW0 hFh hFW h0c hz0
  obtain ⟨η, hη0, hη1, hηt, hXη⟩ := himg
  obtain ⟨S, p1, g, hS, h0S, hS0, hp, hp0, hpim, hFp, hg, hge, hg0, hcl1⟩ :=
    IGBlueprint.Lib.N77_4Middle.middle_path hfc hc0 hc1 hη0 hη1 hηt hXη ha.1 e1 r1 hst
      (fun u hu h => (u1 u hu h).trans es1.symm) (fun u hu h => (u2 u hu h).trans et1.symm)
  obtain ⟨K1, hK1c, hK1W, hK1⟩ := HT S hS h0S hS0 p1 g hp hp0 hpim hFp hg hge hg0
  obtain ⟨c, -, hcc, hcm⟩ := hfull.1.2.2
  obtain ⟨S2, p2, g2, hS2, h0S2, hS02, hp2, hp02, hpim2, hFp2, hg2, hge2, hg02, hcl2⟩ :=
    IGBlueprint.Lib.N77_4Middle.middle_path (X := X') hfc hc0 hc1 hcc.1 hcc.2.1 hcc.2.2 (by rw [hcm]) ha'.1 e2 r2 hst'
      (fun u hu h => (u1' u hu h).trans es2.symm) (fun u hu h => (u2' u hu h).trans et2.symm)
  have ex : ∀ (i : ℤ) (w : ℂ), Complex.exp (deck i w) = Complex.exp w := by
    intro i w
    unfold deck
    rw [Complex.exp_add, show (fullTurn : ℂ) * i * Complex.I = i * (2 * Real.pi * Complex.I) by
      unfold fullTurn; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hdc : Continuous (deck k) := by unfold deck; fun_prop
  obtain ⟨K2, hK2c, hK2W, hK2⟩ := HT S2 hS2 h0S2 hS02 p2 (fun v => deck k (g2 v)) hp2 hp02 hpim2 hFp2
    (hdc.comp_continuousOn hg2) (fun v hv => (ex k _).trans (hge2 v hv))
    (show deck k (g2 0) = a.pos s by rw [hg02]; exact hk.symm)
  set u0 : ℝ := (s' + t') / 2 with hu0
  have hu01 : s' < u0 := by rw [hu0]; linarith
  have hu02 : u0 < t' := by rw [hu0]; linarith
  have hBm1 : A.finish = B.model.start := (hBv.2.2.2.2.2.1.trans hen).symm
  have hBm2 : B.model.finish = D.start := hBv.2.2.2.2.2.2.1.trans hex
  have hmid2 := join_middle hBm1 hBm2 ht1' ht2' htt'.le u1' u2'
  rw [← hX'] at hmid2
  have m1 : t1' < (e2 u0 : ℝ) := es2 ▸ (show (e2 s' : ℝ) < e2 u0 from e2.strictMono hu01)
  have m2 : (e2 u0 : ℝ) < t2' := et2 ▸ (show (e2 u0 : ℝ) < e2 t' from e2.strictMono hu02)
  have hu0W : Complex.exp (a2.pos u0) ∈ W := by
    have hmem : X'.run (e2 u0) ∈ B.model.trace := by
      refine hmid2 ?_
      rw [IGBlueprint.Lib.N15_1.trace_part X' ht1'.1 htt'.le ht2'.2]
      exact ⟨_, ⟨m1.le, m2.le⟩, rfl⟩
    obtain ⟨v, hv, hve⟩ := hmem
    have hI : (e2 u0 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨(e2 u0).2.1.le, (e2 u0).2.2.le⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      have : X'.run (e2 u0) = A.finish := hve.symm.trans hBm1.symm
      exact m1.ne' (u1' _ hI this)
    have hv1 : v ≠ 1 := by
      rintro rfl
      have : X'.run (e2 u0) = D.start := hve.symm.trans hBm2
      exact m2.ne (u2' _ hI this)
    have hin : X'.run (e2 u0) ∈ B.inner :=
      hve ▸ hBv.2.2.2.2.2.2.2 ⟨v, ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hv1⟩, rfl⟩
    show pt (Complex.exp (a2.pos u0)) ∈ B.outer
    rw [← r2]
    exact hBv.2.1 hin
  set z1 : ℂ := deck k (a2.pos u0) with hz1
  have hz1W : z1 ∈ Complex.exp ⁻¹' W := by
    show Complex.exp z1 ∈ W
    rw [hz1, ex]; exact hu0W
  have hz1K : z1 ∈ closure K2 := by
    have h1 : g2 '' S2 ⊆ deck k ⁻¹' closure K2 := by
      rintro _ ⟨v, hv, rfl⟩; exact hK2 v hv
    exact closure_minimal h1 (isClosed_closure.preimage hdc) (hcl2 u0 ⟨hu01.le, hu02.le⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hWo.preimage Complex.continuous_exp) z1 hz1W
  obtain ⟨y, hyb, hyK⟩ := mem_closure_iff.1 hz1K (Metric.ball z1 ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
  set Ω : Set ℂ := ((T ∪ K1) ∪ (T ∪ K2)) ∪ Metric.ball z1 ε with hΩdef
  have hΩc : IsPreconnected Ω :=
    (IsPreconnected.union x0 (Or.inl hx0) (Or.inl hx0) hK1c hK2c).union y (Or.inr (Or.inr hyK)) hyb
      (convex_ball z1 ε).isPreconnected
  have hΩW : Ω ⊆ Complex.exp ⁻¹' W :=
    union_subset (union_subset (union_subset hTW hK1W) (union_subset hTW hK2W)) hball
  have hcl : ∀ u ∈ Icc s t, a.pos u ∈ closure Ω := by
    intro u hu
    have h1 : g '' S ⊆ closure K1 := by
      rintro _ ⟨v, hv, rfl⟩; exact hK1 v hv
    have h2 := closure_minimal h1 isClosed_closure (hcl1 u hu)
    exact closure_mono (fun w hw => Or.inl (Or.inl (Or.inr hw))) h2
  have hqW : ∀ v, Complex.exp (q.pos v) ∉ W := by
    intro v h
    refine hmiss _ ⟨(eq0 v).2.1.le, (eq0 v).2.2.le⟩ ?_
    rw [he0]; exact h
  have hmid : ∀ u ∈ Icc s t, Complex.exp (a.pos u) ∈ Complex.exp '' range a2.pos ∨
      ∀ v, Complex.exp (q.pos v) ≠ Complex.exp (a.pos u) := by
    intro u hu
    have hx := hm u hu
    have hb : X.part (X.firstTime {A.finish}) (X.firstTime {D.start}) = X.between B.entry B.exit := by
      rw [hen, hex]; rfl
    rw [hb] at hx
    obtain ⟨v, hv, hve⟩ := hx
    have onstubs : pt (Complex.exp (a.pos u)) ∈ A.trace ∪ D.trace →
        Complex.exp (a.pos u) ∈ Complex.exp '' range a2.pos := by
      intro h
      obtain ⟨w, hw, hwe⟩ : pt (Complex.exp (a.pos u)) ∈ X'.trace := h.elim (fun h => htrA h) fun h => htrD h
      have hw0 : w ≠ 0 := by
        rintro rfl
        rw [hX0'] at hwe
        exact Complex.exp_ne_zero _ (OnePoint.coe_injective hwe).symm
      have hw1 : w ≠ 1 := by
        rintro rfl
        rw [hX1'] at hwe
        exact OnePoint.infty_ne_coe _ hwe
      set v2 := e2.symm ⟨w, lt_of_le_of_ne hw.1 hw0.symm, lt_of_le_of_ne hw.2 hw1⟩ with hv2
      have : (e2 v2 : ℝ) = w := by rw [hv2, OrderIso.apply_symm_apply]
      rw [← this, r2] at hwe
      exact ⟨_, mem_range_self v2, OnePoint.coe_injective hwe⟩
    rcases eq_or_lt_of_le hv.1 with e0 | e0
    · refine Or.inl (onstubs (Or.inl ?_))
      rw [← hve, ← e0, show (X.between B.entry B.exit).run 0 = A.finish from hX.1.trans hen]
      exact ⟨1, o, rfl⟩
    rcases eq_or_lt_of_le hv.2 with e3 | e3
    · refine Or.inl (onstubs (Or.inr ?_))
      rw [← hve, e3, show (X.between B.entry B.exit).run 1 = D.start from hX.2.1.trans hex]
      exact ⟨0, z, rfl⟩
    rcases hX.2.2 ⟨v, ⟨e0, e3⟩, rfl⟩ with h | h
    · refine Or.inr fun v' hv' => hqW v' ?_
      rw [hv']
      show pt (Complex.exp (a.pos u)) ∈ B.outer
      rw [← hve]; exact hBv.2.1 h
    · refine Or.inl (onstubs ?_)
      rw [← hve]; exact hfull.2.1.2.1 h
  have O : ∀ i : ℤ, orderedLifts a (q.translate k) (a.packedLine.map expPacked, Y0) →
      True := fun _ _ => trivial
  have EX := IGBlueprint.Lib.N77_4Flank.exchange ha.1 ha'.1 hq.1 (k := k) (s := s) (t := t) hl hr hmid hqW hΩc hΩW
    (w := u0) (Or.inr (Metric.mem_ball_self hε)) hcl
    (fun i => ⟨(hord i).1, (hord i).2.1, (hord i).2.2.1, (hord i).2.2.2.1⟩)
  have lt : ∀ (p : Passage), p.line → ∀ i : ℤ, (p.translate i).line := by
    intro p hp i
    refine ⟨hp.1, ?_, ?_, ?_, ?_⟩
    · exact (show Continuous (deck i) by unfold deck; fun_prop).comp hp.2.1
    · exact (show Function.Injective (deck i) from fun x y h => by
        unfold deck at h; exact add_right_cancel h).comp hp.2.2.1
    · exact hp.2.2.2.1.congr fun u => by simp [Passage.translate, deck, fullTurn]
    · exact hp.2.2.2.2.congr fun u => by simp [Passage.translate, deck, fullTurn]
  have hbY : (q.translate k).lifts Y0 :=
    ⟨lt q hq.1 k, (IGBlueprint.Lib.N77_4Match.same_curve hq.1 (lt q hq.1 k) fun u => ex k (q.pos u)).trans hq.2⟩
  exact ⟨q.translate k, hbY, ⟨ha.1, rfl⟩, hbY, fun i => EX i⟩

/-- The first path is its two stubs and the middle. -/
theorem split_first (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (X Y : Curve)
    (h : keepsStubs A D j (X,Y)) : (A.join (X.between A.finish D.start)).join D = X :=
  IGBlueprint.Lib.N77_4Stubs.split h.1 h.2.1 (IGBlueprint.Lib.N6_5Fin.rev_rev D) h.2.2.1 h.2.2.2.1 (stubs_disjoint hdis)

/-- OPEN (curve algebra and order). The second path is its first pocket, its exterior part and its last pocket. -/
theorem split_second (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (B C : Ribbon)
    (h : ribbonPair B C A D j) (X Y : Curve) (hXY : keepsStubs A D j (X,Y))
    (hY : Y ∈ secondCell A D C) :
    ((Y.pocketPart C.entry C.exit).1.join (Y.outerPart C.entry C.exit)).join (Y.pocketPart C.entry C.exit).2
      = Y := by
  obtain ⟨-, -, -, -, -, -, -, -, E, F, -, hF, -, hFs, -⟩ := h
  refine IGBlueprint.Lib.N77_4StubsSplit.split_of_pocket (S := innerFill A) (T := outerFill D) (f := C.exit)
    hdis ?_ hY.1.2.1 hY.2.1
  rw [← hFs]
  exact hF ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-! ### The strip chart (words of reviews/StripChart.lean; offered to Leo's group) -/

namespace StubStrip
open IGBlueprint.Lib.N77_4Band

def openStrip (m : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 m}
def closedStrip (m : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 m}

noncomputable def period : ℂ := (fullTurn : ℂ) * Complex.I

/-- A conformal chart (ribbon charts must be conformal). `turn` fixes the direction of the angle. The name
`StripChart` is taken in Geometry.lean. -/
structure StubChart (A D : Curve) (m : ℝ) (φ : ℂ → Sph) : Prop where
  pos : 0 < m
  cont : ContinuousOn φ (closedStrip m)
  periodic : ∀ z, φ (z + period) = φ z
  onto : φ '' openStrip m = (innerFill A ∪ outerFill D)ᶜ
  deck : ∀ z ∈ openStrip m, ∀ w ∈ openStrip m, φ z = φ w → ∃ k : ℤ, w = z + (k : ℂ) * period
  left : φ '' {z | z.re = 0} = frontier (innerFill A)
  right : φ '' {z | z.re = m} = frontier (outerFill D)
  light : ∀ p, IsTotallyDisconnected (closedStrip m ∩ φ ⁻¹' {p})
  holo : ∀ z ∈ openStrip m, DifferentiableAt ℂ (fun w => value (φ w)) z
  turn : ∃ Θ : ℂ → ℝ, ContinuousOn Θ (openStrip m) ∧
    (∀ z ∈ openStrip m, Θ (z + period) = Θ z + fullTurn) ∧
    (∀ z ∈ openStrip m, ∀ v : ℂ, φ z = pt v → (‖v‖ : ℂ) * Complex.exp (Θ z * Complex.I) = v)

/-- Group L (`Lib/N77_4FinCht`). The stubs are not constant: otherwise the region is a punctured disc. `m` is `2π` times the modulus, so it
cannot be chosen. -/
theorem exists_stripChart (A D : Curve) (hdis : Disjoint (innerFill A) (outerFill D))
    (hA : A.start = pt 0) (hA' : A.finish ≠ pt 0) (hD : D.finish = pole) (hD' : D.start ≠ pole)
    : ∃ (m : ℝ) (φ : ℂ → Sph), StubChart A D m φ := by
  obtain ⟨m, φ, h⟩ := IGBlueprint.Lib.N77_4Cht.exists_stripChart A D hdis hA hA' hD hD'
  exact ⟨m, φ, h.pos, h.cont, h.periodic, h.onto, h.deck, h.left, h.right, h.light, h.holo, h.turn⟩

/-- Proved by group L in `Lib/N77_4FinTip`: a tip visited only once has one preimage in each period. -/
theorem inner_tip_unique (A D : Curve) (m : ℝ) (φ : ℂ → Sph) (h : StubChart A D m φ)
    (ht : A.times A.finish = {1}) (z w : ℂ) (hz : z.re = 0) (hw : w.re = 0)
    (ez : φ z = A.finish) (ew : φ w = A.finish) : ∃ k : ℤ, w = z + (k : ℂ) * period := by
  exact IGBlueprint.Lib.N77_4FinTip.inner_tip_unique A D m φ
    ⟨h.pos, h.cont, h.periodic, h.onto, h.deck, h.left, h.right, h.light, h.holo, h.turn⟩ ht z w hz hw ez ew

/-- The same at the start of the outer stub (group L). -/
theorem outer_tip_unique (A D : Curve) (m : ℝ) (φ : ℂ → Sph) (h : StubChart A D m φ)
    (ht : D.times D.start = {0}) (z w : ℂ) (hz : z.re = m) (hw : w.re = m)
    (ez : φ z = D.start) (ew : φ w = D.start) : ∃ k : ℤ, w = z + (k : ℂ) * period := by
  exact IGBlueprint.Lib.N77_4FinTip.outer_tip_unique A D m φ
    ⟨h.pos, h.cont, h.periodic, h.onto, h.deck, h.left, h.right, h.light, h.holo, h.turn⟩ ht z w hz hw ez ew

/-- The crossing pairs of the strip: the hypotheses of `N77_4Band.two_tubes`. -/
def StripPair (m a0 a1 : ℝ) (M N : Curve) (b0 b1 : ℝ) : Prop :=
  IGBlueprint.Lib.N77_4Band.Cross m a0 a1 M ∧ IGBlueprint.Lib.N77_4Band.Cross m b0 b1 N ∧
    a0 < b0 ∧ a1 < b1 ∧ b0 < a0 + fullTurn ∧ b1 < a1 + fullTurn ∧
    Disjoint (range (IGBlueprint.Lib.N77_4Band.lineOf M)) (range (IGBlueprint.Lib.N77_4Band.lineOf N)) ∧
    Disjoint (range (IGBlueprint.Lib.N77_4Band.lineOf N))
      (range (fun t => IGBlueprint.Lib.N77_4Band.lineOf M t + (fullTurn : ℂ) * Complex.I))

theorem fullTurn_pos' : 0 < fullTurn := by unfold fullTurn; positivity

/-- A strip arc seen in the sphere. -/
noncomputable def push (φ : ℂ → Sph) (M : Curve) : Curve := M.map fun z => φ (value z)

end StubStrip

/-- A lifted path runs from 0 to the pole. -/
theorem lift_ends {a : Passage} {X : Curve} (h : a.lifts X) : X.start = pt 0 ∧ X.finish = pole := by
  obtain ⟨hl, rfl⟩ := h
  have hp : IGBlueprint.Lib.N34_3.ProperLine a := ⟨hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2⟩
  have hg : ContinuousOn expPacked a.packedLine.trace :=
    (IGBlueprint.Lib.N34_3.continuousOn_expPacked_gap (range a.pos)).mono
      (IGBlueprint.Lib.N34_3.packedLine_trace_sub hp)
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N19_2.isCompact_trace _) subset_rfl hg]
  constructor
  · rw [IGBlueprint.Lib.N4_3Rep.start_ofRaw, IGBlueprint.Lib.N17_2Chart.comp_apply]
    refine (congrArg expPacked (IGBlueprint.Lib.N1_2.run_eq_rep a.packedLine 0).symm).trans ?_
    change expPacked a.packedLine.start = _
    rw [IGBlueprint.Lib.N34_3.packedLine_start hp, IGBlueprint.Lib.N34_3.expPacked_neg_one]
  · rw [IGBlueprint.Lib.N4_3Rep.finish_ofRaw, IGBlueprint.Lib.N17_2Chart.comp_apply]
    refine (congrArg expPacked (IGBlueprint.Lib.N1_2.run_eq_rep a.packedLine 1).symm).trans ?_
    change expPacked a.packedLine.finish = _
    rw [IGBlueprint.Lib.N34_3.packedLine_finish hp, IGBlueprint.Lib.N34_3.expPacked_one]

/-- A pair keeping the stubs keeps both tips off the second path, which runs from 0 to the pole. -/
theorem keeps_ends {A D : Curve} {j : ℤ} {x : DirectedPair} (hk : keepsStubs A D j x) :
    A.start = pt 0 ∧ A.finish ≠ pt 0 ∧ D.finish = pole ∧ D.start ≠ pole := by
  obtain ⟨hA, hD, -, -, hAx, hDx, -, hl⟩ := hk
  obtain ⟨l1, l2, -⟩ := hl
  obtain ⟨s1, -⟩ := lift_ends l1
  obtain ⟨s2, f2⟩ := lift_ends l2
  obtain ⟨-, f1⟩ := lift_ends l1
  refine ⟨?_, fun e => hAx ?_, ?_, fun e => hDx ?_⟩
  · obtain ⟨t, -, ht⟩ := hA
    rw [← ht, IGBlueprint.Lib.N31_6.start_part]
    exact s1
  · rw [e, ← s2]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · obtain ⟨t, -, ht⟩ := hD
    have := congrArg Curve.start ht
    rw [IGBlueprint.Lib.N31_6.start_part] at this
    rw [← IGBlueprint.Lib.N31_6.start_rev, ← this]
    exact (IGBlueprint.Lib.N31_6.start_rev _).trans f1
  · rw [e, ← f2]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem stub_ends (A D : Curve) (j : ℤ) (B C : Ribbon) (h : ribbonPair B C A D j) :
    A.start = pt 0 ∧ A.finish ≠ pt 0 ∧ D.finish = pole ∧ D.start ≠ pole := by
  obtain ⟨-, -, -, -, -, -, -, -, E, F, -, -, -, -, hk⟩ := h
  exact keeps_ends hk

/-! #### Pieces of the two transfers between the sphere and the strip -/

namespace StubStrip
open IGBlueprint.Lib.N77_4Band

/-- A logarithm of the chart on the open strip. -/
def LogChart (m : ℝ) (φ : ℂ → Sph) (ψ : ℂ → ℂ) : Prop :=
  ContinuousOn ψ (openStrip m) ∧ InjOn ψ (openStrip m) ∧
    (∀ u ∈ openStrip m, φ u = pt (Complex.exp (ψ u))) ∧ ∀ u ∈ openStrip m, ψ (u + period) = ψ u + period

theorem add_period_mem {m : ℝ} {u : ℂ} (k : ℤ) (hu : u ∈ openStrip m) : u + (k : ℂ) * period ∈ openStrip m := by
  simpa [openStrip, period] using hu

theorem log_chart (A D : Curve) (m : ℝ) (φ : ℂ → Sph) (h : StubChart A D m φ) (hA : A.start = pt 0)
    (hD : D.finish = pole) : ∃ ψ : ℂ → ℂ, LogChart m φ ψ := by
  have h0 : pt 0 ∈ innerFill A := fun k =>
    connectedComponentIn_subset _ _ k ⟨0, ⟨le_rfl, zero_le_one⟩, hA⟩
  have h1 : pole ∈ outerFill D := fun k =>
    connectedComponentIn_subset _ _ k ⟨1, ⟨zero_le_one, le_rfl⟩, hD⟩
  have fin : ∀ u ∈ openStrip m, ∃ v : ℂ, φ u = pt v ∧ v ≠ 0 := by
    intro u hu
    have hW : φ u ∈ (innerFill A ∪ outerFill D)ᶜ := h.onto ▸ mem_image_of_mem φ hu
    rcases e : φ u with _ | v
    · exact absurd (e ▸ Or.inr h1) hW
    · exact ⟨v, rfl, fun hv => hW (by rw [e, hv]; exact Or.inl h0)⟩
  obtain ⟨Θ, hΘ, hper, harg⟩ := h.turn
  set ψ : ℂ → ℂ := fun u => (Real.log ‖value (φ u)‖ : ℂ) + (Θ u : ℂ) * Complex.I with hψ
  have ex : ∀ u ∈ openStrip m, φ u = pt (Complex.exp (ψ u)) := by
    intro u hu
    obtain ⟨v, e, hv⟩ := fin u hu
    have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
    have : Complex.exp (ψ u) = v := by
      have ev : value (φ u) = v := by rw [e]; rfl
      simp only [hψ, ev]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn]
      exact harg u hu v e
    rw [this, e]
  have per : ∀ u ∈ openStrip m, ψ (u + period) = ψ u + period := by
    intro u hu
    simp only [hψ, h.periodic, hper u hu]
    rw [period]; push_cast; ring
  have cont : ContinuousOn ψ (openStrip m) := by
    have hv : ContinuousOn (fun u => value (φ u)) (openStrip m) := fun u hu =>
      (h.holo u hu).continuousAt.continuousWithinAt
    refine ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn ?_)
      ((Complex.continuous_ofReal.comp_continuousOn hΘ).mul continuousOn_const)
    refine hv.norm.log fun u hu => ?_
    obtain ⟨v, e, hv0⟩ := fin u hu
    have ev : value (φ u) = v := by rw [e]; rfl
    rw [ev]; exact norm_ne_zero_iff.2 hv0
  refine ⟨ψ, cont, ?_, ex, per⟩
  intro u hu w hw e
  obtain ⟨k, rfl⟩ := h.deck u hu w hw (by rw [ex u hu, ex w hw, e])
  have pk : ∀ n : ℤ, ψ (u + (n : ℂ) * period) = ψ u + (n : ℂ) * period := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := per _ (add_period_mem n hu)
      rw [ih] at this
      push_cast at this ⊢
      rw [show u + ((n : ℂ) + 1) * period = u + (n : ℂ) * period + period by ring, this]
      ring
    | pred n ih =>
      have := per _ (add_period_mem (-(n : ℤ) - 1) hu)
      rw [show u + ((-(n : ℤ) - 1 : ℤ) : ℂ) * period + period = u + ((-(n : ℤ) : ℤ) : ℂ) * period by
        push_cast; ring, ih] at this
      push_cast at this ⊢
      linear_combination -this
  have z : (k : ℂ) * period = 0 := by
    have := pk k
    rw [← e] at this
    linear_combination -this
  rw [z, add_zero]

/-- A strip arc moved by `k` periods. -/
noncomputable def shiftArc (k : ℤ) (M : Curve) : Curve :=
  M.map (OnePoint.map fun w => w + (k : ℂ) * period)

theorem openTrace_simple {c : Curve} (h : c.Simple) : c.openTrace = c.trace \ {c.start, c.finish} := by
  ext p; constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
    rintro (e | e)
    · exact ht.1.ne' (h (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ e)
    · exact ht.2.ne (h (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ e)
  · rintro ⟨⟨t, ht, rfl⟩, hn⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => hn (Or.inl ?_), lt_of_le_of_ne ht.2 fun e => hn (Or.inr ?_)⟩, rfl⟩
    · rw [← e]; rfl
    · rw [e]; rfl

/-- A curve moved by a homeomorphism of the sphere. -/
theorem map_facts (e : Sph ≃ₜ Sph) (c : Curve) :
    (c.map e).start = e c.start ∧ (c.map e).finish = e c.finish ∧ (c.map e).trace = e '' c.trace ∧
      (c.Simple → (c.map e).Simple ∧ (c.map e).openTrace = e '' c.openTrace) := by
  have hr : ContinuousOn c.run unitInterval := (N17_2Window.continuous_run c).continuousOn
  have hc : ContinuousOn (e ∘ c.run) unitInterval := e.continuous.comp_continuousOn hr
  have E : c.map e = Curve.ofFun (e ∘ c.run) := rfl
  have s : (c.map e).start = e c.start := by rw [E, N4_3Rep.start_ofFun hc]; rfl
  have f : (c.map e).finish = e c.finish := by rw [E, IGBlueprint.Lib.N77_4Narrow.finish_ofFun hc]; rfl
  have t : (c.map e).trace = e '' c.trace := by rw [E, N30_2Trace.trace_ofFun hc, image_comp]; rfl
  refine ⟨s, f, t, fun hs => ?_⟩
  have hs' : (c.map e).Simple := by
    rw [E]; exact IGBlueprint.Lib.N77_4Narrow.simple_ofFun hc (e.injective.comp_injOn hs)
  refine ⟨hs', ?_⟩
  rw [openTrace_simple hs', openTrace_simple hs, t, s, f, image_diff e.injective, image_pair]

theorem cross_trace {m y0 y1 : ℝ} {M : Curve} (hm : 0 < m) (hM : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 M) :
    M.trace ⊆ pt '' closedStrip m := by
  intro p hp
  by_cases hp' : p ∈ ({M.start, M.finish} : Set Sph)
  · rcases hp' with rfl | rfl
    · rw [hM.start]; exact ⟨_, by simp [closedStrip, hm.le], rfl⟩
    · rw [hM.finish]; exact ⟨_, by simp [closedStrip, hm.le], rfl⟩
  · have : p ∈ M.openTrace := by rw [openTrace_simple hM.simple]; exact ⟨hp, hp'⟩
    obtain ⟨z, hz, rfl⟩ := hM.inside this
    exact ⟨z, Ioo_subset_Icc_self hz, rfl⟩

theorem push_cont {m : ℝ} {φ : ℂ → Sph} (h : ContinuousOn φ (closedStrip m)) :
    ContinuousOn (fun z => φ (value z)) (pt '' closedStrip m) := by
  rintro _ ⟨w, hw, rfl⟩
  show Tendsto (fun z => φ (value z)) (𝓝[pt '' closedStrip m] (pt w)) (𝓝 (φ w))
  rw [show (𝓝[pt '' closedStrip m] (pt w)) = map pt (𝓝[closedStrip m] w) from
    OnePoint.nhdsWithin_coe_image _ _, tendsto_map'_iff]
  exact h w hw

/-- A translate of a strip arc by whole periods crosses at the translated heights and has the same image. -/
theorem shift_facts (A D : Curve) (m : ℝ) (φ : ℂ → Sph) (h : StubChart A D m φ) (y0 y1 : ℝ) (k : ℤ)
    (M : Curve) (hM : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 M) :
    IGBlueprint.Lib.N77_4Band.Cross m (y0 + k * fullTurn) (y1 + k * fullTurn) (shiftArc k M) ∧
      push φ (shiftArc k M) = push φ M := by
  set a : ℂ := (k : ℂ) * period with ha
  set e : Sph ≃ₜ Sph := (Homeomorph.addRight a).onePointCongr with he
  have E : shiftArc k M = M.map e := rfl
  have ept : ∀ w : ℂ, e (pt w) = pt (w + a) := fun w => rfl
  have are : a.re = 0 := by simp [ha, period]
  have acast : a = ((k * fullTurn : ℝ) : ℂ) * Complex.I := by rw [ha, period]; push_cast; ring
  obtain ⟨s, f, t, o⟩ := map_facts e M
  obtain ⟨s', o'⟩ := o hM.simple
  refine ⟨⟨E ▸ s', ?_, ?_, ?_⟩, ?_⟩
  · rw [E, s, hM.start, ept, acast]; congr 1; push_cast; ring
  · rw [E, f, hM.finish, ept, acast]; congr 1; push_cast; ring
  · rw [E, o']
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hM.inside hp
    refine ⟨z + a, ?_, (ept z).symm⟩
    show (z + a).re ∈ Ioo 0 m
    rw [Complex.add_re, are, add_zero]; exact hz
  · have per : (fun z => φ (value z)) ∘ e = fun z => φ (value z) := by
      funext z
      rcases z with _ | w
      · rfl
      · have : ∀ n : ℤ, ∀ w : ℂ, φ (w + (n : ℂ) * period) = φ w := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            intro w
            rw [show w + (((n : ℤ) + 1 : ℤ) : ℂ) * period = w + ((n : ℤ) : ℂ) * period + period by
              push_cast; ring, h.periodic, ih]
          | pred n ih =>
            intro w
            rw [← h.periodic (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * period),
              show w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * period + period = w + ((-(n : ℤ) : ℤ) : ℂ) * period by
                push_cast; ring, ih]
        exact this k w
    have tr := cross_trace h.pos hM
    have hr : ContinuousOn M.run unitInterval := (N17_2Window.continuous_run M).continuousOn
    have hc : ContinuousOn (e ∘ M.run) unitInterval := e.continuous.comp_continuousOn hr
    have c1 : ContinuousOn (fun z => φ (value z)) (M.run '' unitInterval) := (push_cont h.cont).mono tr
    have c2 : ContinuousOn (fun z => φ (value z)) ((e ∘ M.run) '' unitInterval) := by
      refine (push_cont h.cont).mono ?_
      rw [image_comp]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨z, hz, rfl⟩ := tr hp
      refine ⟨z + a, ?_, (ept z).symm⟩
      show (z + a).re ∈ Icc 0 m
      rw [Complex.add_re, are, add_zero]; exact hz
    show (Curve.ofFun (e ∘ M.run)).map (fun z => φ (value z)) = M.map (fun z => φ (value z))
    rw [IGBlueprint.Lib.N77_4Narrow.map_ofFun hc c2, ← Function.comp_assoc, per]
    rfl

/-- The pushed arc starts and ends at the chart images of the strip ends. -/
theorem push_ends (A D : Curve) (m : ℝ) (φ : ℂ → Sph) (h : StubChart A D m φ) (y0 y1 : ℝ) (Y : Curve)
    (hY : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 Y) :
    (push φ Y).start = φ ((y0 : ℂ) * Complex.I) ∧ (push φ Y).finish = φ ((m : ℂ) + (y1 : ℂ) * Complex.I) := by
  have hr : ContinuousOn Y.run unitInterval := (N17_2Window.continuous_run Y).continuousOn
  have c : ContinuousOn (fun z => φ (value z)) (Y.run '' unitInterval) :=
    (push_cont h.cont).mono (cross_trace h.pos hY)
  have e : push φ Y = Curve.ofFun ((fun z => φ (value z)) ∘ Y.run) := by
    show Y.map (fun z => φ (value z)) = _
    rw [← IGBlueprint.Lib.N77_4Narrow.map_ofFun hr c, IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq]
  have cc : ContinuousOn ((fun z => φ (value z)) ∘ Y.run) unitInterval := c.comp hr (mapsTo_image _ _)
  refine ⟨?_, ?_⟩
  · rw [e, N4_3Rep.start_ofFun cc]
    show φ (value Y.start) = _
    rw [hY.start]; rfl
  · rw [e, IGBlueprint.Lib.N77_4Narrow.finish_ofFun cc]
    show φ (value Y.finish) = _
    rw [hY.finish]; rfl

/-- A preconnected set off a closed set, adherent to a point of a component, lies in that component. -/
theorem in_comp {S K : Set Sph} {b p : Sph} (hS : IsClosed S) (hK : IsPreconnected K) (hd : K ⊆ Sᶜ)
    (hp : p ∈ closure K) (hpb : p ∈ connectedComponentIn Sᶜ b) : K ⊆ connectedComponentIn Sᶜ b := by
  have ho : IsOpen (connectedComponentIn Sᶜ b) := hS.isOpen_compl.connectedComponentIn
  obtain ⟨q, hqU, hqK⟩ := mem_closure_iff.1 hp _ ho hpb
  rw [connectedComponentIn_eq hqU]
  exact hK.subset_connectedComponentIn hqK hd

theorem trace_closed (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

theorem start_closure {c : Curve} {U : Set Sph} (h : c.openTrace ⊆ U) :
    c.start ∈ closure U ∧ c.finish ∈ closure U := by
  have hc := N17_2Window.continuous_run c
  have key : c.run '' closure (Ioo (0 : ℝ) 1) ⊆ closure U :=
    (image_closure_subset_closure_image hc).trans (closure_mono h)
  rw [closure_Ioo zero_ne_one] at key
  exact ⟨key ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, key ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩

/-- A ribbon arc from the inner fill to the outer one, whose ribbon avoids both stubs, avoids both fills. -/
theorem arc_inside (A D : Curve) (B : Ribbon) (hdis : Disjoint (innerFill A) (outerFill D))
    (hA : A.start = pt 0) (hD : D.finish = pole) (v : B.valid) (f : ribbonFull B (A.trace ∪ D.trace))
    (out : Disjoint B.outer (A.trace ∪ D.trace)) (he : B.entry ∈ innerFill A) (hx : B.exit ∈ outerFill D) :
    B.model.openTrace ⊆ (innerFill A ∪ outerFill D)ᶜ ∧ B.model.Simple ∧ B.model.start ∈ innerFill A ∧
      B.model.finish ∈ outerFill D := by
  obtain ⟨-, i1, -, -, sim, s0, s1, io⟩ := v
  have hm : B.model.openTrace ⊆ B.outer := io.trans i1
  have hcon : IsPreconnected B.model.openTrace :=
    isPreconnected_Ioo.image _ (N17_2Window.continuous_run _).continuousOn
  obtain ⟨c0, c1⟩ := start_closure (subset_refl B.model.openTrace)
  rw [s0] at c0; rw [s1] at c1
  have n1 : B.exit ∉ innerFill A := fun h => Set.disjoint_left.1 hdis h hx
  have n0 : B.entry ∉ outerFill D := fun h => Set.disjoint_left.1 hdis he h
  have u1 : B.model.openTrace ⊆ connectedComponentIn A.traceᶜ pole :=
    in_comp (trace_closed A) hcon (fun z hz h => Set.disjoint_left.1 out (hm hz) (Or.inl h)) c1
      (not_not.1 n1)
  have u0 : B.model.openTrace ⊆ connectedComponentIn D.traceᶜ (pt 0) :=
    in_comp (trace_closed D) hcon (fun z hz h => Set.disjoint_left.1 out (hm hz) (Or.inr h)) c0
      (not_not.1 n0)
  refine ⟨fun z hz h => ?_, sim, s0 ▸ he, s1 ▸ hx⟩
  rcases h with h | h
  · exact h (u1 hz)
  · exact h (u0 hz)

/-- The model arcs of a ribbon pair run through the annulus between the fills. -/
theorem models_inside (A D : Curve) (j : ℤ) (B C : Ribbon) (hdis : Disjoint (innerFill A) (outerFill D))
    (hA : A.start = pt 0) (hD : D.finish = pole) (h : ribbonPair B C A D j) :
    B.model.openTrace ⊆ (innerFill A ∪ outerFill D)ᶜ ∧ C.model.openTrace ⊆ (innerFill A ∪ outerFill D)ᶜ ∧
      B.model.Simple ∧ C.model.Simple ∧ B.model.start ∈ innerFill A ∧ B.model.finish ∈ outerFill D ∧
      C.model.start ∈ innerFill A ∧ C.model.finish ∈ outerFill D := by
  obtain ⟨vB, vC, fB, fC, -, dis, eB, xB, E, F, hE, hF, iE, iF, -⟩ := h
  have inA : A.trace ⊆ innerFill A := fun z hz h => connectedComponentIn_subset _ _ h hz
  have inD : D.trace ⊆ outerFill D := fun z hz h => connectedComponentIn_subset _ _ h hz
  have b := arc_inside A D B hdis hA hD vB fB (dis.mono_left subset_union_left)
    (eB ▸ inA ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (xB ▸ inD ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have c := arc_inside A D C hdis hA hD vC fC (dis.mono_left subset_union_right)
    (iE ▸ hE ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (iF ▸ hF ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  exact ⟨b.1, c.1, b.2.1, c.2.1, b.2.2.1, b.2.2.2, c.2.2.1, c.2.2.2⟩

theorem per_int {φ : ℂ → Sph} (h : ∀ z, φ (z + period) = φ z) (n : ℤ) (w : ℂ) : φ (w + (n : ℂ) * period) = φ w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [show w + (((n : ℤ) + 1 : ℤ) : ℂ) * period = w + ((n : ℤ) : ℂ) * period + period by push_cast; ring, h, ih]
  | pred n ih =>
    rw [← h (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * period),
      show w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * period + period = w + ((-(n : ℤ) : ℤ) : ℂ) * period by
        push_cast; ring, ih]

theorem im_add_int (w : ℂ) (k : ℤ) : (w + (k : ℂ) * period).im = w.im + k * fullTurn ∧
    (w + (k : ℂ) * period).re = w.re := by
  constructor <;> simp [period]

/-- A path in the strip whose image tends to a point has a limit on the edge carrying that point: otherwise a whole
segment of the edge would lie in one fibre of `φ`. -/
theorem edge_limit {m c : ℝ} {φ : ℂ → Sph} (hc : ContinuousOn φ (closedStrip m))
    (per : ∀ z, φ (z + period) = φ z) (light : ∀ p, IsTotallyDisconnected (closedStrip m ∩ φ ⁻¹' {p}))
    (u : ℝ → ℂ) (hu : ContinuousOn u (Ioo 0 1)) (hin : ∀ t ∈ Ioo (0:ℝ) 1, u t ∈ openStrip m) (p : Sph)
    (hp : Tendsto (fun t => φ (u t)) (𝓝[>] 0) (𝓝 p)) (edge : ∀ z ∈ closedStrip m, φ z = p → z.re = c) :
    ∃ z ∈ closedStrip m, z.re = c ∧ φ z = p ∧ Tendsto u (𝓝[>] 0) (𝓝 z) := by
  have hI : Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hin' : ∀ᶠ t in 𝓝[>] (0:ℝ), u t ∈ closedStrip m := by
    filter_upwards [hI] with t ht
    exact ⟨(hin t ht).1.le, (hin t ht).2.le⟩
  have T0 : 0 < fullTurn := fullTurn_pos'
  have K : ∀ h1 h2 : ℝ, h1 < h2 → ¬ ∀ y ∈ Icc h1 h2, ∀ ε > 0, ∃ t ∈ Ioo (0:ℝ) ε, ∃ k : ℤ,
      (u t).im = y + k * fullTurn := by
    intro h1 h2 h12 H
    have seg : ∀ y ∈ Icc h1 h2, ((c:ℂ) + (y:ℂ) * Complex.I) ∈ closedStrip m ∩ φ ⁻¹' {p} := by
      intro y hy
      have : ∀ n : ℕ, ∃ t ∈ Ioo (0:ℝ) (min (1/((n:ℝ)+1)) 1), ∃ k : ℤ, (u t).im = y + k * fullTurn :=
        fun n => H y hy _ (lt_min (by positivity) one_pos)
      choose t ht k hk using this
      have t0 : Tendsto t atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (ht n).1⟩
        exact squeeze_zero (fun n => (ht n).1.le) (fun n => (ht n).2.le.trans (min_le_left _ _))
          tendsto_one_div_add_atTop_nhds_zero_nat
      have t1 : ∀ n, t n ∈ Ioo (0:ℝ) 1 := fun n => ⟨(ht n).1, (ht n).2.trans_le (min_le_right _ _)⟩
      set v : ℕ → ℂ := fun n => u (t n) + ((-(k n) : ℤ) : ℂ) * period with hv
      have vre : ∀ n, (v n).re = (u (t n)).re := fun n => (im_add_int _ _).2
      have vim : ∀ n, (v n).im = y := by
        intro n
        rw [hv]; simp only []
        rw [(im_add_int _ _).1, hk n]; push_cast; ring
      have vin : ∀ n, v n ∈ closedStrip m := fun n => by
        show (v n).re ∈ Icc 0 m
        rw [vre]; exact ⟨(hin _ (t1 n)).1.le, (hin _ (t1 n)).2.le⟩
      set S : Set ℂ := (fun r : ℝ => (r:ℂ) + (y:ℂ) * Complex.I) '' Icc 0 m with hS
      have cS : IsCompact S := isCompact_Icc.image (by fun_prop)
      have vS : ∀ n, v n ∈ S := fun n => ⟨(v n).re, vin n, by
        show ((v n).re : ℂ) + (y:ℂ) * Complex.I = v n
        rw [← vim n]; exact Complex.re_add_im _⟩
      obtain ⟨z, ⟨r, hr, rz⟩, σ, hσ, lim⟩ := cS.tendsto_subseq vS
      have zim : z.im = y := by rw [← rz]; simp
      have zin : z ∈ closedStrip m := by
        show z.re ∈ Icc 0 m
        rw [← rz]; simpa using hr
      have l1 : Tendsto (fun j => φ (v (σ j))) atTop (𝓝 (φ z)) :=
        (hc z zin).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨lim, Eventually.of_forall fun j => vin (σ j)⟩)
      have l2 : Tendsto (fun j => φ (v (σ j))) atTop (𝓝 p) := by
        have e : (fun j => φ (v (σ j))) = (fun s => φ (u s)) ∘ t ∘ σ := by
          funext j
          exact per_int per _ _
        rw [e]; exact hp.comp (t0.comp hσ.tendsto_atTop)
      have fz : φ z = p := tendsto_nhds_unique l1 l2
      have zre := edge z zin fz
      have : (c:ℂ) + (y:ℂ) * Complex.I = z := by rw [← zre, ← zim]; exact Complex.re_add_im _
      rw [this]; exact ⟨zin, fz⟩
    have con : IsPreconnected ((fun y : ℝ => (c:ℂ) + (y:ℂ) * Complex.I) '' Icc h1 h2) :=
      isPreconnected_Icc.image _ (by fun_prop)
    have sub := light p _ (image_subset_iff.2 seg) con
    have e := sub ⟨h1, left_mem_Icc.2 h12.le, rfl⟩ ⟨h2, right_mem_Icc.2 h12.le, rfl⟩
    exact h12.ne (by simpa using congrArg Complex.im e)
  have ivt : ∀ ε : ℝ, ε ≤ 1 → ∀ s ∈ Ioo (0:ℝ) ε, ∀ t ∈ Ioo (0:ℝ) ε, ∀ y ∈ uIcc (u s).im (u t).im,
      ∃ r ∈ Ioo (0:ℝ) ε, (u r).im = y := by
    intro ε hε s hs t ht y hy
    have sub : uIcc s t ⊆ Ioo 0 ε := ordConnected_Ioo.uIcc_subset hs ht
    have co : ContinuousOn (fun r => (u r).im) (uIcc s t) :=
      Complex.continuous_im.comp_continuousOn
        (hu.mono (sub.trans (Ioo_subset_Ioo_right hε)))
    obtain ⟨r, hr, e⟩ := intermediate_value_uIcc co hy
    exact ⟨r, sub hr, e⟩
  have near : ∃ ε ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) ε, ∀ t ∈ Ioo (0:ℝ) ε, |(u s).im - (u t).im| < fullTurn := by
    by_contra H
    push_neg at H
    refine K 0 1 one_pos fun y _ ε hε => ?_
    have e1 : min ε (1/2) ∈ Ioo (0:ℝ) 1 := ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    obtain ⟨s, hs, t, ht, big⟩ := H _ e1
    set a := (u s).im
    set b := (u t).im
    set k : ℤ := ⌈(min a b - y) / fullTurn⌉ with hk
    have k1 : min a b ≤ y + k * fullTurn := by
      have := Int.le_ceil ((min a b - y) / fullTurn)
      rw [← hk, div_le_iff₀ T0] at this; linarith
    have k2 : y + k * fullTurn ≤ max a b := by
      have := Int.ceil_lt_add_one ((min a b - y) / fullTurn)
      rw [← hk, ← sub_lt_iff_lt_add, lt_div_iff₀ T0] at this
      have w : fullTurn ≤ max a b - min a b := by rwa [max_sub_min_eq_abs, abs_sub_comm]
      linarith
    obtain ⟨r, hr, e⟩ := ivt _ e1.2.le s hs t ht (y + k * fullTurn) ⟨k1, k2⟩
    exact ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, k, e⟩
  obtain ⟨ε, hε, near⟩ := near
  have half : ε / 2 ∈ Ioo (0:ℝ) ε := ⟨half_pos hε.1, half_lt_self hε.1⟩
  set R : ℝ := |(u (ε/2)).im| + fullTurn with hR
  set Q : Set ℂ := (fun q : ℝ × ℝ => (q.1:ℂ) + (q.2:ℂ) * Complex.I) '' (Icc 0 m ×ˢ Icc (-R) R) with hQ
  have cQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have inQ : ∀ᶠ t in 𝓝[>] (0:ℝ), u t ∈ Q := by
    filter_upwards [Ioo_mem_nhdsGT hε.1] with t ht
    have t1 : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, ht.2.trans hε.2⟩
    refine ⟨((u t).re, (u t).im), ⟨⟨(hin t t1).1.le, (hin t t1).2.le⟩, abs_le.1 ?_⟩, Complex.re_add_im _⟩
    have h1 := near t ht _ half
    have h2 := abs_sub_abs_le_abs_sub (u t).im (u (ε/2)).im
    show |(u t).im| ≤ R
    rw [hR]; linarith
  have cluster : ∀ z, MapClusterPt z (𝓝[>] (0:ℝ)) u → z ∈ closedStrip m ∧ z.re = c ∧ φ z = p := by
    intro z hz
    have ne : (𝓝[>] (0:ℝ) ⊓ comap u (𝓝 z)).NeBot := by
      rw [inf_comm]; exact neBot_inf_comap_iff_map'.2 hz
    have zin : z ∈ closedStrip m := by
      have cl : IsClosed (closedStrip m) := isClosed_Icc.preimage Complex.continuous_re
      exact cl.mem_of_mapClusterPt hz hin'
    have l1 : Tendsto (fun t => φ (u t)) (𝓝[>] (0:ℝ) ⊓ comap u (𝓝 z)) (𝓝 (φ z)) :=
      (hc z zin).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_comap.mono_left inf_le_right, hin'.filter_mono inf_le_left⟩)
    have fz : φ z = p := tendsto_nhds_unique l1 (hp.mono_left inf_le_left)
    exact ⟨zin, edge z zin fz, fz⟩
  obtain ⟨z0, -, cz0⟩ := cQ.exists_mapClusterPt (le_principal_iff.2 (mem_map.2 inQ))
  have uniq : ∀ z, MapClusterPt z (𝓝[>] (0:ℝ)) u → z = z0 := by
    intro z hz
    have re : z.re = z0.re := by rw [(cluster z hz).2.1, (cluster z0 cz0).2.1]
    have sep : ∀ z1 z2 : ℂ, MapClusterPt z1 (𝓝[>] (0:ℝ)) u → MapClusterPt z2 (𝓝[>] (0:ℝ)) u →
        ¬ z1.im < z2.im := by
      intro z1 z2 c1 c2 lt
      set d := (z2.im - z1.im)/3 with hd
      have d0 : 0 < d := by rw [hd]; linarith
      refine K (z1.im + d) (z2.im - d) (by rw [hd]; linarith) fun y hy ε' hε' => ?_
      have pick : ∀ w : ℂ, MapClusterPt w (𝓝[>] (0:ℝ)) u →
          ∃ s ∈ Ioo (0:ℝ) (min ε' 1), |(u s).im - w.im| < d := by
        intro w cw
        have nb : {v : ℂ | |v.im - w.im| < d} ∈ 𝓝 w := by
          refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
          simpa using d0
        have fr := mapClusterPt_iff_frequently.1 cw _ nb
        obtain ⟨s, h1, h2⟩ := (fr.and_eventually (Ioo_mem_nhdsGT (lt_min hε' one_pos))).exists
        exact ⟨s, h2, h1⟩
      obtain ⟨s, hs, es⟩ := pick z1 c1
      obtain ⟨t, ht, et⟩ := pick z2 c2
      rw [abs_lt] at es et
      have mem : y ∈ uIcc (u s).im (u t).im :=
        Icc_subset_uIcc ⟨by linarith [hy.1, es.2], by linarith [hy.2, et.1]⟩
      obtain ⟨r, hr, e⟩ := ivt _ (min_le_right _ _) s hs t ht y mem
      exact ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, 0, by simp [e]⟩
    have im : z.im = z0.im :=
      le_antisymm (not_lt.1 (sep z0 z cz0 hz)) (not_lt.1 (sep z z0 hz cz0))
    exact Complex.ext re im
  obtain ⟨a, b, c'⟩ := cluster z0 cz0
  exact ⟨z0, a, b, c', cQ.tendsto_nhds_of_unique_mapClusterPt inQ fun z _ hz => uniq z hz⟩

set_option maxHeartbeats 1000000 in
/-- A simple arc through the annulus lifts to a crossing arc. -/
theorem arc_lift (A D : Curve) (hdis : Disjoint (innerFill A) (outerFill D)) (hA : A.start = pt 0)
    (hD : D.finish = pole) (m : ℝ) (φ : ℂ → Sph) (h : StubChart A D m φ) (b : Curve) (hb : b.Simple)
    (hin : b.openTrace ⊆ (innerFill A ∪ outerFill D)ᶜ) (hs : b.start ∈ innerFill A)
    (hf : b.finish ∈ outerFill D) :
    ∃ (y0 y1 : ℝ) (M : Curve), IGBlueprint.Lib.N77_4Band.Cross m y0 y1 M ∧ push φ M = b := by
  obtain ⟨ψ, cψ, iψ, eψ, pψ⟩ := log_chart A D m φ h hA hD
  have oU : IsOpen (openStrip m) := isOpen_Ioo.preimage Complex.continuous_re
  have conv : Convex ℝ (openStrip m) := (convex_Ioo (0:ℝ) m).linear_preimage Complex.reLm
  have dψ : DifferentiableOn ℂ ψ (openStrip m) := by
    intro u0 hu0
    set f : ℂ → ℂ := fun w => value (φ w) with hf0
    have fe : ∀ u ∈ openStrip m, f u = Complex.exp (ψ u) := fun u hu => by rw [hf0]; simp only [eψ u hu]; rfl
    have f0 : f u0 ≠ 0 := by rw [fe u0 hu0]; exact Complex.exp_ne_zero _
    have d : DifferentiableAt ℂ (fun w => Complex.log (f w / f u0) + ψ u0) u0 := by
      refine (((h.holo u0 hu0).div_const (f u0)).clog ?_).add_const _
      show f u0 / f u0 ∈ Complex.slitPlane
      rw [div_self f0]; exact Complex.one_mem_slitPlane
    refine (d.congr_of_eventuallyEq ?_).differentiableWithinAt
    have small : ∀ᶠ w in 𝓝 u0, (ψ w - ψ u0).im ∈ Ioo (-Real.pi) Real.pi := by
      have co : ContinuousAt (fun w => (ψ w - ψ u0).im) u0 :=
        Complex.continuous_im.continuousAt.comp ((cψ.continuousAt (oU.mem_nhds hu0)).sub continuousAt_const)
      refine co.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_)
      · simpa using Real.pi_pos
      · simpa using Real.pi_pos
    filter_upwards [small, oU.mem_nhds hu0] with w hw hwU
    rw [fe w hwU, fe u0 hu0, ← Complex.exp_sub, Complex.log_exp hw.1 hw.2.le]; ring
  have opψ : ∀ s ⊆ openStrip m, IsOpen s → IsOpen (ψ '' s) := by
    rcases (dψ.analyticOnNhd oU).is_constant_or_isOpen conv.isPreconnected with ⟨w, hw⟩ | h'
    · have h1 : ((m/2 : ℝ) : ℂ) ∈ openStrip m := by
        show ((m/2 : ℝ) : ℂ).re ∈ Ioo 0 m
        simp only [Complex.ofReal_re]; exact ⟨half_pos h.pos, half_lt_self h.pos⟩
      have h2 := add_period_mem 1 h1
      have e := iψ h1 h2 (by rw [hw _ h1, hw _ h2])
      have := congrArg Complex.im e
      rw [(im_add_int _ _).1] at this
      push_cast at this
      linarith [fullTurn_pos']
    · exact h'
  set g := Function.invFunOn ψ (openStrip m) with hg
  have gl : ∀ u ∈ openStrip m, g (ψ u) = u := fun u hu => iψ.leftInvOn_invFunOn hu
  have gcont : ContinuousOn g (ψ '' openStrip m) := by
    rintro w ⟨u, hu, rfl⟩
    refine ContinuousAt.continuousWithinAt (fun V hV => ?_)
    rw [gl u hu] at hV
    obtain ⟨W, hW, oW, uW⟩ := mem_nhds_iff.1 (inter_mem hV (oU.mem_nhds hu))
    refine mem_map.2 (mem_of_superset ((opψ W (hW.trans inter_subset_right) oW).mem_nhds ⟨u, uW, rfl⟩) ?_)
    rintro _ ⟨v, hv, rfl⟩
    show g (ψ v) ∈ V
    rw [gl v (hW hv).2]; exact (hW hv).1
  set β : ℝ → ℂ := fun t => value (b.run t) with hβ
  have bin : ∀ t ∈ Ioo (0:ℝ) 1, b.run t = pt (β t) ∧ β t ≠ 0 ∧ ∃ u ∈ openStrip m, Complex.exp (ψ u) = β t := by
    intro t ht
    have : b.run t ∈ φ '' openStrip m := h.onto ▸ hin ⟨t, ht, rfl⟩
    obtain ⟨u, hu, e⟩ := this
    have v : β t = Complex.exp (ψ u) := by rw [hβ]; simp only [← e, eψ u hu]; rfl
    exact ⟨by rw [← e, eψ u hu, v], v ▸ Complex.exp_ne_zero _, u, hu, v.symm⟩
  have br := N17_2Window.continuous_run b
  have βc : ContinuousOn β (Ioo 0 1) := by
    intro t ht
    have e := (bin t ht).1
    have v : ContinuousAt value (b.run t) := by
      rw [e]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact (v.comp br.continuousAt).continuousWithinAt
  obtain ⟨L, cL, eL⟩ : ∃ L : ℝ → ℂ, ContinuousOn L (Ioo 0 1) ∧ ∀ t ∈ Ioo (0:ℝ) 1, Complex.exp (L t) = β t := by
    have c2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
    have : ContractibleSpace (Ioo (0:ℝ) 1) := (convex_Ioo (0:ℝ) 1).contractibleSpace ⟨1/2, c2⟩
    have : LocallyPathConnectedSpace (Ioo (0:ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
    let f : C(Ioo (0:ℝ) 1, {z : ℂ // z ≠ 0}) :=
      ⟨fun t => ⟨β t, (bin t t.2).2.1⟩, (continuousOn_iff_continuous_restrict.1 βc).subtype_mk _⟩
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨1/2, c2⟩
      (Complex.log (β (1/2))) (Subtype.ext (Complex.exp_log (bin _ c2).2.1))
    classical
    refine ⟨fun t => if ht : t ∈ Ioo (0:ℝ) 1 then F ⟨t, ht⟩ else 0, ?_, fun t ht => ?_⟩
    · rw [continuousOn_iff_continuous_restrict]
      refine F.continuous.congr fun t => ?_
      show F t = dite _ _ _
      rw [dif_pos t.2]
    · simp only [dif_pos ht]
      exact congrArg Subtype.val (congrFun hF ⟨t, ht⟩)
  have Lmem : ∀ t ∈ Ioo (0:ℝ) 1, L t ∈ ψ '' openStrip m := by
    intro t ht
    obtain ⟨u, hu, e⟩ := (bin t ht).2.2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((eL t ht).trans e.symm)
    refine ⟨_, add_period_mem k hu, ?_⟩
    have pk : ∀ n : ℤ, ψ (u + (n : ℂ) * period) = ψ u + (n : ℂ) * period := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := pψ _ (add_period_mem n hu)
        rw [ih] at this
        push_cast at this ⊢
        rw [show u + ((n : ℂ) + 1) * period = u + (n : ℂ) * period + period by ring, this]
        ring
      | pred n ih =>
        have := pψ _ (add_period_mem (-(n : ℤ) - 1) hu)
        rw [show u + ((-(n : ℤ) - 1 : ℤ) : ℂ) * period + period = u + ((-(n : ℤ) : ℤ) : ℂ) * period by
          push_cast; ring, ih] at this
        push_cast at this ⊢
        linear_combination -this
    rw [pk, hk, period]
    simp only [fullTurn]
    push_cast; ring
  set u : ℝ → ℂ := fun t => g (L t) with hu0
  have uin : ∀ t ∈ Ioo (0:ℝ) 1, u t ∈ openStrip m ∧ φ (u t) = b.run t := by
    intro t ht
    obtain ⟨v, hv, e⟩ := Lmem t ht
    have uv : u t = v := by rw [hu0]; simp only [← e, gl v hv]
    refine ⟨uv ▸ hv, ?_⟩
    rw [uv, eψ v hv, e, eL t ht, ← (bin t ht).1]
  have uc : ContinuousOn u (Ioo 0 1) := gcont.comp cL Lmem
  have fillc : ∀ (E : Curve) (q : Sph), IsClosed ((connectedComponentIn E.traceᶜ q)ᶜ : Set Sph) := fun E q =>
    (trace_closed E).isOpen_compl.connectedComponentIn.isClosed_compl
  have outW : ∀ z ∈ openStrip m, φ z ∉ innerFill A ∧ φ z ∉ outerFill D := by
    intro z hz
    have : φ z ∈ (innerFill A ∪ outerFill D)ᶜ := h.onto ▸ mem_image_of_mem φ hz
    exact ⟨fun a => this (Or.inl a), fun a => this (Or.inr a)⟩
  have l0 : Tendsto (fun t => φ (u t)) (𝓝[>] 0) (𝓝 b.start) := by
    refine (br.tendsto 0 |>.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact (uin t ht).2.symm
  have flip : ∀ t ∈ Ioo (0:ℝ) 1, 1 - t ∈ Ioo (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have l1 : Tendsto (fun t => φ (u (1 - t))) (𝓝[>] 0) (𝓝 b.finish) := by
    have : Tendsto (fun t : ℝ => b.run (1 - t)) (𝓝 0) (𝓝 (b.run 1)) := by
      have c : Continuous fun t : ℝ => b.run (1 - t) := br.comp (by fun_prop)
      simpa only [sub_zero] using c.tendsto 0
    refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact (uin _ (flip t ht)).2.symm
  have cases3 : ∀ z ∈ closedStrip m, z.re = 0 ∨ z.re = m ∨ z ∈ openStrip m := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with e | a
    · exact Or.inl e.symm
    rcases eq_or_lt_of_le hz.2 with e | b'
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr ⟨a, b'⟩)
  obtain ⟨z0, -, r0, f0, t0⟩ := edge_limit (c := 0) h.cont h.periodic h.light u uc (fun t ht => (uin t ht).1)
    b.start l0 (fun z hz e => by
      rcases cases3 z hz with c | c | c
      · exact c
      · have : φ z ∈ frontier (outerFill D) := h.right ▸ mem_image_of_mem φ (show z ∈ {z : ℂ | z.re = m} from c)
        have o : b.start ∈ outerFill D := e ▸ (fillc D (pt 0)).frontier_subset this
        exact absurd o (Set.disjoint_left.1 hdis hs)
      · exact absurd (e ▸ hs) (outW z c).1)
  obtain ⟨z1, -, r1, f1, t1⟩ := edge_limit (c := m) h.cont h.periodic h.light (fun t => u (1 - t))
    (uc.comp (continuous_const.sub continuous_id).continuousOn flip) (fun t ht => (uin _ (flip t ht)).1)
    b.finish l1 (fun z hz e => by
      rcases cases3 z hz with c | c | c
      · have : φ z ∈ frontier (innerFill A) := h.left ▸ mem_image_of_mem φ (show z ∈ {z : ℂ | z.re = 0} from c)
        have o : b.finish ∈ innerFill A := e ▸ (fillc A pole).frontier_subset this
        exact absurd hf (Set.disjoint_left.1 hdis o)
      · exact c
      · exact absurd (e ▸ hf) (outW z c).2)
  have t1' : Tendsto u (𝓝[<] 1) (𝓝 z1) := by
    have fl : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have c : Continuous fun t : ℝ => 1 - t := by fun_prop
        exact (c.tendsto' 1 0 (sub_self 1)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 (show t < 1 from ht)
    refine (t1.comp fl).congr fun t => ?_
    simp [Function.comp]
  set v : ℝ → ℂ := extendFrom (Ioo 0 1) u with hv
  have vc : ContinuousOn v (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo uc t0 t1'
  have v0 : v 0 = z0 := eq_lim_at_left_extendFrom_Ioo zero_lt_one t0
  have v1 : v 1 = z1 := eq_lim_at_right_extendFrom_Ioo zero_lt_one t1'
  have vi : ∀ t ∈ Ioo (0:ℝ) 1, v t = u t := fun t ht => extendFrom_extends uc t ht
  have split3 : ∀ t ∈ unitInterval, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0:ℝ) 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with e | a
    · exact Or.inl e.symm
    rcases eq_or_lt_of_le ht.2 with e | b'
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr ⟨a, b'⟩)
  have vre : ∀ t ∈ unitInterval, (t = 0 → (v t).re = 0) ∧ (t = 1 → (v t).re = m) ∧
      (t ∈ Ioo (0:ℝ) 1 → (v t).re ∈ Ioo 0 m) := by
    intro t _
    refine ⟨fun e => ?_, fun e => ?_, fun ht => ?_⟩
    · rw [e, v0]; exact r0
    · rw [e, v1]; exact r1
    · rw [vi t ht]; exact (uin t ht).1
  have vS : ∀ t ∈ unitInterval, v t ∈ closedStrip m := by
    intro t ht
    show (v t).re ∈ Icc 0 m
    rcases split3 t ht with e | e | e
    · rw [(vre t ht).1 e]; exact ⟨le_rfl, h.pos.le⟩
    · rw [(vre t ht).2.1 e]; exact ⟨h.pos.le, le_rfl⟩
    · exact Ioo_subset_Icc_self ((vre t ht).2.2 e)
  have φv : EqOn (fun t => φ (v t)) b.run unitInterval := by
    intro t ht
    show φ (v t) = b.run t
    rcases split3 t ht with e | e | e
    · rw [e, v0]; exact f0
    · rw [e, v1]; exact f1
    · rw [vi t e]; exact (uin t e).2
  have vinj : InjOn v unitInterval := by
    intro s hs' t ht e
    exact hb hs' ht (by rw [← φv hs', ← φv ht]; exact congrArg φ e)
  set F : ℝ → Sph := fun t => pt (v t) with hF
  have Fc : ContinuousOn F unitInterval := OnePoint.continuous_coe.comp_continuousOn vc
  have Fi : InjOn F unitInterval := fun s hs' t ht e => vinj hs' ht (OnePoint.coe_injective e)
  set M : Curve := Curve.ofFun F with hM
  have Ms : M.Simple := IGBlueprint.Lib.N77_4Narrow.simple_ofFun Fc Fi
  have M0 : M.start = pt (v 0) := N4_3Rep.start_ofFun Fc
  have M1 : M.finish = pt (v 1) := IGBlueprint.Lib.N77_4Narrow.finish_ofFun Fc
  have Mt : M.trace = F '' unitInterval := N30_2Trace.trace_ofFun Fc
  refine ⟨z0.im, z1.im, M, ⟨Ms, ?_, ?_, ?_⟩, ?_⟩
  · rw [M0, v0]; congr 1
    exact Complex.ext (by simp [r0]) (by simp)
  · rw [M1, v1]; congr 1
    exact Complex.ext (by simp [r1]) (by simp)
  · rw [openTrace_simple Ms, Mt, M0, M1]
    rintro _ ⟨⟨t, ht, rfl⟩, ne⟩
    rcases split3 t ht with e | e | e
    · exact absurd (Or.inl (by rw [e])) ne
    · exact absurd (Or.inr (by rw [e]; rfl)) ne
    · exact ⟨v t, (vre t ht).2.2 e, rfl⟩
  · have c2 : ContinuousOn (fun z => φ (value z)) (F '' unitInterval) := by
      refine (push_cont h.cont).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨v t, vS t ht, rfl⟩
    show (Curve.ofFun F).map (fun z => φ (value z)) = b
    rw [IGBlueprint.Lib.N77_4Narrow.map_ofFun Fc c2]
    exact (IGBlueprint.Lib.N77_4Narrow.ofFun_congr φv).trans (IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq b)

/-- OPEN. The winding `j` and the two tips fix the end heights of the first arc up to one period. -/
theorem same_heights (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ)
    (φ : ℂ → Sph) (h : StubChart A D m φ) (B C B' C' : Ribbon) (hBC : ribbonPair B C A D j)
    (hBC' : ribbonPair B' C' A D j) (M M' : Curve) (y0 y1 y0' y1' : ℝ)
    (hM : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 M) (hM' : IGBlueprint.Lib.N77_4Band.Cross m y0' y1' M')
    (e : push φ M = B.model) (e' : push φ M' = B'.model) :
    ∃ k : ℤ, y0' = y0 + k * fullTurn ∧ y1' = y1 + k * fullTurn := by
  obtain ⟨hB, -, -, -, -, -, hen, hex, E, F, -, -, -, -, hk⟩ := hBC
  obtain ⟨hB', -, -, -, -, -, hen', hex', E', F', -, -, -, -, hk'⟩ := hBC'
  obtain ⟨-, -, -, -, -, hst, hfin, -⟩ := hB
  obtain ⟨-, -, -, -, -, hst', hfin', -⟩ := hB'
  have S : ∀ X Y : Curve, keepsStubs A D j (X, Y) → IGBlueprint.Lib.N77_4SameHeights.Stubs A D j X :=
    fun X Y hXY => ⟨hXY.1, hXY.2.1, hXY.2.2.1, hXY.2.2.2.1, hXY.2.2.2.2.2.2.1,
      IGBlueprint.Lib.N77_4Stubs.hasLog_of_lifts _ _ hXY.2.2.2.2.2.2.2.1.1 hXY.2.2.2.2.2.2.2.1.2⟩
  exact IGBlueprint.Lib.N77_4SameHeights.same_heights A D j (stubs_disjoint hdis) m φ h.pos h.cont h.left h.right
    h.light h.turn (inner_tip_unique A D m φ h) (outer_tip_unique A D m φ h) B.model B'.model M M' y0 y1 y0' y1'
    hM hM' e e' (hst.trans hen).symm (hfin.trans hex) (hst'.trans hen').symm (hfin'.trans hex') (S _ _ hk) (S _ _ hk')

/-- Of two disjoint walls, the one which is lower on the left is lower on the right. -/
theorem wall_order {m a0 a1 b0 b1 : ℝ} {f g : ℝ → ℂ} (hm : 0 < m) (hf : IGBlueprint.Lib.N77_4Band.Wall m a0 a1 f)
    (hg : IGBlueprint.Lib.N77_4Band.Wall m b0 b1 g) (hd : Disjoint (range f) (range g)) (l : a0 < b0) : a1 < b1 := by
  rcases lt_trichotomy a1 b1 with h | h | h
  · exact h
  · have p : (m : ℂ) + (a1 : ℂ) * Complex.I ∈ range f := (hf.right _ (by simp)).2 (by simp)
    have q : (m : ℂ) + (a1 : ℂ) * Complex.I ∈ range g := (hg.right _ (by simp)).2 (by simp [h])
    exact (hd.le_bot ⟨p, q⟩).elim
  · have far : ∀ {c0 c1 : ℝ} {k : ℝ → ℂ}, IGBlueprint.Lib.N77_4Band.Wall m c0 c1 k → ∀ t, m < (k t).re →
        (k t).im = c1 := fun hk t ht => (hk.right _ ht.le).1 (mem_range_self t)
    have s := (IGBlueprint.Lib.N77_4Chain.lines_lower hg.proper hf.proper hd.symm m b1 a1 (far hg) (far hf) h).2.2.1
    have q : (b0 : ℂ) * Complex.I ∈ range g := (hg.left _ (by simp)).2 (by simp)
    have u : (b0 : ℂ) * Complex.I ∈ IGBlueprint.Lib.N29_1.upSet f := hf.up_left (by simp) (by simpa using l)
    exact (hf.disj.le_bot ⟨u, s q⟩).elim

/-- OPEN. The order of the lifted sphere paths puts a translate of the second strip arc between the first one and
its next translate. -/
theorem order_strip (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ)
    (φ : ℂ → Sph) (h : StubChart A D m φ) (E F M N : Curve) (hE : E.trace ⊆ innerFill A)
    (hF : F.trace ⊆ outerFill D) (y0 y1 z0 z1 : ℝ) (hM : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 M)
    (hN : IGBlueprint.Lib.N77_4Band.Cross m z0 z1 N) (hE0 : E.finish = (push φ N).start)
    (hF0 : F.start = (push φ N).finish) (hd : Disjoint (push φ M).openTrace (push φ N).openTrace)
    (hk : keepsStubs A D j ((A.join (push φ M)).join D, (E.join (push φ N)).join F))
    (M0 : (push φ M).start = A.finish) (M1 : (push φ M).finish = D.start) :
    ∃ k : ℤ, StripPair m y0 y1 M (shiftArc k N) (z0 + k * fullTurn) (z1 + k * fullTurn) := by
  have trace : ∀ (c0 c1 : ℝ) (Y : Curve), IGBlueprint.Lib.N77_4Band.Cross m c0 c1 Y →
      (push φ Y).trace = (fun z => φ (value z)) '' Y.trace := by
    intro c0 c1 Y hY
    have hr : ContinuousOn Y.run unitInterval := (N17_2Window.continuous_run Y).continuousOn
    have c : ContinuousOn (fun z => φ (value z)) (Y.run '' unitInterval) :=
      (push_cont h.cont).mono (cross_trace h.pos hY)
    have e : push φ Y = Curve.ofFun ((fun z => φ (value z)) ∘ Y.run) := by
      show Y.map (fun z => φ (value z)) = _
      rw [← IGBlueprint.Lib.N77_4Narrow.map_ofFun hr c, IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq]
    rw [e, IGBlueprint.Lib.N5_2.trace_ofFun (c.comp hr (mapsTo_image _ _)), image_comp]
    rfl
  have iA : A.trace ⊆ innerFill A := fun z hz h => connectedComponentIn_subset _ _ h hz
  have iD : D.trace ⊆ outerFill D := fun z hz h => connectedComponentIn_subset _ _ h hz
  have Af : A.finish ∈ innerFill A := iA ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have Ds : D.start ∈ outerFill D := iD ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have Ns : (push φ N).start ∈ innerFill A := hE0 ▸ hE ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have Nf : (push φ N).finish ∈ outerFill D := hF0 ▸ hF ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have j2 : (E.join (push φ N)).finish = F.start := by
    rw [hF0, ← IGBlueprint.Lib.N1_1J.joinC_eq_join hE0]
    exact IGBlueprint.Lib.N27_1.PrefixState.finish_joinC hE0
  have tr : ((E.join (push φ N)).join F).trace = E.trace ∪ (push φ N).trace ∪ F.trace := by
    have t1 : ∀ a b : Curve, a.finish = b.start → (a.join b).trace = a.trace ∪ b.trace := fun a b e => by
      rw [← IGBlueprint.Lib.N1_1J.joinC_eq_join e]
      exact IGBlueprint.Lib.N27_1.PrefixState.trace_joinC e
    rw [t1 _ _ j2, t1 _ _ hE0]
  have xs : (push φ N).start ∈ ((E.join (push φ N)).join F).trace := by
    rw [tr]; exact Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have xf : (push φ N).finish ∈ ((E.join (push φ N)).join F).trace := by
    rw [tr]; exact Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  obtain ⟨-, -, -, -, nA, nD, -, -⟩ := hk
  have inner : ∀ (c : Curve) (x : Sph), x ∈ c.trace → x ≠ c.start → x ≠ c.finish → x ∈ c.openTrace := by
    rintro c _ ⟨t, ht, rfl⟩ a b
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => a ?_, lt_of_le_of_ne ht.2 fun e => b ?_⟩, rfl⟩
    · rw [← e]; rfl
    · rw [e]; rfl
  have key : ∀ (d0 d1 : ℝ) (X : Curve), IGBlueprint.Lib.N77_4Band.Cross m d0 d1 X → push φ X = push φ M →
      ∀ (c0 c1 : ℝ) (Y : Curve), IGBlueprint.Lib.N77_4Band.Cross m c0 c1 Y → push φ Y = push φ N →
      d0 ≠ c0 ∧ Disjoint (range (IGBlueprint.Lib.N77_4Band.lineOf X))
        (range (IGBlueprint.Lib.N77_4Band.lineOf Y)) := by
    intro d0 d1 X hX eX c0 c1 Y hY eY
    have X0 : A.finish = φ ((d0 : ℂ) * Complex.I) := by rw [← M0, ← eX]; exact (push_ends A D m φ h d0 d1 X hX).1
    have X1 : D.start = φ ((m : ℂ) + (d1 : ℂ) * Complex.I) := by
      rw [← M1, ← eX]; exact (push_ends A D m φ h d0 d1 X hX).2
    have Y0 : (push φ N).start = φ ((c0 : ℂ) * Complex.I) := by rw [← eY]; exact (push_ends A D m φ h c0 c1 Y hY).1
    have Y1 : (push φ N).finish = φ ((m : ℂ) + (c1 : ℂ) * Complex.I) := by
      rw [← eY]; exact (push_ends A D m φ h c0 c1 Y hY).2
    have n0 : d0 ≠ c0 := fun e => nA (by rw [X0, e, ← Y0]; exact xs)
    have n1 : d1 ≠ c1 := fun e => nD (by rw [X1, e, ← Y1]; exact xf)
    refine ⟨n0, ?_⟩
    rw [(IGBlueprint.Lib.N77_4Band.line_of h.pos hX).range_eq, (IGBlueprint.Lib.N77_4Band.line_of h.pos hY).range_eq]
    have mem : ∀ (e0 e1 : ℝ) (Z : Curve), IGBlueprint.Lib.N77_4Band.Cross m e0 e1 Z → ∀ z : ℂ, pt z ∈ Z.trace →
        z = (e0 : ℂ) * Complex.I ∨ z = (m : ℂ) + (e1 : ℂ) * Complex.I ∨ z.re ∈ Ioo 0 m := by
      intro e0 e1 Z hZ z hz
      rcases hZ.mem hz with e | e | ⟨w, hw, e⟩
      · exact Or.inl (OnePoint.coe_injective e)
      · exact Or.inr (Or.inl (OnePoint.coe_injective e))
      · exact Or.inr (Or.inr (OnePoint.coe_injective e ▸ hw))
    have hm := h.pos
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases hz with (⟨l, i⟩ | t) | ⟨r, i⟩ <;> rcases hz' with (⟨l', i'⟩ | t') | ⟨r', i'⟩
    · exact n0 (i.symm.trans i')
    · rcases mem c0 c1 Y hY z t' with e | e | e
      · exact n0 (by rw [← i, e]; simp)
      · rw [e] at l; simp at l; linarith
      · exact absurd e.1 (not_lt.2 l)
    · linarith
    · rcases mem d0 d1 X hX z t with e | e | e
      · exact n0 (by rw [← i', e]; simp)
      · rw [e] at l'; simp at l'; linarith
      · exact absurd e.1 (not_lt.2 l')
    · rcases mem d0 d1 X hX z t with e | e | e
      · rcases mem c0 c1 Y hY z t' with f | f | f
        · exact n0 (by simpa using congrArg Complex.im (e.symm.trans f))
        · have := congrArg Complex.re (e.symm.trans f); simp at this; linarith
        · rw [e] at f; simp at f
      · rcases mem c0 c1 Y hY z t' with f | f | f
        · have := congrArg Complex.re (e.symm.trans f); simp at this; linarith
        · exact n1 (by simpa using congrArg Complex.im (e.symm.trans f))
        · rw [e] at f; simp at f
      · have out : φ z ∉ innerFill A ∪ outerFill D := by
          have : φ z ∈ φ '' openStrip m := ⟨z, e, rfl⟩
          rwa [h.onto] at this
        have mX : φ z ∈ (push φ M).openTrace := by
          refine inner _ _ ?_ (fun q => out (Or.inl (by rw [q, M0]; exact Af)))
            (fun q => out (Or.inr (by rw [q, M1]; exact Ds)))
          rw [← eX, trace d0 d1 X hX]; exact ⟨pt z, t, rfl⟩
        have mY : φ z ∈ (push φ N).openTrace := by
          refine inner _ _ ?_ (fun q => out (Or.inl (by rw [q]; exact Ns))) (fun q => out (Or.inr (by rw [q]; exact Nf)))
          rw [← eY, trace c0 c1 Y hY]; exact ⟨pt z, t', rfl⟩
        exact hd.le_bot ⟨mX, mY⟩
    · rcases mem d0 d1 X hX z t with e | e | e
      · rw [e] at r'; simp at r'; linarith
      · exact n1 (by rw [← i', e]; simp)
      · exact absurd e.2 (not_lt.2 r')
    · linarith
    · rcases mem c0 c1 Y hY z t' with e | e | e
      · rw [e] at r; simp at r; linarith
      · exact n1 (by rw [← i, e]; simp)
      · exact absurd e.2 (not_lt.2 r)
    · exact n1 (i.symm.trans i')
  have T0 := fullTurn_pos'
  set k : ℤ := ⌊(y0 - z0) / fullTurn⌋ + 1 with hk'
  have sN := fun n : ℤ => shift_facts A D m φ h z0 z1 n N hN
  have ne : ∀ n : ℤ, y0 ≠ z0 + n * fullTurn := fun n => (key y0 y1 M hM rfl _ _ _ (sN n).1 (sN n).2).1
  have lo : y0 < z0 + k * fullTurn := by
    have h1 : (y0 - z0) / fullTurn < k := by rw [hk']; push_cast; exact Int.lt_floor_add_one _
    rw [div_lt_iff₀ T0] at h1
    linarith
  have hi : z0 + k * fullTurn < y0 + fullTurn := by
    have h1 : ((k - 1 : ℤ) : ℝ) ≤ (y0 - z0) / fullTurn := by
      rw [hk', add_sub_cancel_right]; exact Int.floor_le _
    rw [le_div_iff₀ T0] at h1
    push_cast at h1
    refine lt_of_le_of_ne (by linarith) fun e => ne (k - 1) ?_
    push_cast
    linarith
  have wM := (IGBlueprint.Lib.N77_4Band.line_of h.pos hM).wall h.pos
  have wN := (IGBlueprint.Lib.N77_4Band.line_of h.pos (sN k).1).wall h.pos
  have d1 := (key y0 y1 M hM rfl _ _ _ (sN k).1 (sN k).2).2
  have d2 : Disjoint (range (IGBlueprint.Lib.N77_4Band.lineOf (shiftArc k N)))
      (range (fun t => IGBlueprint.Lib.N77_4Band.lineOf M t + (fullTurn : ℂ) * Complex.I)) := by
    have s1 := shift_facts A D m φ h y0 y1 1 M hM
    have d := (key _ _ _ s1.1 s1.2 _ _ _ (sN k).1 (sN k).2).2
    refine disjoint_left.2 fun z hz ⟨t, ht⟩ => d.le_bot ⟨?_, hz⟩
    have hw : IGBlueprint.Lib.N77_4Band.lineOf M t ∈ IGBlueprint.Lib.N77_4Band.extSet m y0 y1 M := by
      rw [← (IGBlueprint.Lib.N77_4Band.line_of h.pos hM).range_eq]; exact mem_range_self t
    rw [(IGBlueprint.Lib.N77_4Band.line_of h.pos s1.1).range_eq, ← ht]
    have re : (IGBlueprint.Lib.N77_4Band.lineOf M t + (fullTurn : ℂ) * Complex.I).re =
        (IGBlueprint.Lib.N77_4Band.lineOf M t).re := by simp
    have im : (IGBlueprint.Lib.N77_4Band.lineOf M t + (fullTurn : ℂ) * Complex.I).im =
        (IGBlueprint.Lib.N77_4Band.lineOf M t).im + fullTurn := by simp
    rcases hw with (⟨l, i⟩ | q) | ⟨r, i⟩
    · exact Or.inl (Or.inl ⟨by rw [re]; exact l, by rw [im, i]; push_cast; ring⟩)
    · refine Or.inl (Or.inr ?_)
      have tm : (shiftArc 1 M).trace = (OnePoint.map fun w => w + ((1 : ℤ) : ℂ) * period) '' M.trace :=
        (map_facts (Homeomorph.addRight (((1 : ℤ) : ℂ) * period)).onePointCongr M).2.2.1
      have ep : ((1 : ℤ) : ℂ) * period = (fullTurn : ℂ) * Complex.I := by simp [period]
      show pt _ ∈ (shiftArc 1 M).trace
      rw [tm]
      exact ⟨_, q, by rw [ep]; rfl⟩
    · exact Or.inr ⟨by rw [re]; exact r, by rw [im, i]; push_cast; ring⟩
  refine ⟨k, hM, (sN k).1, lo, wall_order h.pos wM wN d1 lo, hi,
    wall_order h.pos wN (wM.shift fullTurn) d2 hi, d1, d2⟩

/-- OPEN. Tubes of the strip about a strip pair, pushed to the sphere, are full ribbons (`N77_4Band.two_tubes`). -/
theorem strip_ribbons (A D : Curve) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ) (φ : ℂ → Sph)
    (h : StubChart A D m φ) (a0 a1 b0 b1 : ℝ) (M N : Curve) (h1 : StripPair m a0 a1 M N b0 b1) :
    ∃ B C : Ribbon, B.valid ∧ C.valid ∧ ribbonFull B (A.trace ∪ D.trace) ∧
      ribbonFull C (A.trace ∪ D.trace) ∧ Disjoint B.outer C.outer ∧
      Disjoint (B.outer ∪ C.outer) (A.trace ∪ D.trace) ∧ B.entry = (push φ M).start ∧
      B.exit = (push φ M).finish ∧ C.entry = (push φ N).start ∧ C.exit = (push φ N).finish ∧
      B.model = push φ M ∧ C.model = push φ N := by
  exact IGBlueprint.Lib.N77_4StripRibbons.strip_ribbons A D hdis m φ h.pos h.cont h.periodic h.onto h.deck
    h.left h.right h.light h.holo a0 a1 b0 b1 M N h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
    h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2

/-- A raw parametrisation of `ofFun F`. -/
theorem raw_of {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    ∃ q : RawCurve, (∀ u : unitInterval, q u = F u) ∧ Curve.ofFun F = Curve.ofRaw q := by
  let q : RawCurve := ⟨fun u : unitInterval => F u, hF.restrict⟩
  refine ⟨q, fun _ => rfl, ?_⟩
  unfold Curve.ofFun
  have sp := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u = F u) ⟨q, fun _ => rfl⟩
  congr 1
  exact ContinuousMap.ext fun u => sp u

/-- A point whose set of parameters is an interval is visited once. -/
theorem visits_once {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (h01 : F 0 ≠ F 1) {x : Sph} {t0 : ℝ}
    (ht0 : t0 ∈ unitInterval) (h0 : F t0 = x)
    (hc : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, F a = x → F b = x → ∀ t, a ≤ t → t ≤ b → F t = x) :
    (Curve.ofFun F).visits x = 1 := by
  obtain ⟨q, hq, e⟩ := raw_of hF
  have hL : 0 < Curve.clock q 1 := IGBlueprint.Lib.N15_1.clock_pos_of (by rw [hq, hq]; exact h01)
  have key : ∀ a b : unitInterval, a ≤ b → q a = x → q b = x →
      IGBlueprint.Lib.N4_3Rep.Phi q a = IGBlueprint.Lib.N4_3Rep.Phi q b := by
    intro a b hab ha hb
    have c := IGBlueprint.Lib.N1_1.clock_eq_of_const q hab (fun t a1 b1 => by
      rw [ha, hq]
      exact hc a a.2 b b.2 ((hq a).symm.trans ha) ((hq b).symm.trans hb) t a1 b1)
    unfold IGBlueprint.Lib.N4_3Rep.Phi; rw [c]
  have one : ∀ s : unitInterval, q s = x →
      IGBlueprint.Lib.N4_3Rep.Phi q s = IGBlueprint.Lib.N4_3Rep.Phi q ⟨t0, ht0⟩ := by
    intro s hs
    rcases le_total s ⟨t0, ht0⟩ with l | l
    · exact key _ _ l hs ((hq _).trans h0)
    · exact (key _ _ l ((hq _).trans h0) hs).symm
  rw [e, Curve.visits, encard_eq_one]
  refine ⟨(IGBlueprint.Lib.N4_3Rep.Phi q ⟨t0, ht0⟩ : ℝ), ?_⟩
  ext v
  constructor
  · rintro ⟨hv, ev⟩
    obtain ⟨t, ht⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj q hL ⟨v, hv⟩
    have r := IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL t
    rw [ht] at r
    rw [mem_singleton_iff, ← one t (r.symm.trans ev), ht]
  · rintro rfl
    exact ⟨(IGBlueprint.Lib.N4_3Rep.Phi q ⟨t0, ht0⟩).2,
      (IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL ⟨t0, ht0⟩).trans ((hq _).trans h0)⟩

/-- Conversely the parameters of a point visited once form an interval. -/
theorem between_of_visits {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (h01 : F 0 ≠ F 1) {x : Sph}
    (h : (Curve.ofFun F).visits x = 1) :
    ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, F a = x → F b = x → ∀ t, a ≤ t → t ≤ b → F t = x := by
  obtain ⟨q, hq, e⟩ := raw_of hF
  have hL : 0 < Curve.clock q 1 := IGBlueprint.Lib.N15_1.clock_pos_of (by rw [hq, hq]; exact h01)
  intro a ha b hb fa fb t l1 l2
  rw [e, Curve.visits, encard_eq_one] at h
  obtain ⟨u, hu⟩ := h
  have mem : ∀ s : unitInterval, F s = x → (IGBlueprint.Lib.N4_3Rep.Phi q s : ℝ) = u := by
    intro s fs
    have : (IGBlueprint.Lib.N4_3Rep.Phi q s : ℝ) ∈ (Curve.ofRaw q).times x :=
      ⟨(IGBlueprint.Lib.N4_3Rep.Phi q s).2, (IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL s).trans ((hq s).trans fs)⟩
    rw [hu] at this; exact this
  have ab : IGBlueprint.Lib.N4_3Rep.Phi q ⟨a, ha⟩ = IGBlueprint.Lib.N4_3Rep.Phi q ⟨b, hb⟩ :=
    Subtype.ext ((mem ⟨a, ha⟩ fa).trans (mem ⟨b, hb⟩ fb).symm)
  have ht : t ∈ unitInterval := ⟨ha.1.trans l1, l2.trans hb.2⟩
  have c := IGBlueprint.Lib.N1_1.const_of_Phi_eq hL (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (l1.trans l2) ab
    (t := ⟨t, ht⟩) ⟨l1, l2⟩
  rw [hq, hq] at c; exact c.trans fa

/-- A value taken only at one end of the parametrisation is taken only at that end of the curve. -/
theorem run_only_end {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (h01 : F 0 ≠ F 1) {x : Sph} {c : ℝ}
    (hc : c = 0 ∨ c = 1) (h : ∀ t ∈ unitInterval, F t = x → t = c) :
    ∀ u ∈ unitInterval, (Curve.ofFun F).run u = x → u = c := by
  obtain ⟨q, hq, e⟩ := raw_of hF
  have hL : 0 < Curve.clock q 1 := IGBlueprint.Lib.N15_1.clock_pos_of (by rw [hq, hq]; exact h01)
  intro u hu eu
  obtain ⟨t, ht⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj q hL ⟨u, hu⟩
  have r := IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL t
  rw [ht, ← e] at r
  have tc : (t : ℝ) = c := h t t.2 ((hq t).symm.trans (r.symm.trans eu))
  rcases hc with rfl | rfl
  · have t0 : t = 0 := Subtype.ext tc
    rw [t0, IGBlueprint.Lib.N4_3Rep.Phi_zero q hL] at ht
    exact (congrArg Subtype.val ht).symm
  · have t1 : t = 1 := Subtype.ext tc
    rw [t1, IGBlueprint.Lib.N4_3Rep.Phi_one q hL] at ht
    exact (congrArg Subtype.val ht).symm

/-- Reversal of a join. No simplicity is needed. -/
theorem join_reverse {X Y : Curve} (h : X.finish = Y.start) : (X.join Y).rev = Y.rev.join X.rev := by
  have cX : ContinuousOn X.run unitInterval := (N17_2Window.continuous_run X).continuousOn
  have cY : ContinuousOn Y.run unitInterval := (N17_2Window.continuous_run Y).continuousOn
  have rX : ContinuousOn (fun u => X.run (1 - u)) unitInterval :=
    ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  have rY : ContinuousOn (fun u => Y.run (1 - u)) unitInterval :=
    ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  have eX : X = Curve.ofFun X.run := (IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq X).symm
  have eY : Y = Curve.ofFun Y.run := (IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq Y).symm
  have j : X.join Y = Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.cat X.run Y.run) := by
    conv_lhs => rw [eX, eY]
    exact IGBlueprint.Lib.N77_4Stubs.join_fun cX cY (h : X.run 1 = Y.run 0)
  have cc : ContinuousOn (IGBlueprint.Lib.N77_4Stubs.cat X.run Y.run) unitInterval :=
    ((WindSwap.continuous_gj h : Continuous (WindSwap.gj X Y))).continuousOn
  have a : X.rev = Curve.ofFun (fun u => X.run (1 - u)) := by
    conv_lhs => rw [eX]
    exact IGBlueprint.Lib.N77_4Stubs.rev_ofFun cX
  have b : Y.rev = Curve.ofFun (fun u => Y.run (1 - u)) := by
    conv_lhs => rw [eY]
    exact IGBlueprint.Lib.N77_4Stubs.rev_ofFun cY
  rw [j, IGBlueprint.Lib.N77_4Stubs.rev_ofFun cc, a, b,
    IGBlueprint.Lib.N77_4Stubs.join_fun rY rX (by
      show Y.run (1 - 1) = X.run (1 - 0)
      rw [sub_self, sub_zero]; exact (h : X.run 1 = Y.run 0).symm)]
  refine IGBlueprint.Lib.N5_2.ofFun_congr fun u _ => ?_
  show IGBlueprint.Lib.N77_4Stubs.cat X.run Y.run (1 - u) =
    IGBlueprint.Lib.N77_4Stubs.cat (fun u => Y.run (1 - u)) (fun u => X.run (1 - u)) u
  rcases lt_trichotomy u (1 / 2) with l | l | l
  · rw [IGBlueprint.Lib.N77_4Stubs.cat_r _ _ (by linarith), IGBlueprint.Lib.N77_4Stubs.cat_l _ _ l.le]
    exact congrArg Y.run (by ring)
  · subst l
    rw [IGBlueprint.Lib.N77_4Stubs.cat_l _ _ (by norm_num), IGBlueprint.Lib.N77_4Stubs.cat_l _ _ le_rfl]
    show X.run (2 * (1 - 1 / 2)) = Y.run (1 - 2 * (1 / 2))
    rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num]
    exact h
  · rw [IGBlueprint.Lib.N77_4Stubs.cat_l _ _ (by linarith), IGBlueprint.Lib.N77_4Stubs.cat_r _ _ l]
    exact congrArg X.run (by ring)

theorem three_first (A β D : Curve) {s : ℝ} (h : s ≤ 1 / 3) :
    IGBlueprint.Lib.N77_4Stubs.three A β D s = A.run (3 * s) := if_pos h

theorem three_mid {A β D : Curve} (h1 : A.finish = β.start) {s : ℝ} (l : 1 / 3 ≤ s) (u : s ≤ 2 / 3) :
    IGBlueprint.Lib.N77_4Stubs.three A β D s = β.run (3 * s - 1) := by
  unfold IGBlueprint.Lib.N77_4Stubs.three
  rcases l.eq_or_lt with e | l'
  · subst e
    rw [if_pos le_rfl, show (3 : ℝ) * (1 / 3) - 1 = 0 by norm_num, show (3 : ℝ) * (1 / 3) = 1 by norm_num]
    exact h1
  · rw [if_neg (not_le.2 l'), if_pos u]

theorem three_last {A β D : Curve} (h2 : β.finish = D.start) {s : ℝ} (l : 2 / 3 ≤ s) :
    IGBlueprint.Lib.N77_4Stubs.three A β D s = D.run (3 * s - 2) := by
  unfold IGBlueprint.Lib.N77_4Stubs.three
  have n : ¬s ≤ 1 / 3 := by intro c; linarith
  rw [if_neg n]
  rcases l.eq_or_lt with e | l'
  · subst e
    rw [if_pos le_rfl, show (3 : ℝ) * (2 / 3) - 2 = 0 by norm_num, show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num]
    exact h2
  · rw [if_neg (not_le.2 l')]

/-- The new first path goes through the two stubs, meets their tips once, and the second path misses the tips. -/
theorem push_visits (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ)
    (φ : ℂ → Sph) (h : StubChart A D m φ) (a0 a1 b0 b1 : ℝ) (E F M0 N0 M N : Curve)
    (hE : E.trace ⊆ innerFill A) (hF : F.trace ⊆ outerFill D) (h0 : StripPair m a0 a1 M0 N0 b0 b1)
    (hE0 : E.finish = (push φ N0).start) (hF0 : F.start = (push φ N0).finish)
    (hk : keepsStubs A D j ((A.join (push φ M0)).join D, (E.join (push φ N0)).join F))
    (h1 : StripPair m a0 a1 M N b0 b1)
    (M00 : (push φ M0).start = A.finish) (M01 : (push φ M0).finish = D.start) :
    A.Prefix ((A.join (push φ M)).join D) ∧ D.rev.Prefix ((A.join (push φ M)).join D).rev ∧
      ((A.join (push φ M)).join D).visits A.finish = 1 ∧ ((A.join (push φ M)).join D).visits D.start = 1 ∧
      A.finish ∉ ((E.join (push φ N)).join F).trace ∧ D.start ∉ ((E.join (push φ N)).join F).trace := by
  have pe := push_ends A D m φ h
  have Ps : (push φ M).start = A.finish := by rw [(pe _ _ M h1.1).1, ← (pe _ _ M0 h0.1).1]; exact M00
  have Pf : (push φ M).finish = D.start := by rw [(pe _ _ M h1.1).2, ← (pe _ _ M0 h0.1).2]; exact M01
  have Qs : (push φ N).start = (push φ N0).start := by rw [(pe _ _ N h1.2.1).1, ← (pe _ _ N0 h0.2.1).1]
  have Qf : (push φ N).finish = (push φ N0).finish := by rw [(pe _ _ N h1.2.1).2, ← (pe _ _ N0 h0.2.1).2]
  obtain ⟨As, Af0, Df, Ds0⟩ := keeps_ends hk
  obtain ⟨-, -, v3, v4, nA, nD, -, -⟩ := hk
  have iA : A.trace ⊆ innerFill A := fun z hz h => connectedComponentIn_subset _ _ h hz
  have iD : D.trace ⊆ outerFill D := fun z hz h => connectedComponentIn_subset _ _ h hz
  have Af : A.finish ∈ innerFill A := iA ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have Ds : D.start ∈ outerFill D := iD ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have AD : A.finish ≠ D.start := fun e => hdis.le_bot ⟨Af, e ▸ Ds⟩
  have j1 : A.finish = (push φ M).start := Ps.symm
  have j0 : A.finish = (push φ M0).start := M00.symm
  have e01 : ∀ β : Curve, IGBlueprint.Lib.N77_4Stubs.three A β D 0 ≠ IGBlueprint.Lib.N77_4Stubs.three A β D 1 := by
    intro β
    rw [three_first A β D (by norm_num), show IGBlueprint.Lib.N77_4Stubs.three A β D 1 = D.run 1 by
      unfold IGBlueprint.Lib.N77_4Stubs.three
      rw [if_neg (by norm_num), if_neg (by norm_num)]; norm_num, mul_zero]
    change A.start ≠ D.finish
    rw [As, Df]
    exact OnePoint.coe_ne_infty 0
  have c3 := IGBlueprint.Lib.N77_4Stubs.continuousOn_three j1 Pf
  have c30 := IGBlueprint.Lib.N77_4Stubs.continuousOn_three j0 M01
  rw [IGBlueprint.Lib.N77_4Stubs.join_join j0 M01] at v3 v4
  have Aseg : ∀ a ∈ unitInterval, A.run a = A.finish → ∀ t, a ≤ t → t ≤ 1 → A.run t = A.finish := by
    intro a ha ea t l1 l2
    have f : ∀ r : ℝ, r ≤ 1 → IGBlueprint.Lib.N77_4Stubs.three A (push φ M0) D (r / 3) = A.run r := by
      intro r hr
      rw [three_first A _ D (by linarith), show 3 * (r / 3) = r by ring]
    have := between_of_visits c30 (e01 _) v3 (a / 3) ⟨by linarith [ha.1], by linarith [ha.2]⟩ (1 / 3)
      ⟨by norm_num, by norm_num⟩ ((f a ha.2).trans ea) ((f 1 le_rfl).trans rfl) (t / 3)
      (by linarith) (by linarith)
    exact (f t l2).symm.trans this
  have Dseg : ∀ b ∈ unitInterval, D.run b = D.start → ∀ t, 0 ≤ t → t ≤ b → D.run t = D.start := by
    intro b hb eb t l1 l2
    have f : ∀ r : ℝ, 0 ≤ r → IGBlueprint.Lib.N77_4Stubs.three A (push φ M0) D ((r + 2) / 3) = D.run r := by
      intro r hr
      rw [three_last M01 (by linarith), show 3 * ((r + 2) / 3) - 2 = r by ring]
    have := between_of_visits c30 (e01 _) v4 ((0 + 2) / 3) ⟨by norm_num, by norm_num⟩ ((b + 2) / 3)
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ ((f 0 le_rfl).trans rfl) ((f b hb.1).trans eb) ((t + 2) / 3)
      (by linarith) (by linarith)
    exact (f t l1).symm.trans this
  set G : ℝ → Sph := (fun z => φ (value z)) ∘ M.run with hG
  have hr : ContinuousOn M.run unitInterval := (N17_2Window.continuous_run M).continuousOn
  have cG : ContinuousOn G unitInterval :=
    ((push_cont h.cont).mono (cross_trace h.pos h1.1)).comp hr (mapsTo_image _ _)
  have eP : push φ M = Curve.ofFun G := by
    show M.map (fun z => φ (value z)) = _
    have c : ContinuousOn (fun z => φ (value z)) (M.run '' unitInterval) :=
      (push_cont h.cont).mono (cross_trace h.pos h1.1)
    rw [hG, ← IGBlueprint.Lib.N77_4Narrow.map_ofFun hr c, IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq]
  have G0 : G 0 = A.finish := by
    show φ (value (M.run 0)) = _
    rw [show M.run 0 = pt ((a0 : ℂ) * Complex.I) from h1.1.start, ← Ps, (pe _ _ M h1.1).1]; rfl
  have G1 : G 1 = D.start := by
    show φ (value (M.run 1)) = _
    rw [show M.run 1 = pt ((m : ℂ) + (a1 : ℂ) * Complex.I) from h1.1.finish, ← Pf, (pe _ _ M h1.1).2]; rfl
  have G01 : G 0 ≠ G 1 := by rw [G0, G1]; exact AD
  have Gin : ∀ t ∈ Ioo (0 : ℝ) 1, G t ∉ innerFill A ∪ outerFill D := by
    intro t ht
    obtain ⟨w, hw, e⟩ := h1.1.inside (show M.run t ∈ M.openTrace from ⟨t, ht, rfl⟩)
    have : φ w ∈ φ '' openStrip m := ⟨w, hw, rfl⟩
    rw [h.onto] at this
    have eG : G t = φ w := by show φ (value (M.run t)) = _; rw [← e]; rfl
    rw [eG]; exact this
  have Pz : ∀ u ∈ unitInterval, (push φ M).run u = A.finish → u = 0 := by
    rw [eP]
    refine run_only_end cG G01 (Or.inl rfl) fun t ht e => ?_
    rcases ht.1.eq_or_lt with z | z
    · exact z.symm
    rcases ht.2.eq_or_lt with o | o
    · subst o; exact absurd (e.symm.trans G1) AD
    exact absurd (Or.inl (e ▸ Af)) (Gin t ⟨z, o⟩)
  have Po : ∀ u ∈ unitInterval, (push φ M).run u = D.start → u = 1 := by
    rw [eP]
    refine run_only_end cG G01 (Or.inr rfl) fun t ht e => ?_
    rcases ht.2.eq_or_lt with o | o
    · exact o
    rcases ht.1.eq_or_lt with z | z
    · subst z; exact absurd (G0.symm.trans e) AD
    exact absurd (Or.inr (e ▸ Ds)) (Gin t ⟨z, o⟩)
  have jj : (A.join (push φ M)).finish = D.start := by
    rw [← IGBlueprint.Lib.N1_1J.joinC_eq_join j1, IGBlueprint.Lib.N27_1.PrefixState.finish_joinC j1]
    exact Pf
  have pj : ∀ X Y : Curve, X.finish = Y.start → X.start ≠ X.finish → X.start ≠ Y.finish →
      X.Prefix (X.join Y) ∧ (X.join Y).start = X.start := by
    intro X Y e n1 n2
    have cX : ContinuousOn X.run unitInterval := (N17_2Window.continuous_run X).continuousOn
    have cY : ContinuousOn Y.run unitInterval := (N17_2Window.continuous_run Y).continuousOn
    set F := IGBlueprint.Lib.N77_4Stubs.cat X.run Y.run with hF
    have cF : ContinuousOn F unitInterval := ((WindSwap.continuous_gj e : Continuous (WindSwap.gj X Y))).continuousOn
    have jn : X.join Y = Curve.ofFun F := by
      have eX : X = Curve.ofFun X.run := (IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq X).symm
      have eY : Y = Curve.ofFun Y.run := (IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq Y).symm
      conv_lhs => rw [eX, eY]
      exact IGBlueprint.Lib.N77_4Stubs.join_fun cX cY (e : X.run 1 = Y.run 0)
    have F0 : F 0 = X.start := by
      rw [hF, IGBlueprint.Lib.N77_4Stubs.cat_l _ _ (by norm_num), mul_zero]; rfl
    have F1 : F 1 = Y.finish := by
      rw [hF, IGBlueprint.Lib.N77_4Stubs.cat_r _ _ (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]; rfl
    have half : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have Fh : F (1 / 2) = X.finish := by
      rw [hF, IGBlueprint.Lib.N77_4Stubs.cat_l _ _ le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num]; rfl
    have sp : ∀ u : unitInterval, IGBlueprint.Lib.N5_2.rawOf F u = F u :=
      Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u = F u)
        ⟨⟨fun u : unitInterval => F u, cF.restrict⟩, fun _ => rfl⟩
    have hL : 0 < Curve.clock (IGBlueprint.Lib.N5_2.rawOf F) 1 :=
      IGBlueprint.Lib.N15_1.clock_pos_of (by
        rw [sp, sp]; show F 0 ≠ F 1; rw [F0, F1]; exact n2)
    have r0 : (Curve.ofFun F).run 0 = X.start := by
      have r := IGBlueprint.Lib.N5_2.run_Phi cF hL 0
      rw [IGBlueprint.Lib.N4_3Rep.Phi_zero _ hL] at r
      exact r.trans F0
    have pos : 0 < (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) ⟨1 / 2, half⟩ : ℝ) := by
      refine (IGBlueprint.Lib.N4_3Rep.Phi _ _).2.1.lt_of_ne fun c => n1 ?_
      have r := IGBlueprint.Lib.N5_2.run_Phi cF hL ⟨1 / 2, half⟩
      rw [← c, r0] at r
      exact r.trans Fh
    refine ⟨⟨_, (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) ⟨1 / 2, half⟩).2, ?_⟩, ?_⟩
    · rw [jn, IGBlueprint.Lib.N1_1J.part0_Phi cF hL ⟨1 / 2, half⟩ pos]
      conv_rhs => rw [← IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq X]
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun x hx => ?_
      show F (1 / 2 * x) = X.run x
      rw [hF, IGBlueprint.Lib.N77_4Stubs.cat_l _ _ (by linarith [hx.2]), show (2 : ℝ) * (1 / 2 * x) = x by ring]
    · rw [jn]; exact r0
  have z0 : (pt 0 : Sph) ≠ D.start := fun e =>
    hdis.le_bot ⟨As ▸ iA ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, e ▸ Ds⟩
  have zp : (pt 0 : Sph) ≠ pole := OnePoint.coe_ne_infty 0
  have p1 := pj A (push φ M) j1 (by rw [As]; exact Af0.symm) (by rw [As, Pf]; exact z0)
  have p2 := pj (A.join (push φ M)) D jj (by rw [p1.2, As, jj]; exact z0) (by rw [p1.2, As, Df]; exact zp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, es⟩ := p1.1
    obtain ⟨t, ht, et⟩ := p2.1
    refine ⟨t * s, unitInterval.mul_mem ht hs, ?_⟩
    rw [← IGBlueprint.Lib.N1_1.part_part _ ht hs, et, es]
  · rw [join_reverse jj]
    refine (pj _ _ (by rw [IGBlueprint.Lib.N31_6.finish_rev, IGBlueprint.Lib.N31_6.start_rev, jj]) ?_ ?_).1
    · rw [IGBlueprint.Lib.N31_6.start_rev, IGBlueprint.Lib.N31_6.finish_rev, Df]; exact Ds0.symm
    · rw [IGBlueprint.Lib.N31_6.start_rev, IGBlueprint.Lib.N31_6.finish_rev, Df, p1.2, As]; exact zp.symm
  · rw [IGBlueprint.Lib.N77_4Stubs.join_join j1 Pf]
    have only : ∀ s ∈ unitInterval, IGBlueprint.Lib.N77_4Stubs.three A (push φ M) D s = A.finish → s ≤ 1 / 3 := by
      intro s hs es
      by_contra c
      rw [not_le] at c
      rcases le_or_gt s (2 / 3) with l | l
      · rw [three_mid j1 c.le l] at es
        have := Pz _ ⟨by linarith, by linarith⟩ es
        linarith
      · rw [three_last Pf l.le] at es
        exact hdis.le_bot ⟨Af, es ▸ iD ⟨_, ⟨by linarith, by linarith [hs.2]⟩, rfl⟩⟩
    refine visits_once c3 (e01 _) (t0 := 1 / 3) ⟨by norm_num, by norm_num⟩ ?_ ?_
    · rw [three_first A _ D le_rfl, show (3 : ℝ) * (1 / 3) = 1 by norm_num]; rfl
    · intro a ha b hb ea eb t l1 l2
      have b3 := only b hb eb
      have a3 := only a ha ea
      rw [three_first A _ D a3] at ea
      rw [three_first A _ D (l2.trans b3)]
      exact Aseg _ ⟨by linarith [ha.1], by linarith⟩ ea _ (by linarith) (by linarith)
  · rw [IGBlueprint.Lib.N77_4Stubs.join_join j1 Pf]
    have only : ∀ s ∈ unitInterval, IGBlueprint.Lib.N77_4Stubs.three A (push φ M) D s = D.start → 2 / 3 ≤ s := by
      intro s hs es
      by_contra c
      rw [not_le] at c
      rcases le_or_gt s (1 / 3) with l | l
      · rw [three_first A _ D l] at es
        exact hdis.le_bot ⟨es ▸ iA ⟨_, ⟨by linarith [hs.1], by linarith⟩, rfl⟩, Ds⟩
      · rw [three_mid j1 l.le c.le] at es
        have := Po _ ⟨by linarith, by linarith⟩ es
        linarith
    refine visits_once c3 (e01 _) (t0 := 2 / 3) ⟨by norm_num, by norm_num⟩ ?_ ?_
    · rw [three_last Pf le_rfl, show (3 : ℝ) * (2 / 3) - 2 = 0 by norm_num]; rfl
    · intro a ha b hb ea eb t l1 l2
      have b3 := only b hb eb
      have a3 := only a ha ea
      rw [three_last Pf b3] at eb
      rw [three_last Pf (a3.trans l1)]
      exact Dseg _ ⟨by linarith, by linarith [hb.2]⟩ eb _ (by linarith) (by linarith)
  · have t1 : ∀ X Y : Curve, X.finish = Y.start → (X.join Y).trace = X.trace ∪ Y.trace := fun X Y e => by
      rw [← IGBlueprint.Lib.N1_1J.joinC_eq_join e]
      exact IGBlueprint.Lib.N27_1.PrefixState.trace_joinC e
    have tr : ∀ Q : Curve, E.finish = Q.start → F.start = Q.finish →
        ((E.join Q).join F).trace = E.trace ∪ Q.trace ∪ F.trace := by
      intro Q a b
      have j2 : (E.join Q).finish = F.start := by
        rw [b, ← IGBlueprint.Lib.N1_1J.joinC_eq_join a]
        exact IGBlueprint.Lib.N27_1.PrefixState.finish_joinC a
      rw [t1 _ _ j2, t1 _ _ a]
    rw [tr _ (hE0.trans Qs.symm) (hF0.trans Qf.symm)]
    rw [tr _ hE0 hF0] at nA nD
    have cN : ContinuousOn (fun z => φ (value z)) (N.run '' unitInterval) :=
      (push_cont h.cont).mono (cross_trace h.pos h1.2.1)
    have hrN : ContinuousOn N.run unitInterval := (N17_2Window.continuous_run N).continuousOn
    have eQ : (push φ N).trace = (fun z => φ (value z)) '' N.trace := by
      have e : push φ N = Curve.ofFun ((fun z => φ (value z)) ∘ N.run) := by
        show N.map (fun z => φ (value z)) = _
        rw [← IGBlueprint.Lib.N77_4Narrow.map_ofFun hrN cN, IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq]
      rw [e, IGBlueprint.Lib.N5_2.trace_ofFun (cN.comp hrN (mapsTo_image _ _)), image_comp]
      rfl
    have Q : ∀ y ∈ (push φ N).trace, y = (push φ N0).start ∨ y = (push φ N0).finish ∨
        y ∉ innerFill A ∪ outerFill D := by
      intro y hy
      rw [eQ] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rcases h1.2.1.mem hx with e | e | ⟨w, hw, e⟩
      · left; rw [← Qs, (pe _ _ N h1.2.1).1, e]; rfl
      · right; left; rw [← Qf, (pe _ _ N h1.2.1).2, e]; rfl
      · right; right
        have : φ w ∈ φ '' openStrip m := ⟨w, hw, rfl⟩
        rw [h.onto] at this
        have eG : φ (value x) = φ w := by rw [← e]; rfl
        show φ (value x) ∉ _
        rw [eG]; exact this
    have s0 : (push φ N0).start ∈ (push φ N0).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have s1 : (push φ N0).finish ∈ (push φ N0).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have miss : ∀ y : Sph, y ∈ innerFill A ∪ outerFill D → y ∉ E.trace ∪ (push φ N0).trace ∪ F.trace →
        y ∉ E.trace ∪ (push φ N).trace ∪ F.trace := by
      intro y yin old new
      rcases new with (e | q) | f
      · exact old (Or.inl (Or.inl e))
      · rcases Q y q with c | c | c
        · exact old (Or.inl (Or.inr (c ▸ s0)))
        · exact old (Or.inl (Or.inr (c ▸ s1)))
        · exact c yin
      · exact old (Or.inr f)
    exact ⟨miss _ (Or.inl Af) nA, miss _ (Or.inr Ds) nD⟩

/-- A set of times visited once: the first time is that time. -/
theorem first_of_once {c : Curve} {x : Sph} (h : c.visits x = 1) {t : ℝ} (ht : t ∈ unitInterval)
    (e : c.run t = x) : c.firstTime {x} = t := by
  rw [Curve.visits, encard_eq_one] at h
  obtain ⟨t0, h0⟩ := h
  have tt : t ∈ c.times x := ⟨ht, e⟩
  rw [h0, mem_singleton_iff] at tt
  have s : {s ∈ unitInterval | c.run s ∈ ({x} : Set Sph)} = {t} := by
    show c.times x = {t}
    rw [h0, tt]
  unfold Curve.firstTime
  rw [s, csInf_pair]
  exact inf_eq_right.2 ht.2

/-- If the path `y` is an exponential inside, each path agreeing with it off a set of regular values is too. -/
theorem inside_regular {F F0 : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hF0 : ContinuousOn F0 unitInterval)
    (f01 : F 0 ≠ F 1) (f001 : F0 0 ≠ F0 1) (hl : IGBlueprint.Lib.N77_4Stubs.HasLog (Curve.ofFun F0))
    (S : Set ℝ) (hS : ∀ s ∈ unitInterval, s ∈ S → F s = F0 s)
    (hout : ∀ s ∈ unitInterval, s ∉ S → F s ≠ pt 0 ∧ F s ≠ pole)
    (lo : ∀ s ∈ unitInterval, F0 s = pt 0 → ∀ t ∈ unitInterval, t ≤ s → t ∈ S)
    (hi : ∀ s ∈ unitInterval, F0 s = pole → ∀ t ∈ unitInterval, s ≤ t → t ∈ S) :
    (Curve.ofFun F).run 0 = pt 0 ∧ (Curve.ofFun F).run 1 = pole ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, (Curve.ofFun F).run u ≠ pt 0 ∧ (Curve.ofFun F).run u ≠ pole := by
  obtain ⟨L, -, -, eL, r0, r1⟩ := hl
  obtain ⟨q, hq, e⟩ := raw_of hF
  obtain ⟨q0, hq0, e0⟩ := raw_of hF0
  have hL : 0 < Curve.clock q 1 := IGBlueprint.Lib.N15_1.clock_pos_of (by rw [hq, hq]; exact f01)
  have hL0 : 0 < Curve.clock q0 1 := IGBlueprint.Lib.N15_1.clock_pos_of (by rw [hq0, hq0]; exact f001)
  have run0 : ∀ s : unitInterval, (Curve.ofFun F0).run (IGBlueprint.Lib.N4_3Rep.Phi q0 s) = F0 s := fun s => by
    rw [e0]; exact (IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL0 s).trans (hq0 s)
  have run : ∀ s : unitInterval, (Curve.ofFun F).run (IGBlueprint.Lib.N4_3Rep.Phi q s) = F s := fun s => by
    rw [e]; exact (IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL s).trans (hq s)
  have P0 := IGBlueprint.Lib.N4_3Rep.Phi_zero q0 hL0
  have P1 := IGBlueprint.Lib.N4_3Rep.Phi_one q0 hL0
  have F00 : F0 0 = pt 0 := by
    have := run0 0; rw [P0] at this; exact this.symm.trans r0
  have F01 : F0 1 = pole := by
    have := run0 1; rw [P1] at this; exact this.symm.trans r1
  have z0 : ∀ s : unitInterval, F0 s = pt 0 → ∀ t : unitInterval, t ≤ s → F0 t = pt 0 := by
    intro s fs t ts
    have v : IGBlueprint.Lib.N4_3Rep.Phi q0 s = 0 := by
      have r := (run0 s).trans fs
      set w := IGBlueprint.Lib.N4_3Rep.Phi q0 s with hw
      rcases w.2.1.eq_or_lt with a | a
      · exact Subtype.ext a.symm
      rcases w.2.2.eq_or_lt with b | b
      · rw [b, r1] at r; exact absurd r.symm (OnePoint.coe_ne_infty _)
      rw [eL _ ⟨a, b⟩] at r
      exact absurd (OnePoint.coe_injective r) (Complex.exp_ne_zero _)
    have c := IGBlueprint.Lib.N1_1.const_of_Phi_eq hL0 (a := 0) (b := s) s.2.1 (P0.trans v.symm) (t := t)
      ⟨t.2.1, ts⟩
    rw [hq0, hq0] at c; exact c.trans F00
  have z1 : ∀ s : unitInterval, F0 s = pole → ∀ t : unitInterval, s ≤ t → F0 t = pole := by
    intro s fs t st
    have v : IGBlueprint.Lib.N4_3Rep.Phi q0 s = 1 := by
      have r := (run0 s).trans fs
      set w := IGBlueprint.Lib.N4_3Rep.Phi q0 s with hw
      rcases w.2.2.eq_or_lt with b | b
      · exact Subtype.ext b
      rcases w.2.1.eq_or_lt with a | a
      · rw [← a, r0] at r; exact absurd r (OnePoint.coe_ne_infty _)
      rw [eL _ ⟨a, b⟩] at r
      exact absurd r (OnePoint.coe_ne_infty _)
    have c := IGBlueprint.Lib.N1_1.const_of_Phi_eq hL0 (a := s) (b := 1) s.2.2 (v.trans P1.symm) (t := t)
      ⟨st, t.2.2⟩
    rw [hq0, hq0] at c; exact c.trans fs
  have Q0 := IGBlueprint.Lib.N4_3Rep.Phi_zero q hL
  have Q1 := IGBlueprint.Lib.N4_3Rep.Phi_one q hL
  have I0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have S0 : (0 : ℝ) ∈ S := lo 0 I0 F00 0 I0 le_rfl
  have S1 : (1 : ℝ) ∈ S := hi 1 I1 F01 1 I1 le_rfl
  have E0 : F 0 = pt 0 := (hS 0 I0 S0).trans F00
  have E1 : F 1 = pole := (hS 1 I1 S1).trans F01
  refine ⟨?_, ?_, fun u hu => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := run 0; rw [Q0] at this; exact this.trans E0
  · have := run 1; rw [Q1] at this; exact this.trans E1
  · obtain ⟨s, hs⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj q hL ⟨u, hu.1.le, hu.2.le⟩
    have fs : F s = pt 0 := by rw [← run s, hs]; exact h
    have sS : (s : ℝ) ∈ S := by
      by_contra c
      exact (hout s s.2 c).1 fs
    have f0 : F0 s = pt 0 := (hS s s.2 sS).symm.trans fs
    have c : ∀ t : unitInterval, (0 : unitInterval) ≤ t → t ≤ s → q t = q 0 := by
      intro t _ ts
      rw [hq, hq]
      have tS := lo s s.2 f0 t t.2 ts
      exact (hS t t.2 tS).trans ((z0 s f0 t ts).trans E0.symm)
    have k := IGBlueprint.Lib.N1_1.clock_eq_of_const q (a := 0) (b := s) s.2.1 c
    have : IGBlueprint.Lib.N4_3Rep.Phi q s = IGBlueprint.Lib.N4_3Rep.Phi q 0 := by
      unfold IGBlueprint.Lib.N4_3Rep.Phi; rw [k]
    rw [Q0, hs] at this
    exact hu.1.ne' (congrArg Subtype.val this)
  · obtain ⟨s, hs⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj q hL ⟨u, hu.1.le, hu.2.le⟩
    have fs : F s = pole := by rw [← run s, hs]; exact h
    have sS : (s : ℝ) ∈ S := by
      by_contra c
      exact (hout s s.2 c).2 fs
    have f0 : F0 s = pole := (hS s s.2 sS).symm.trans fs
    have c : ∀ t : unitInterval, s ≤ t → t ≤ 1 → q t = q s := by
      intro t st _
      rw [hq, hq]
      have tS := hi s s.2 f0 t t.2 st
      exact (hS t t.2 tS).trans ((z1 s f0 t st).trans fs.symm)
    have k := IGBlueprint.Lib.N1_1.clock_eq_of_const q (a := s) (b := 1) s.2.2 c
    have : IGBlueprint.Lib.N4_3Rep.Phi q 1 = IGBlueprint.Lib.N4_3Rep.Phi q s := by
      unfold IGBlueprint.Lib.N4_3Rep.Phi; rw [k]
    rw [Q1, hs] at this
    exact hu.2.ne' (congrArg Subtype.val this)

/-- A continuous function on the interval whose exponential is constant takes equal values at the ends. -/
theorem ends_of_exp {f : unitInterval → ℂ} (hf : Continuous f) {c : ℂ} (h : ∀ x, Complex.exp (f x) = c) :
    f 1 = f 0 := by
  have k : ∀ x, ∃ n : ℤ, f x = f 0 + n * (2 * π * Complex.I) := fun x =>
    Complex.exp_eq_exp_iff_exists_int.1 ((h x).trans (h 0).symm)
  set g : unitInterval → ℝ := fun x => ((f x).im - (f 0).im) / (2 * π) with hg
  have cg : Continuous g := by
    have := Complex.continuous_im.comp hf
    exact (this.sub continuous_const).div_const _
  have gv : ∀ x, ∀ n : ℤ, f x = f 0 + n * (2 * π * Complex.I) → g x = n := by
    intro x n e
    have : (f x).im = (f 0).im + n * (2 * π) := by
      rw [e]; simp
    simp only [hg]
    rw [this]; field_simp; ring
  obtain ⟨n, hn⟩ := k 1
  have n0 : n = 0 := by
    by_contra ne
    have g0 : g 0 = 0 := by simp [hg]
    have g1 := gv 1 n hn
    have : ∃ y : ℝ, (y ∈ uIcc (g 0) (g 1)) ∧ ∀ m : ℤ, y ≠ m := by
      have half : ∀ m : ℤ, ∀ s : ℤ, (s : ℝ) / 2 = m → s % 2 = 0 := by
        intro m s e
        have : (s : ℝ) = 2 * m := by linarith
        have : s = 2 * m := by exact_mod_cast this
        omega
      rcases lt_or_gt_of_ne ne with l | l
      · refine ⟨((-1 : ℤ) : ℝ) / 2, ?_, fun m e => by have := half m (-1) e; omega⟩
        have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        rw [g0, g1, uIcc_of_ge (by linarith)]
        constructor <;> push_cast <;> linarith
      · refine ⟨((1 : ℤ) : ℝ) / 2, ?_, fun m e => by have := half m 1 e; omega⟩
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        rw [g0, g1, uIcc_of_le (by linarith)]
        constructor <;> push_cast <;> linarith
    obtain ⟨y, hy, ny⟩ := this
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge cg
      (show ∃ a, g a ≤ y by
        rcases le_total (g 0) (g 1) with l | l
        · rw [uIcc_of_le l] at hy; exact ⟨0, hy.1⟩
        · rw [uIcc_of_ge l] at hy; exact ⟨1, hy.1⟩)
      (show ∃ b, y ≤ g b by
        rcases le_total (g 0) (g 1) with l | l
        · rw [uIcc_of_le l] at hy; exact ⟨1, hy.2⟩
        · rw [uIcc_of_ge l] at hy; exact ⟨0, hy.2⟩)
    obtain ⟨m, hm⟩ := k x
    exact ny m (hx.symm.trans (gv x m hm))
  rw [hn, n0]; simp

/-- A nonvanishing function on a simply connected space has a continuous logarithm. -/
theorem log_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : A → ℂ) (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) :
    ∃ l : A → ℂ, Continuous l ∧ ∀ a, Complex.exp (l a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  let g : C(A, {z : ℂ // z ≠ 0}) := ⟨fun a => ⟨f a, h0 a⟩, hf.subtype_mk h0⟩
  have he : (⟨_, (Complex.log (f a₀)).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) = g a₀ :=
    Subtype.ext (Complex.exp_log (h0 a₀))
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g a₀ (Complex.log (f a₀)) he
  exact ⟨F, F.continuous, fun a => congrArg Subtype.val (congrFun hF a)⟩

/-- The winding of the middle piece, read on any logarithm of it. -/
theorem wind_mid {A D : Curve} {G : ℝ → Sph} (cG : ContinuousOn G unitInterval) (G0 : G 0 = A.finish)
    (G1 : G 1 = D.start) (G01 : G 0 ≠ G 1) (Gne : ∀ v ∈ unitInterval, G v ≠ pt 0 ∧ G v ≠ pole)
    (c3 : ContinuousOn (IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D) unitInterval)
    (x0 : (Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D)).run 0 = pt 0)
    (x1 : (Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D)).run 1 = pole)
    (xin : ∀ u ∈ Ioo (0 : ℝ) 1,
      (Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D)).run u ≠ pt 0 ∧
      (Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D)).run u ≠ pole)
    (f01 : IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D 0 ≠
      IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D 1)
    (va : (Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D)).visits A.finish = 1)
    (vd : (Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D)).visits D.start = 1)
    (L : unitInterval → ℂ) (cL : Continuous L) (eL : ∀ v : unitInterval, Complex.exp (L v) = value (G v)) :
    let X := Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D)
    middleTurns X (X.firstTime {A.finish}) (X.firstTime {D.start}) =
      ⌊((L 1).im - (L 0).im - (value D.start).arg + (value A.finish).arg) / fullTurn⌋ := by
  intro X
  have cX : Continuous X.run := N17_2Window.continuous_run X
  have vne : ∀ p : Sph, p ≠ pt 0 → p ≠ pole → value p ≠ 0 := by
    intro p a b h
    apply a
    rw [← IGBlueprint.Lib.N17_2Chart.pt_value b, h]
  have al : ∃ θ, Curve.argLift X θ := by
    have : ContractibleSpace (Ioo (0 : ℝ) 1) := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
    have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := (convex_Ioo (0 : ℝ) 1).locallyPathConnectedSpace
    have cv : Continuous fun t : Ioo (0 : ℝ) 1 => value (X.run t) := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      have h := (xin t t.2).2
      have c : ContinuousAt value (X.run t) := by
        rw [← IGBlueprint.Lib.N17_2Chart.pt_value h]
        exact IGBlueprint.Lib.N1_1.continuousAt_value _
      exact ContinuousAt.comp (g := value) (f := fun u : Ioo (0 : ℝ) 1 => X.run u) (x := t) c (cX.comp continuous_subtype_val).continuousAt
    obtain ⟨l, cl, el⟩ := log_lift _ cv fun t => vne _ (xin t t.2).1 (xin t t.2).2
    let θ : ℝ → ℝ := fun t => if h : t ∈ Ioo (0 : ℝ) 1 then (l ⟨t, h⟩).im else 0
    refine ⟨θ, ?_, fun t ht => ⟨(xin t ht).2, (xin t ht).1, ?_⟩⟩
    · rw [continuousOn_iff_continuous_restrict]
      have : (Ioo (0 : ℝ) 1).domRestrict θ = fun t => (l t).im := funext fun t => dif_pos t.2
      rw [this]
      exact Complex.continuous_im.comp cl
    · have e : Complex.exp (l ⟨t, ht⟩) = value (X.run t) := el ⟨t, ht⟩
      simp only [θ, dif_pos ht, cis]
      rw [← e, Complex.norm_exp, Complex.ofReal_exp, eq_div_iff (Complex.exp_ne_zero _), mul_comm,
        ← Complex.exp_add, Complex.re_add_im]
  have sp := Classical.epsilon_spec al
  set θ := Classical.epsilon X.argLift with hθ
  obtain ⟨q, hq, e⟩ := raw_of c3
  obtain ⟨qG, hqG, eG⟩ := raw_of cG
  have hL : 0 < Curve.clock q 1 := IGBlueprint.Lib.N15_1.clock_pos_of (by rw [hq, hq]; exact f01)
  have hLG : 0 < Curve.clock qG 1 := IGBlueprint.Lib.N15_1.clock_pos_of (by rw [hqG, hqG]; exact G01)
  have contPhi : ∀ p : RawCurve, 0 < Curve.clock p 1 → Continuous (IGBlueprint.Lib.N4_3Rep.Phi p) :=
    fun p h => (IGBlueprint.Lib.N4_3Rep.Phi_mono p).continuous_of_surjective
      (IGBlueprint.Lib.N4_3Rep.Phi_surj p h)
  have j1 : A.finish = (Curve.ofFun G).start := by
    have : (Curve.ofFun G).run 0 = G 0 := by
      rw [eG]
      have r := IGBlueprint.Lib.N15_1.run_ofRaw_Phi hLG 0
      rw [IGBlueprint.Lib.N4_3Rep.Phi_zero qG hLG] at r
      exact r.trans (hqG 0)
    exact (this.trans G0).symm
  have third : ∀ v : unitInterval, ((IGBlueprint.Lib.N4_3Rep.Phi qG v : ℝ) + 1) / 3 ∈ unitInterval := fun v => by
    have a := (IGBlueprint.Lib.N4_3Rep.Phi qG v).2
    exact ⟨by linarith [a.1], by linarith [a.2]⟩
  let τ : unitInterval → unitInterval := fun v => IGBlueprint.Lib.N4_3Rep.Phi q ⟨_, third v⟩
  have cτ : Continuous τ := (contPhi q hL).comp
    ((((continuous_subtype_val.comp (contPhi qG hLG)).add continuous_const).div_const 3).subtype_mk _)
  have Xτ : ∀ v : unitInterval, X.run (τ v) = G v := by
    intro v
    have r := IGBlueprint.Lib.N15_1.run_ofRaw_Phi hL ⟨_, third v⟩
    rw [← e] at r
    refine r.trans ((hq _).trans ?_)
    have a := (IGBlueprint.Lib.N4_3Rep.Phi qG v).2
    change IGBlueprint.Lib.N77_4Stubs.three A (Curve.ofFun G) D
      (((IGBlueprint.Lib.N4_3Rep.Phi qG v : ℝ) + 1) / 3) = G v
    rw [three_mid j1 (by linarith [a.1]) (by linarith [a.2]),
      show 3 * (((IGBlueprint.Lib.N4_3Rep.Phi qG v : ℝ) + 1) / 3) - 1 = IGBlueprint.Lib.N4_3Rep.Phi qG v by ring,
      eG]
    exact (IGBlueprint.Lib.N15_1.run_ofRaw_Phi hLG v).trans (hqG v)
  have τin : ∀ v : unitInterval, (τ v : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    intro v
    refine ⟨(τ v).2.1.lt_of_ne fun c => ?_, (τ v).2.2.lt_of_ne fun c => ?_⟩
    · have r := Xτ v
      rw [← c, x0] at r
      exact (Gne v v.2).1 r.symm
    · have r := Xτ v
      rw [c, x1] at r
      exact (Gne v v.2).2 r.symm
  have cθτ : Continuous fun v : unitInterval => θ (τ v) :=
    sp.1.comp_continuous (continuous_subtype_val.comp cτ) τin
  have key : θ (τ 1) - (L 1).im = θ (τ 0) - (L 0).im := by
    have h : ∀ v : unitInterval,
        Complex.exp (((θ (τ v) - (L v).im : ℝ) : ℂ) * Complex.I) = 1 := by
      intro v
      have a := (sp.2 _ (τin v)).2.2
      rw [Xτ v, ← eL v, Complex.norm_exp, Complex.ofReal_exp, eq_div_iff (by
        rw [← Complex.ofReal_exp]; exact_mod_cast (Real.exp_pos _).ne')] at a
      have b : cis (θ (τ v)) = Complex.exp (((L v).im : ℂ) * Complex.I) := by
        have : Complex.exp (L v) = Complex.exp (((L v).re : ℂ)) * Complex.exp (((L v).im : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, Complex.re_add_im]
        rw [this, mul_comm] at a
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) a
      unfold cis at b
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, b, div_self (Complex.exp_ne_zero _)]
    have := ends_of_exp (f := fun v => ((θ (τ v) - (L v).im : ℝ) : ℂ) * Complex.I)
      ((Complex.continuous_ofReal.comp (cθτ.sub (Complex.continuous_im.comp cL))).mul continuous_const) h
    have := congrArg Complex.im this
    simpa using this
  have s0 : (τ 0 : ℝ) = X.firstTime {A.finish} :=
    (first_of_once va (τ 0).2 ((Xτ 0).trans G0)).symm
  have s1 : (τ 1 : ℝ) = X.firstTime {D.start} :=
    (first_of_once vd (τ 1).2 ((Xτ 1).trans G1)).symm
  have r0 : X.run (X.firstTime {A.finish}) = A.finish := by rw [← s0]; exact (Xτ 0).trans G0
  have r1 : X.run (X.firstTime {D.start}) = D.start := by rw [← s1]; exact (Xτ 1).trans G1
  show ⌊(θ (X.firstTime {D.start}) - θ (X.firstTime {A.finish}) -
    (value (X.run (X.firstTime {D.start}))).arg + (value (X.run (X.firstTime {A.finish}))).arg) / fullTurn⌋ = _
  rw [r0, r1, ← s0, ← s1]
  congr 3
  linarith

/-- OPEN. The winding between the two tips depends only on the strip ends of the middle arc. -/
theorem push_turns (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ)
    (φ : ℂ → Sph) (h : StubChart A D m φ) (a0 a1 b0 b1 : ℝ) (E F M0 N0 M N : Curve)
    (hE : E.trace ⊆ innerFill A) (hF : F.trace ⊆ outerFill D) (h0 : StripPair m a0 a1 M0 N0 b0 b1)
    (hE0 : E.finish = (push φ N0).start) (hF0 : F.start = (push φ N0).finish)
    (hk : keepsStubs A D j ((A.join (push φ M0)).join D, (E.join (push φ N0)).join F))
    (h1 : StripPair m a0 a1 M N b0 b1)
    (M00 : (push φ M0).start = A.finish) (M01 : (push φ M0).finish = D.start) :
    middleTurns ((A.join (push φ M)).join D) (((A.join (push φ M)).join D).firstTime {A.finish}) (((A.join (push φ M)).join D).firstTime {D.start}) =
      middleTurns ((A.join (push φ M0)).join D) (((A.join (push φ M0)).join D).firstTime {A.finish})
        (((A.join (push φ M0)).join D).firstTime {D.start}) := by
  have pe := push_ends A D m φ h
  obtain ⟨As, Af0, Df, Ds0⟩ := keeps_ends hk
  have iA : A.trace ⊆ innerFill A := fun z hz h => connectedComponentIn_subset _ _ h hz
  have iD : D.trace ⊆ outerFill D := fun z hz h => connectedComponentIn_subset _ _ h hz
  have Af : A.finish ∈ innerFill A := iA ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have Ds : D.start ∈ outerFill D := iD ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have Z : pt 0 ∈ innerFill A := As ▸ iA ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have W : pole ∈ outerFill D := Df ▸ iD ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have AD : A.finish ≠ D.start := fun e => hdis.le_bot ⟨Af, e ▸ Ds⟩
  have hk' := hk
  obtain ⟨-, -, v3, v4, -, -, -, ord⟩ := hk'
  have hlog : IGBlueprint.Lib.N77_4Stubs.HasLog ((A.join (push φ M0)).join D) :=
    IGBlueprint.Lib.N77_4Stubs.hasLog_of_lifts _ _ ord.1.1 ord.1.2
  have j0 : A.finish = (push φ M0).start := M00.symm
  have c30 := IGBlueprint.Lib.N77_4Stubs.continuousOn_three j0 M01
  rw [IGBlueprint.Lib.N77_4Stubs.join_join j0 M01] at v3 v4 hlog
  have j1 : A.finish = (push φ M).start := by
    rw [(pe _ _ M h1.1).1, ← (pe _ _ M0 h0.1).1]; exact j0
  have Pf : (push φ M).finish = D.start := by rw [(pe _ _ M h1.1).2, ← (pe _ _ M0 h0.1).2]; exact M01
  -- the data of one arc
  have arc : ∀ N : Curve, Cross m a0 a1 N → (push φ N).start = A.finish → (push φ N).finish = D.start →
      ∃ G : ℝ → Sph, G = (fun z => φ (value z)) ∘ N.run ∧ ContinuousOn G unitInterval ∧
        push φ N = Curve.ofFun G ∧ G 0 = A.finish ∧ G 1 = D.start ∧
        (∀ v ∈ unitInterval, G v ≠ pt 0 ∧ G v ≠ pole) := by
    intro N hN Ns Nf
    set G : ℝ → Sph := (fun z => φ (value z)) ∘ N.run with hG
    have hr : ContinuousOn N.run unitInterval := (N17_2Window.continuous_run N).continuousOn
    have c : ContinuousOn (fun z => φ (value z)) (N.run '' unitInterval) :=
      (push_cont h.cont).mono (cross_trace h.pos hN)
    have G0 : G 0 = A.finish := by
      show φ (value (N.run 0)) = _
      rw [show N.run 0 = pt ((a0 : ℂ) * Complex.I) from hN.start, ← Ns, (pe _ _ N hN).1]; rfl
    have G1 : G 1 = D.start := by
      show φ (value (N.run 1)) = _
      rw [show N.run 1 = pt ((m : ℂ) + (a1 : ℂ) * Complex.I) from hN.finish, ← Nf, (pe _ _ N hN).2]; rfl
    refine ⟨G, rfl, c.comp hr (mapsTo_image _ _), ?_, G0, G1, fun v hv => ?_⟩
    · show N.map (fun z => φ (value z)) = _
      rw [hG, ← IGBlueprint.Lib.N77_4Narrow.map_ofFun hr c, IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq]
    rcases hv.1.eq_or_lt with z | z
    · rw [← z, G0]
      exact ⟨Af0, fun e => hdis.le_bot ⟨e ▸ Af, W⟩⟩
    rcases hv.2.eq_or_lt with o | o
    · rw [o, G1]
      exact ⟨fun e => hdis.le_bot ⟨Z, e ▸ Ds⟩, Ds0⟩
    have out : G v ∉ innerFill A ∪ outerFill D := by
      obtain ⟨w, hw, e⟩ := hN.inside (show N.run v ∈ N.openTrace from ⟨v, ⟨z, o⟩, rfl⟩)
      have : φ w ∈ φ '' openStrip m := ⟨w, hw, rfl⟩
      rw [h.onto] at this
      have eG : G v = φ w := by show φ (value (N.run v)) = _; rw [← e]; rfl
      rw [eG]; exact this
    exact ⟨fun e => out (Or.inl (e ▸ Z)), fun e => out (Or.inr (e ▸ W))⟩
  obtain ⟨G, eG, cG, eP, G0, G1, Gne⟩ := arc M h1.1 j1.symm Pf
  obtain ⟨G', eG', cG', eP', G0', G1', Gne'⟩ := arc M0 h0.1 M00 M01
  have G01 : G 0 ≠ G 1 := by rw [G0, G1]; exact AD
  have G01' : G' 0 ≠ G' 1 := by rw [G0', G1']; exact AD
  have e01 : ∀ β : Curve, IGBlueprint.Lib.N77_4Stubs.three A β D 0 ≠ IGBlueprint.Lib.N77_4Stubs.three A β D 1 := by
    intro β
    rw [three_first A β D (by norm_num), show IGBlueprint.Lib.N77_4Stubs.three A β D 1 = D.run 1 by
      unfold IGBlueprint.Lib.N77_4Stubs.three
      rw [if_neg (by norm_num), if_neg (by norm_num)]; norm_num, mul_zero]
    change A.start ≠ D.finish
    rw [As, Df]
    exact OnePoint.coe_ne_infty 0
  have c31 := IGBlueprint.Lib.N77_4Stubs.continuousOn_three j1 Pf
  -- both paths are exponentials inside
  have Pmid : ∀ N : Curve, ∀ H : ℝ → Sph, ContinuousOn H unitInterval → push φ N = Curve.ofFun H →
      ∀ v ∈ unitInterval, ∃ u ∈ unitInterval, H u = (push φ N).run v := by
    intro N H cH eH v hv
    have t : (push φ N).run v ∈ (push φ N).trace := ⟨v, hv, rfl⟩
    rw [show (push φ N).trace = H '' unitInterval by rw [eH, IGBlueprint.Lib.N5_2.trace_ofFun cH]] at t
    exact t
  have inX := inside_regular (F := IGBlueprint.Lib.N77_4Stubs.three A (push φ M) D)
    (F0 := IGBlueprint.Lib.N77_4Stubs.three A (push φ M0) D) c31 c30 (e01 _) (e01 _) hlog
    {s | s ≤ 1 / 3 ∨ 2 / 3 ≤ s} ?_ ?_ ?_ ?_
  · have inY := inside_regular (F := IGBlueprint.Lib.N77_4Stubs.three A (push φ M0) D)
      (F0 := IGBlueprint.Lib.N77_4Stubs.three A (push φ M0) D) c30 c30 (e01 _) (e01 _) hlog
      univ (fun _ _ _ => rfl) (fun _ _ c => absurd (mem_univ _) c) (fun _ _ _ _ _ _ => mem_univ _)
      (fun _ _ _ _ _ _ => mem_univ _)
    have va : (Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.three A (push φ M) D)).visits A.finish = 1 ∧
        (Curve.ofFun (IGBlueprint.Lib.N77_4Stubs.three A (push φ M) D)).visits D.start = 1 := by
      have V := push_visits A D j hdis m φ h a0 a1 b0 b1 E F M0 N0 M N hE hF h0 hE0 hF0 hk h1 M00 M01
      rw [IGBlueprint.Lib.N77_4Stubs.join_join j1 Pf] at V
      exact ⟨V.2.2.1, V.2.2.2.1⟩
    -- one logarithm for the straight deformation of the arcs
    have inner : ∀ p : unitInterval × unitInterval,
        φ ((1 - (p.1 : ℝ)) • value (M.run p.2) + (p.1 : ℝ) • value (M0.run p.2)) ≠ pt 0 ∧
        φ ((1 - (p.1 : ℝ)) • value (M.run p.2) + (p.1 : ℝ) • value (M0.run p.2)) ≠ pole := by
      rintro ⟨l, s⟩
      dsimp only
      have ends : ∀ N : Curve, Cross m a0 a1 N → ((s : ℝ) = 0 → value (N.run s) = (a0 : ℂ) * Complex.I) ∧
          ((s : ℝ) = 1 → value (N.run s) = (m : ℂ) + (a1 : ℂ) * Complex.I) := by
        intro N hN
        refine ⟨fun z => ?_, fun z => ?_⟩
        · rw [z, show N.run 0 = pt ((a0 : ℂ) * Complex.I) from hN.start]; rfl
        · rw [z, show N.run 1 = pt ((m : ℂ) + (a1 : ℂ) * Complex.I) from hN.finish]; rfl
      have same : ∀ w : ℂ, value (M.run s) = w → value (M0.run s) = w →
          (1 - (l : ℝ)) • value (M.run s) + (l : ℝ) • value (M0.run s) = value (M.run s) := by
        intro w a b
        rw [a, b, ← add_smul, sub_add_cancel, one_smul]
      rcases s.2.1.eq_or_lt with z | z
      · rw [same _ ((ends M h1.1).1 z.symm) ((ends M0 h0.1).1 z.symm)]
        have := Gne s s.2
        rw [eG] at this; exact this
      rcases s.2.2.eq_or_lt with o | o
      · rw [same _ ((ends M h1.1).2 o) ((ends M0 h0.1).2 o)]
        have := Gne s s.2
        rw [eG] at this; exact this
      have val : ∀ N : Curve, Cross m a0 a1 N → value (N.run s) ∈ openStrip m := by
        intro N hN
        obtain ⟨w, hw, e⟩ := hN.inside (show N.run s ∈ N.openTrace from ⟨s, ⟨z, o⟩, rfl⟩)
        rw [← e]; exact hw
      have cv : Convex ℝ (openStrip m) := (convex_Ioo (0 : ℝ) m).linear_preimage Complex.reLm
      have mem := cv (val M h1.1) (val M0 h0.1) (sub_nonneg.2 l.2.2) l.2.1 (sub_add_cancel _ _)
      have out : φ ((1 - (l : ℝ)) • value (M.run s) + (l : ℝ) • value (M0.run s)) ∉ innerFill A ∪ outerFill D := by
        have : φ ((1 - (l : ℝ)) • value (M.run s) + (l : ℝ) • value (M0.run s)) ∈ φ '' openStrip m :=
          ⟨_, mem, rfl⟩
        rw [h.onto] at this; exact this
      exact ⟨fun e => out (Or.inl (e ▸ Z)), fun e => out (Or.inr (e ▸ W))⟩
    have clos : ∀ p : unitInterval × unitInterval,
        (1 - (p.1 : ℝ)) • value (M.run p.2) + (p.1 : ℝ) • value (M0.run p.2) ∈ closedStrip m := by
      rintro ⟨l, s⟩
      have val : ∀ N : Curve, Cross m a0 a1 N → value (N.run s) ∈ closedStrip m := by
        intro N hN
        rcases hN.mem (show N.run s ∈ N.trace from ⟨s, s.2, rfl⟩) with e | e | ⟨w, hw, e⟩
        · rw [e]; show ((a0 : ℂ) * Complex.I).re ∈ Icc 0 m
          simp [h.pos.le]
        · rw [e]; show ((m : ℂ) + (a1 : ℂ) * Complex.I).re ∈ Icc 0 m
          simp [h.pos.le]
        · rw [← e]; exact Ioo_subset_Icc_self hw
      have cv : Convex ℝ (closedStrip m) := (convex_Icc (0 : ℝ) m).linear_preimage Complex.reLm
      exact cv (val M h1.1) (val M0 h0.1) (sub_nonneg.2 l.2.2) l.2.1 (sub_add_cancel _ _)
    have cval : ∀ N : Curve, Cross m a0 a1 N → Continuous fun s : unitInterval => value (N.run s) := by
      intro N hN
      refine continuous_iff_continuousAt.2 fun s => ?_
      have np : N.run s ≠ pole := by
        rcases hN.mem (show N.run s ∈ N.trace from ⟨s, s.2, rfl⟩) with e | e | ⟨w, hw, e⟩
        · rw [e]; exact OnePoint.coe_ne_infty _
        · rw [e]; exact OnePoint.coe_ne_infty _
        · rw [← e]; exact OnePoint.coe_ne_infty _
      have c : ContinuousAt value (N.run s) := by
        rw [← IGBlueprint.Lib.N17_2Chart.pt_value np]
        exact IGBlueprint.Lib.N1_1.continuousAt_value _
      have k : ContinuousAt (fun v : unitInterval => N.run v) s :=
        ((N17_2Window.continuous_run N).comp continuous_subtype_val).continuousAt
      exact ContinuousAt.comp (f := fun v : unitInterval => N.run v) (x := s) c k
    set H : unitInterval × unitInterval → ℂ := fun p =>
      value (φ ((1 - (p.1 : ℝ)) • value (M.run p.2) + (p.1 : ℝ) • value (M0.run p.2))) with hH
    have cH : Continuous H := by
      have c1 : Continuous fun p : unitInterval × unitInterval =>
          (1 - (p.1 : ℝ)) • value (M.run p.2) + (p.1 : ℝ) • value (M0.run p.2) :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          ((cval M h1.1).comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul ((cval M0 h0.1).comp continuous_snd))
      have c2 := h.cont.comp_continuous c1 clos
      refine continuous_iff_continuousAt.2 fun p => ?_
      have c : ContinuousAt value (φ ((1 - (p.1 : ℝ)) • value (M.run p.2) + (p.1 : ℝ) • value (M0.run p.2))) := by
        rw [← IGBlueprint.Lib.N17_2Chart.pt_value (inner p).2]
        exact IGBlueprint.Lib.N1_1.continuousAt_value _
      exact ContinuousAt.comp (g := value) (x := p)
        (f := fun q : unitInterval × unitInterval =>
          φ ((1 - (q.1 : ℝ)) • value (M.run q.2) + (q.1 : ℝ) • value (M0.run q.2))) c c2.continuousAt
    have H0 : ∀ p, H p ≠ 0 := by
      intro p e
      apply (inner p).1
      rw [← IGBlueprint.Lib.N17_2Chart.pt_value (inner p).2]
      exact congrArg pt e
    have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
    have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨K, cK, eK⟩ := log_lift H cH H0
    have side : ∀ t : unitInterval, (∀ l : unitInterval, H (l, t) = H (0, t)) → K (1, t) = K (0, t) := by
      intro t hc
      exact ends_of_exp (f := fun l => K (l, t)) (cK.comp (continuous_id.prodMk continuous_const))
        fun l => (eK (l, t)).trans (hc l)
    have fixed : ∀ t : unitInterval, ∀ w : ℂ, value (M.run t) = w → value (M0.run t) = w →
        ∀ l : unitInterval, H (l, t) = H (0, t) := by
      intro t w a b l
      simp only [hH, a, b, ← add_smul, sub_add_cancel, one_smul, Set.Icc.coe_zero, sub_zero, zero_smul, add_zero]
    have at0 : ∀ N : Curve, Cross m a0 a1 N → value (N.run (0 : unitInterval)) = (a0 : ℂ) * Complex.I := by
      intro N hN
      rw [Set.Icc.coe_zero, show N.run 0 = pt ((a0 : ℂ) * Complex.I) from hN.start]; rfl
    have at1 : ∀ N : Curve, Cross m a0 a1 N →
        value (N.run (1 : unitInterval)) = (m : ℂ) + (a1 : ℂ) * Complex.I := by
      intro N hN
      rw [Set.Icc.coe_one, show N.run 1 = pt ((m : ℂ) + (a1 : ℂ) * Complex.I) from hN.finish]; rfl
    have K0 := side 0 (fixed 0 _ (at0 M h1.1) (at0 M0 h0.1))
    have K1 := side 1 (fixed 1 _ (at1 M h1.1) (at1 M0 h0.1))
    have E1 : ∀ v : unitInterval, Complex.exp (K (0, v)) = value (G v) := by
      intro v
      rw [eK, eG]
      simp only [hH, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, Function.comp]
    have E2 : ∀ v : unitInterval, Complex.exp (K (1, v)) = value (G' v) := by
      intro v
      rw [eK, eG']
      simp only [hH, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, Function.comp]
    rw [eP] at va inX c31
    rw [eP'] at v3 v4 inY c30
    have W1 := wind_mid cG G0 G1 G01 Gne c31 inX.1 inX.2.1 inX.2.2 (by rw [← eP]; exact e01 _) va.1 va.2
      (fun v => K (0, v)) (cK.comp (continuous_const.prodMk continuous_id)) E1
    have W0 := wind_mid cG' G0' G1' G01' Gne' c30 inY.1 inY.2.1 inY.2.2 (by rw [← eP']; exact e01 _) v3 v4
      (fun v => K (1, v)) (cK.comp (continuous_const.prodMk continuous_id)) E2
    rw [IGBlueprint.Lib.N77_4Stubs.join_join j1 Pf, IGBlueprint.Lib.N77_4Stubs.join_join j0 M01, eP, eP']
    rw [W1, W0, K0, K1]
  · rintro s hs (c | c)
    · rw [three_first A _ D c, three_first A _ D c]
    · rw [three_last Pf c, three_last M01 c]
  · intro s hs c
    have c' : 1 / 3 < s ∧ s < 2 / 3 := by
      simp only [mem_setOf_eq, not_or, not_le] at c; exact c
    rw [three_mid j1 c'.1.le c'.2.le]
    obtain ⟨u, hu, e⟩ := Pmid M G cG eP (3 * s - 1) ⟨by linarith, by linarith⟩
    rw [← e]; exact Gne u hu
  · intro s hs es t ht ts
    left
    by_contra c
    rw [not_le] at c
    have s3 : 1 / 3 < s := c.trans_le ts
    rcases le_or_gt s (2 / 3) with l | l
    · rw [three_mid j0 s3.le l] at es
      obtain ⟨u, hu, e⟩ := Pmid M0 G' cG' eP' (3 * s - 1) ⟨by linarith, by linarith⟩
      exact (Gne' u hu).1 (e.trans es)
    · rw [three_last M01 l.le] at es
      exact hdis.le_bot ⟨Z, es ▸ iD ⟨_, ⟨by linarith, by linarith [hs.2]⟩, rfl⟩⟩
  · intro s hs es t ht st
    right
    by_contra c
    rw [not_le] at c
    have s3 : s < 2 / 3 := st.trans_lt c
    rcases le_or_gt s (1 / 3) with l | l
    · rw [three_first A _ D l] at es
      exact hdis.le_bot ⟨es ▸ iA ⟨_, ⟨by linarith [hs.1], by linarith⟩, rfl⟩, W⟩
    · rw [three_mid j0 l.le s3.le] at es
      obtain ⟨u, hu, e⟩ := Pmid M0 G' cG' eP' (3 * s - 1) ⟨by linarith, by linarith⟩
      exact (Gne' u hu).2 (e.trans es)

/-- A strip arc, seen from the chart, has a logarithm which has limits on the walls. -/
theorem push_chart (A D : Curve) (m : ℝ) (φ : ℂ → Sph) (h : StubChart A D m φ) (hA : A.start = pt 0)
    (hD : D.finish = pole) :
    ∃ Λ : ℂ → ℂ, IGBlueprint.Lib.N77_4Surgery.Chart m φ Λ (innerFill A ∪ outerFill D) ∧
      ∀ w ∈ closedStrip m, φ w ≠ pt 0 → φ w ≠ pole →
        ∃ L, Tendsto Λ (𝓝[IGBlueprint.Lib.N77_4Surgery.strip m] w) (𝓝 L) := by
  obtain ⟨Λ, cΛ, iΛ, eΛ, pΛ⟩ := log_chart A D m φ h hA hD
  have oS : IsOpen (openStrip m) := isOpen_Ioo.preimage Complex.continuous_re
  have vS : Convex ℝ (openStrip m) := (convex_Ioo (0:ℝ) m).linear_preimage Complex.reLm
  have vC : Convex ℝ (closedStrip m) := (convex_Icc (0:ℝ) m).linear_preimage Complex.reLm
  have step : ∀ k : ℤ, ∀ z ∈ openStrip m, Λ (z + (k : ℂ) * period) = Λ z + (k : ℂ) * period := by
    intro k
    induction k with
    | zero => intro z _; simp
    | succ i ih =>
      intro z hz
      rw [show z + (((i : ℤ) + 1 : ℤ) : ℂ) * period = (z + ((i : ℤ) : ℂ) * period) + period by push_cast; ring,
        pΛ _ (add_period_mem _ hz), ih z hz]
      push_cast; ring
    | pred i ih =>
      intro z hz
      have := pΛ _ (add_period_mem (-(i : ℤ) - 1) hz)
      rw [show z + ((-(i : ℤ) - 1 : ℤ) : ℂ) * period + period = z + ((-(i : ℤ) : ℤ) : ℂ) * period by
        push_cast; ring, ih z hz] at this
      rw [eq_sub_of_add_eq this.symm]
      push_cast; ring
  have dk : ∀ (j : ℤ) (z : ℂ), IGBlueprint.deck j z = z + (j : ℂ) * period := by
    intro j z; unfold IGBlueprint.deck period; ring
  refine ⟨Λ, ⟨h.pos, h.cont, cΛ, eΛ, fun z hz j => ?_, iΛ, fun z hz => ?_⟩, fun w hw n0 n1 => ?_⟩
  · rw [dk, dk]; exact step j z hz
  · have : φ z ∈ φ '' openStrip m := ⟨z, hz, rfl⟩
    rw [h.onto] at this; exact this
  have c := h.cont w hw
  have good : {u | u ∈ ({pt 0, pole}ᶜ : Set Sph)} ∈ 𝓝 (φ w) :=
    ((Set.toFinite _).isClosed.isOpen_compl).mem_nhds (by simp [n0, n1])
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhdsWithin_iff.1 (c good)
  set K := Metric.ball w ε ∩ closedStrip m with hKdef
  have vK : Convex ℝ K := (convex_ball w ε).inter vC
  have wK : w ∈ K := ⟨Metric.mem_ball_self ε0, hw⟩
  have ne : ∀ u ∈ K, φ u ≠ pt 0 ∧ φ u ≠ pole := by
    intro u hu
    have : φ u ∈ ({pt 0, pole}ᶜ : Set Sph) := hε hu
    simpa [not_or] using this
  have cf : Continuous fun u : K => value (φ u) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have c1 : Continuous fun v : K => φ v :=
      (h.cont.mono (inter_subset_right (s := Metric.ball w ε))).domRestrict
    have c2 : ContinuousAt value (φ u) := by
      rw [← IGBlueprint.Lib.N17_2Chart.pt_value (ne u u.2).2]
      exact IGBlueprint.Lib.N1_1.continuousAt_value _
    exact ContinuousAt.comp (g := value) (f := fun v : K => φ v) (x := u) c2 c1.continuousAt
  have f0 : ∀ u : K, value (φ u) ≠ 0 := by
    intro u e
    apply (ne u u.2).1
    rw [← IGBlueprint.Lib.N17_2Chart.pt_value (ne u u.2).2]
    exact congrArg pt e
  have : ContractibleSpace K := vK.contractibleSpace ⟨w, wK⟩
  have : LocallyPathConnectedSpace K := vK.locallyPathConnectedSpace
  obtain ⟨l, cl, el⟩ := log_lift (fun u : K => value (φ u)) cf f0
  set H := Metric.ball w ε ∩ openStrip m with hHdef
  have HK : H ⊆ K := fun u hu => ⟨hu.1, Ioo_subset_Icc_self hu.2⟩
  have vH : Convex ℝ H := (convex_ball w ε).inter vS
  have : PreconnectedSpace H := Subtype.preconnectedSpace vH.isPreconnected
  obtain ⟨k, hk⟩ := IGBlueprint.Lib.N77_4Exchange.log_diff (fun u : H => Λ u) (fun u : H => l (inclusion HK u))
    ((cΛ.mono (inter_subset_right (s := Metric.ball w ε))).domRestrict)
    (cl.comp (continuous_inclusion HK)) (fun u => by
      rw [el]
      show _ = value (φ u)
      rw [eΛ u u.2.2]; rfl)
  refine ⟨IGBlueprint.deck k (l ⟨w, wK⟩), ?_⟩
  have le : 𝓝[IGBlueprint.Lib.N77_4Surgery.strip m] w = 𝓝[H] w := by
    show 𝓝[openStrip m] w = 𝓝[Metric.ball w ε ∩ openStrip m] w
    exact (nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w ε0))).symm
  rw [le]
  set L := fun u : ℂ => if hu : u ∈ K then l ⟨u, hu⟩ else 0 with hL
  have cL : ContinuousOn L K := by
    rw [continuousOn_iff_continuous_restrict]
    have e : K.domRestrict L = l := funext fun u => by
      show L u = l u
      simp only [hL, dif_pos u.2]
    rw [e]; exact cl
  have t1 : Tendsto (fun u => IGBlueprint.deck k (L u)) (𝓝[H] w) (𝓝 (IGBlueprint.deck k (L w))) := by
    have d : Continuous fun x : ℂ => IGBlueprint.deck k x := by unfold IGBlueprint.deck; fun_prop
    exact (d.tendsto _).comp ((cL w wK).mono_left (nhdsWithin_mono w HK))
  rw [show L w = l ⟨w, wK⟩ by simp only [hL, dif_pos wK]] at t1
  refine t1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have := hk ⟨u, hu⟩
  show IGBlueprint.deck k (L u) = Λ u
  rw [show L u = l ⟨u, HK hu⟩ by simp only [hL, dif_pos (HK hu)]]
  exact this.symm

/-- Iterating one period step of an order between walls. -/
theorem lt_iter {m c0 c1 : ℝ} {f : ℝ → ℂ} (hm : 0 < m)
    (s : IGBlueprint.Lib.N77_4Band.Lt m c0 c1 (c0 + fullTurn) (c1 + fullTurn) f
      (fun t => f t + (fullTurn : ℂ) * Complex.I)) (n : ℕ) :
    IGBlueprint.Lib.N77_4Band.Lt m c0 c1 (c0 + ((n : ℝ) + 1) * fullTurn) (c1 + ((n : ℝ) + 1) * fullTurn) f
      (fun t => f t + ((((n : ℝ) + 1) * fullTurn : ℝ) : ℂ) * Complex.I) := by
  have cast : ∀ {B0 B1 B0' B1' : ℝ} {g g' : ℝ → ℂ}, IGBlueprint.Lib.N77_4Band.Lt m c0 c1 B0 B1 f g →
      B0 = B0' → B1 = B1' → g = g' → IGBlueprint.Lib.N77_4Band.Lt m c0 c1 B0' B1' f g' := by
    intro B0 B1 B0' B1' g g' k a b c
    subst a; subst b; subst c; exact k
  induction n with
  | zero =>
    refine cast s ?_ ?_ (funext fun t => ?_)
    · simp
    · simp
    · push_cast; ring
  | succ n ih =>
    refine cast (ih.trans (s.shift (((n : ℝ) + 1) * fullTurn)) hm) ?_ ?_ (funext fun t => ?_)
    · push_cast; ring
    · push_cast; ring
    · push_cast; ring

/-- A strip pair: no translate of the first arc's line meets the second, and none but itself meets the first. -/
theorem strip_sep {m a0 a1 b0 b1 : ℝ} {M N : Curve} (hm : 0 < m) (h : StripPair m a0 a1 M N b0 b1) :
    (∀ k : ℤ, k ≠ 0 → ∀ z ∈ range (IGBlueprint.Lib.N77_4Band.lineOf M),
        z + (k : ℂ) * period ∉ range (IGBlueprint.Lib.N77_4Band.lineOf M)) ∧
      (∀ k : ℤ, ∀ z ∈ range (IGBlueprint.Lib.N77_4Band.lineOf M),
        z + (k : ℂ) * period ∉ range (IGBlueprint.Lib.N77_4Band.lineOf N)) ∧
      ∀ k : ℤ, k ≠ 0 → ∀ z ∈ range (IGBlueprint.Lib.N77_4Band.lineOf N),
        z + (k : ℂ) * period ∉ range (IGBlueprint.Lib.N77_4Band.lineOf N) := by
  obtain ⟨hM, hN, e0, e1, f0, f1, d1, d2⟩ := h
  have LM := IGBlueprint.Lib.N77_4Band.line_of hm hM
  have LN := IGBlueprint.Lib.N77_4Band.line_of hm hN
  set f := IGBlueprint.Lib.N77_4Band.lineOf M with hf
  set g := IGBlueprint.Lib.N77_4Band.lineOf N with hg
  have XY : IGBlueprint.Lib.N77_4Band.Lt m a0 a1 b0 b1 f g := ⟨LM.wall hm, LN.wall hm, e0, e1, d1⟩
  have YX : IGBlueprint.Lib.N77_4Band.Lt m b0 b1 (a0 + fullTurn) (a1 + fullTurn) g
      (fun t => f t + (fullTurn : ℂ) * Complex.I) :=
    ⟨LN.wall hm, (LM.wall hm).shift fullTurn, f0, f1, d2⟩
  have MM := lt_iter hm (XY.trans YX hm)
  have NN := lt_iter hm (YX.trans (XY.shift fullTurn) hm)
  have co : ∀ (n : ℕ), (((n : ℤ) + 1 : ℤ) : ℂ) * period = ((((n : ℝ) + 1) * fullTurn : ℝ) : ℂ) * Complex.I := by
    intro n; unfold period; push_cast; ring
  have pos : ∀ (n : ℕ) (z : ℂ), z ∈ range f → z + (((n : ℤ) + 1 : ℤ) : ℂ) * period ∉ range f := by
    rintro n _ ⟨t, rfl⟩ c
    rw [co] at c
    exact disjoint_left.1 (MM n).disj c ⟨t, rfl⟩
  have cases : ∀ k : ℤ, k = 0 ∨ (∃ n : ℕ, k = (n : ℤ) + 1) ∨ ∃ n : ℕ, k = -((n : ℤ) + 1) := by
    intro k
    rcases lt_trichotomy k 0 with c | c | c
    · exact Or.inr (Or.inr ⟨(-k - 1).toNat, by omega⟩)
    · exact Or.inl c
    · exact Or.inr (Or.inl ⟨(k - 1).toNat, by omega⟩)
  have posN : ∀ (n : ℕ) (z : ℂ), z ∈ range g → z + (((n : ℤ) + 1 : ℤ) : ℂ) * period ∉ range g := by
    rintro n _ ⟨t, rfl⟩ c
    rw [co] at c
    exact disjoint_left.1 (NN n).disj c ⟨t, rfl⟩
  have both : ∀ S : Set ℂ, (∀ (n : ℕ) (z : ℂ), z ∈ S → z + (((n : ℤ) + 1 : ℤ) : ℂ) * period ∉ S) →
      ∀ k : ℤ, k ≠ 0 → ∀ z ∈ S, z + (k : ℂ) * period ∉ S := by
    intro S H k k0 z hz c
    rcases cases k with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact k0 rfl
    · exact H n z hz c
    · refine H n _ c ?_
      rw [show z + ((-((n : ℤ) + 1) : ℤ) : ℂ) * period + (((n : ℤ) + 1 : ℤ) : ℂ) * period = z by
        push_cast; ring]
      exact hz
  refine ⟨both _ pos, ?_, both _ posN⟩
  · intro k z hz c
    rcases cases k with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [Int.cast_zero, zero_mul, add_zero] at c
      exact disjoint_left.1 XY.disj hz c
    · cases n with
      | zero =>
        obtain ⟨t, rfl⟩ := hz
        refine disjoint_left.1 YX.disj c ⟨t, ?_⟩
        unfold period; push_cast; ring
      | succ n =>
        obtain ⟨t, rfl⟩ := hz
        have d := (YX.trans ((MM n).shift fullTurn) hm).disj
        refine disjoint_left.1 d c ⟨t, ?_⟩
        unfold period; push_cast; ring
    · have d := (XY.trans (NN n) hm).disj
      obtain ⟨t, ht⟩ := c
      refine disjoint_left.1 d hz ⟨t, ?_⟩
      show g t + _ = z
      rw [ht, ← co]
      push_cast; ring

/-- A strip arc is an arc of the surgery, with its image in the sphere. -/
theorem cross_arc (A D : Curve) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ) (φ : ℂ → Sph)
    (h : StubChart A D m φ) (y0 y1 : ℝ) (M : Curve) (hM : IGBlueprint.Lib.N77_4Band.Cross m y0 y1 M)
    (sep : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ range (IGBlueprint.Lib.N77_4Band.lineOf M),
      z + (k : ℂ) * period ∉ range (IGBlueprint.Lib.N77_4Band.lineOf M)) :
    IGBlueprint.Lib.N77_4Surgery.Arc m φ ((y0 : ℂ) * Complex.I) ((m : ℂ) + (y1 : ℂ) * Complex.I)
        (fun u => value (M.run u)) ∧
      push φ M = Curve.ofFun (φ ∘ fun u => value (M.run u)) ∧
      (∀ u ∈ unitInterval, value (M.run u) ∈ range (IGBlueprint.Lib.N77_4Band.lineOf M)) ∧
      φ ((y0 : ℂ) * Complex.I) ∈ innerFill A ∧ φ ((m : ℂ) + (y1 : ℂ) * Complex.I) ∈ outerFill D := by
  have iC : IsClosed (innerFill A) := (IGBlueprint.Lib.N19_2.isCompact_trace A).isClosed.isOpen_compl.connectedComponentIn.isClosed_compl
  have oC : IsClosed (outerFill D) := (IGBlueprint.Lib.N19_2.isCompact_trace D).isClosed.isOpen_compl.connectedComponentIn.isClosed_compl
  have e0 : φ ((y0 : ℂ) * Complex.I) ∈ innerFill A := by
    refine iC.frontier_subset ?_
    rw [← h.left]
    exact ⟨_, by simp, rfl⟩
  have e1 : φ ((m : ℂ) + (y1 : ℂ) * Complex.I) ∈ outerFill D := by
    refine oC.frontier_subset ?_
    rw [← h.right]
    exact ⟨_, by simp, rfl⟩
  have cr : ∀ u ∈ unitInterval, ∃ w ∈ closedStrip m, M.run u = pt w := by
    intro u hu
    obtain ⟨w, hw, e⟩ := cross_trace h.pos hM (show M.run u ∈ M.trace from ⟨u, hu, rfl⟩)
    exact ⟨w, hw, e.symm⟩
  have hr : Continuous M.run := N17_2Window.continuous_run M
  have cg : ContinuousOn (fun u => value (M.run u)) unitInterval := by
    intro u hu
    obtain ⟨w, -, e⟩ := cr u hu
    have c : ContinuousAt value (M.run u) := by rw [e]; exact IGBlueprint.Lib.N1_1.continuousAt_value _
    exact (ContinuousAt.comp (g := value) (f := M.run) (x := u) c hr.continuousAt).continuousWithinAt
  have g0 : value (M.run 0) = (y0 : ℂ) * Complex.I := by
    rw [show M.run 0 = pt ((y0 : ℂ) * Complex.I) from hM.start]; rfl
  have g1 : value (M.run 1) = (m : ℂ) + (y1 : ℂ) * Complex.I := by
    rw [show M.run 1 = pt ((m : ℂ) + (y1 : ℂ) * Complex.I) from hM.finish]; rfl
  have inside : ∀ u ∈ Ioo (0 : ℝ) 1, value (M.run u) ∈ openStrip m := by
    intro u hu
    obtain ⟨w, hw, e⟩ := hM.inside (show M.run u ∈ M.openTrace from ⟨u, hu, rfl⟩)
    rw [← e]; exact hw
  have ml : ∀ u ∈ unitInterval, value (M.run u) ∈ range (IGBlueprint.Lib.N77_4Band.lineOf M) := by
    intro u hu
    rw [(IGBlueprint.Lib.N77_4Band.line_of h.pos hM).range_eq]
    refine Or.inl (Or.inr ?_)
    obtain ⟨w, -, e⟩ := cr u hu
    show pt (value (M.run u)) ∈ M.trace
    rw [show pt (value (M.run u)) = M.run u by rw [e]; rfl]
    exact ⟨u, hu, rfl⟩
  have out : ∀ u ∈ Ioo (0 : ℝ) 1, φ (value (M.run u)) ∉ innerFill A ∪ outerFill D := by
    intro u hu
    have : φ (value (M.run u)) ∈ φ '' openStrip m := ⟨_, inside u hu, rfl⟩
    rw [h.onto] at this; exact this
  have inj : InjOn (fun u => φ (value (M.run u))) unitInterval := by
    intro u hu v hv e
    dsimp only at e
    have split : ∀ s ∈ unitInterval, s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : ℝ) 1 := by
      intro s hs
      rcases hs.1.eq_or_lt with c | c
      · exact Or.inl c.symm
      rcases hs.2.eq_or_lt with d | d
      · exact Or.inr (Or.inl d)
      exact Or.inr (Or.inr ⟨c, d⟩)
    have E0 : φ (value (M.run 0)) ∈ innerFill A := by rw [g0]; exact e0
    have E1 : φ (value (M.run 1)) ∈ outerFill D := by rw [g1]; exact e1
    have ends : ∀ s, s = 0 ∨ s = 1 → φ (value (M.run s)) ∈ innerFill A ∪ outerFill D := by
      rintro s (rfl | rfl)
      · exact Or.inl E0
      · exact Or.inr E1
    have mixed : ∀ s t, (s = 0 ∨ s = 1) → t ∈ Ioo (0 : ℝ) 1 →
        φ (value (M.run s)) ≠ φ (value (M.run t)) := fun s t cs ct c => out t ct (c ▸ ends s cs)
    rcases split u hu with cu | cu | cu <;> rcases split v hv with cv | cv | cv
    · rw [cu, cv]
    · rw [cu, cv] at e; exact (hdis.le_bot ⟨E0, e ▸ E1⟩).elim
    · exact (mixed u v (Or.inl cu) cv e).elim
    · rw [cu, cv] at e; exact (hdis.le_bot ⟨e ▸ E0, E1⟩).elim
    · rw [cu, cv]
    · exact (mixed u v (Or.inr cu) cv e).elim
    · exact (mixed v u (Or.inl cv) cu e.symm).elim
    · exact (mixed v u (Or.inr cv) cu e.symm).elim
    obtain ⟨k, hk⟩ := h.deck _ (inside u cu) _ (inside v cv) e
    have k0 : k = 0 := by
      by_contra k0
      refine sep k k0 _ (ml u hu) ?_
      rw [← hk]; exact ml v hv
    rw [k0, Int.cast_zero, zero_mul, add_zero] at hk
    obtain ⟨w, -, a⟩ := cr u hu
    obtain ⟨z, -, b⟩ := cr v hv
    have ab : M.run u = M.run v := by
      rw [a, b] at hk ⊢
      exact congrArg pt hk.symm
    exact hM.simple hu hv ab
  refine ⟨⟨cg, g0, g1, inside, inj⟩, ?_, ml, e0, e1⟩
  have c : ContinuousOn (fun z => φ (value z)) (M.run '' unitInterval) :=
    (push_cont h.cont).mono (cross_trace h.pos hM)
  show M.map (fun z => φ (value z)) = _
  rw [show (φ ∘ fun u => value (M.run u)) = (fun z => φ (value z)) ∘ M.run from rfl,
    ← IGBlueprint.Lib.N77_4Narrow.map_ofFun hr.continuousOn c, IGBlueprint.Lib.N77_4Narrow.ofFun_run_eq]

theorem line_translate {a : Passage} (ha : a.line) (i : ℤ) : (a.translate i).line := by
  obtain ⟨hI, hc, hi, hb, ht⟩ := ha
  have d : Continuous fun x : ℂ => IGBlueprint.deck i x := by unfold IGBlueprint.deck; fun_prop
  have re : Complex.re ∘ (IGBlueprint.deck i ∘ a.pos) = Complex.re ∘ a.pos := by
    funext t; simp [IGBlueprint.deck]
  refine ⟨hI, d.comp hc, ?_, ?_, ?_⟩
  · refine Function.Injective.comp (g := IGBlueprint.deck i) (f := a.pos) (fun x y e => ?_) hi
    unfold IGBlueprint.deck at e
    exact add_right_cancel e
  · show Tendsto (Complex.re ∘ (IGBlueprint.deck i ∘ a.pos)) atBot atBot
    rw [re]; exact hb
  · show Tendsto (Complex.re ∘ (IGBlueprint.deck i ∘ a.pos)) atTop atTop
    rw [re]; exact ht

theorem lifts_translate {a : Passage} {X : Curve} (h : a.lifts X) (i : ℤ) : (a.translate i).lifts X := by
  have l := line_translate h.1 i
  refine ⟨l, ?_⟩
  obtain ⟨G, cG, G0, G1, eG, mG⟩ := IGBlueprint.Lib.N77_4Exchange.lift_fun h.1
  obtain ⟨G', cG', G0', G1', eG', mG'⟩ := IGBlueprint.Lib.N77_4Exchange.lift_fun l
  rw [mG', ← h.2, mG]
  refine IGBlueprint.Lib.N5_2.ofFun_congr fun t ht => ?_
  rcases ht.1.eq_or_lt with c | c
  · rw [← c, G0, G0']
  rcases ht.2.eq_or_lt with d | d
  · rw [d, G1, G1']
  rw [← eG t ⟨c, d⟩, ← eG' t ⟨c, d⟩]
  show pt (Complex.exp (IGBlueprint.deck i (a.pos (IGBlueprint.Lib.N29_5.logit t)))) = _
  rw [IGBlueprint.Lib.N77_4Surgery.exp_deck]

theorem range_translate (a : Passage) (i : ℤ) : range (a.translate i).pos = IGBlueprint.deck i '' range a.pos :=
  range_comp (IGBlueprint.deck i) a.pos

theorem image_deck (i j : ℤ) (S : Set ℂ) :
    IGBlueprint.deck i '' (IGBlueprint.deck j '' S) = IGBlueprint.deck (i + j) '' S := by
  rw [image_image]
  exact image_congr fun z _ => IGBlueprint.Lib.N77_4Surgery.deck_deck i j z

open StubStrip IGBlueprint.Lib.N77_4Band in
/-- Beside a first arc there is a second arc with any admissible ends. -/
theorem strip_move (m a0 a1 b0 b1 b0' b1' : ℝ) (hm : 0 < m) (M N M' N' : Curve)
    (h : StripPair m a0 a1 M N b0 b1) (h' : StripPair m a0 a1 M' N' b0' b1') :
    ∃ N'' : Curve, StripPair m a0 a1 M N'' b0' b1' := by
  obtain ⟨hM, hN, e0, e1, f0, f1, d1, d2⟩ := h
  obtain ⟨-, -, g0, g1, k0, k1, -, -⟩ := h'
  have LM := line_of hm hM
  have LN := line_of hm hN
  have XY : IGBlueprint.Lib.N77_4Band.Lt m a0 a1 b0 b1 (IGBlueprint.Lib.N77_4Band.lineOf M)
      (IGBlueprint.Lib.N77_4Band.lineOf N) := ⟨LM.wall hm, LN.wall hm, e0, e1, d1⟩
  have YX : IGBlueprint.Lib.N77_4Band.Lt m b0 b1 (a0 + fullTurn) (a1 + fullTurn)
      (IGBlueprint.Lib.N77_4Band.lineOf N)
      (fun t => IGBlueprint.Lib.N77_4Band.lineOf M t + (fullTurn : ℂ) * Complex.I) :=
    ⟨LN.wall hm, (LM.wall hm).shift fullTurn, f0, f1, d2⟩
  obtain ⟨c, Lc, l1, l2⟩ := between hm (XY.trans YX hm) (y0 := b0') (y1 := b1') ⟨g0, k0⟩ ⟨g1, k1⟩
  exact ⟨c, hM, Lc.cross, g0, g1, k0, k1, l1.disj, l2.disj⟩

open StubStrip IGBlueprint.Lib.N77_4Band in
/-- IG.tex 35143-35168 in the strip: `N77_4Chain.chain` with one landing point on each side. -/
theorem strip_chain (m a0 a1 b0 b1 : ℝ) (hm : 0 < m) (M N M' N' : Curve)
    (h : StripPair m a0 a1 M N b0 b1) (h' : StripPair m a0 a1 M' N' b0 b1) :
    ∃ (K : ℕ) (r s : ℕ → Curve), r 0 = N ∧ r K = N' ∧
      ∀ k < K, StripPair m a0 a1 (s k) (r k) b0 b1 ∧ StripPair m a0 a1 (s k) (r (k+1)) b0 b1 := by
  obtain ⟨hM, hN, e0, e1, f0, f1, -, -⟩ := id h
  set E : Bool → Set Sph := fun t => if t then {N.finish} else {M.finish} with hEdef
  have Ef : E false = {M.finish} := rfl
  have Et : E true = {N.finish} := rfl
  have ab : b0 - a0 ∈ Ioo 0 fullTurn := ⟨by linarith, by linarith⟩
  have hE : ∀ s, E s ⊆ IGBlueprint.Lib.N77_4Chain.oneEdge m := by
    intro t z hz
    cases t
    · rw [Ef, mem_singleton_iff] at hz
      rw [hz, hM.finish]
      exact ⟨_, by simp, rfl⟩
    · rw [Et, mem_singleton_iff] at hz
      rw [hz, hN.finish]
      exact ⟨_, by simp, rfl⟩
  have conv : ∀ X Y, StripPair m a0 a1 X Y b0 b1 → IGBlueprint.Lib.N77_4Chain.Good m a0 b0 E (X, Y) := by
    rintro X Y ⟨hX, hY, -, -, -, -, d1, d2⟩
    have LX := line_of hm hX
    have LY := line_of hm hY
    have XY : IGBlueprint.Lib.N77_4Band.Lt m a0 a1 b0 b1 (IGBlueprint.Lib.N77_4Band.lineOf X)
        (IGBlueprint.Lib.N77_4Band.lineOf Y) := ⟨LX.wall hm, LY.wall hm, e0, e1, d1⟩
    have YX : IGBlueprint.Lib.N77_4Band.Lt m b0 b1 (a0 + fullTurn) (a1 + fullTurn)
        (IGBlueprint.Lib.N77_4Band.lineOf Y)
        (fun t => IGBlueprint.Lib.N77_4Band.lineOf X t + (fullTurn : ℂ) * Complex.I) :=
      ⟨LY.wall hm, (LX.wall hm).shift fullTurn, f0, f1, d2⟩
    have back := (YX.shift (-fullTurn)).range_lo hm
    have e : (fun t => IGBlueprint.Lib.N77_4Band.lineOf X t + (fullTurn : ℂ) * Complex.I +
        ((-fullTurn : ℝ) : ℂ) * Complex.I) = IGBlueprint.Lib.N77_4Band.lineOf X := by
      funext t; push_cast; ring
    rw [e] at back
    have e' : IGBlueprint.Lib.N77_4Chain.D (-1) (IGBlueprint.Lib.N77_4Chain.L m Y) =
        fun t => IGBlueprint.Lib.N77_4Band.lineOf Y t + ((-fullTurn : ℝ) : ℂ) * Complex.I := by
      funext t
      change deck (-1) (IGBlueprint.Lib.N77_4Band.lineOf Y t) = _
      unfold deck; push_cast; ring
    refine IGBlueprint.Lib.N77_4Chain.good_of_lines hm (d := a1) (e := b1)
      ⟨hX.simple, hX.start, hX.finish, hX.inside⟩ ⟨hY.simple, hY.start, hY.finish, hY.inside⟩
      ?_ ?_ ?_ (XY.range_lo hm)
    · rw [Ef, mem_singleton_iff, hX.finish, hM.finish]
    · rw [Et, mem_singleton_iff, hY.finish, hN.finish]
    · rw [e']; exact back
  have back : ∀ X Y, IGBlueprint.Lib.N77_4Chain.Good m a0 b0 E (X, Y) →
      StripPair m a0 a1 X Y b0 b1 := by
    intro X Y hG
    obtain ⟨d, e, hX, hY, h1, h2⟩ := IGBlueprint.Lib.N77_4Chain.lines_of_good hm ab hE hG
    have hXE : X.finish = M.finish := hG.1.2.1
    have hYE : Y.finish = N.finish := hG.1.2.2
    have ed : d = a1 := by
      have := congrArg (fun p => (value p).im) (hX.2.2.1.symm.trans (hXE.trans hM.finish))
      simpa [value, pt] using this
    have ee : e = b1 := by
      have := congrArg (fun p => (value p).im) (hY.2.2.1.symm.trans (hYE.trans hN.finish))
      simpa [value, pt] using this
    subst ed ee
    have off : ∀ (f : ℝ → ℂ) z, z ∈ IGBlueprint.Lib.N29_1.downSet f → z ∉ range f := by
      intro f z hz
      obtain ⟨y, hy⟩ := Filter.Eventually.exists hz
      exact connectedComponentIn_subset _ _ hy
    refine ⟨⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2⟩, ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2⟩,
      e0, e1, f0, f1, ?_, ?_⟩
    · refine disjoint_left.2 fun z hz hz' => ?_
      exact off _ z (h2 hz) hz'
    · rw [disjoint_left]
      rintro z ⟨t, rfl⟩ ⟨u, hu⟩
      have k := h1 ⟨t, rfl⟩
      have q : IGBlueprint.Lib.N77_4Chain.D (-1) (IGBlueprint.Lib.N77_4Chain.L m Y) t =
          IGBlueprint.Lib.N77_4Band.lineOf X u := by
        change deck (-1) (IGBlueprint.Lib.N77_4Band.lineOf Y t) = _
        rw [← hu]; unfold deck; push_cast; ring
      rw [q] at k
      exact off _ _ k ⟨u, rfl⟩
  have pl : IGBlueprint.Lib.N77_4Chain.Planar := IGBlueprint.Lib.N77_4Between.arcBetween
  obtain ⟨K, r, s, r0, rK, H⟩ := IGBlueprint.Lib.N77_4Chain.chain pl m a0 b0 hm ab E hE
    (fun t => by cases t <;> exact isPreconnected_singleton)
    (fun y z hy hz k hk => by
      rw [Ef, mem_singleton_iff, hM.finish] at hy
      rw [Et, mem_singleton_iff, hN.finish] at hz
      have y1 : y = a1 := by
        have := congrArg (fun p => (value p).im) hy
        simpa [value, pt] using this
      have z1 : z = b1 := by
        have := congrArg (fun p => (value p).im) hz
        simpa [value, pt] using this
      subst y1 z1
      have p1 : (-1 : ℝ) < k := by
        have := fullTurn_pos'
        nlinarith
      have p2 : (k : ℝ) < 0 := by
        have := fullTurn_pos'
        nlinarith
      have q1 : -1 < k := by exact_mod_cast p1
      have q2 : k < 0 := by exact_mod_cast p2
      omega)
    (M, N) (M', N') (conv _ _ h) (conv _ _ h')
  exact ⟨K, r, s, r0, rK, fun k hk => ⟨back _ _ (H k hk).1, back _ _ (H k hk).2.1⟩⟩

/-- The order of the lifts is the one of the old pair. -/
theorem push_lifts (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ)
    (φ : ℂ → Sph) (h : StubChart A D m φ) (a0 a1 b0 b1 : ℝ) (E F M0 N0 M N : Curve)
    (hE : E.trace ⊆ innerFill A) (hF : F.trace ⊆ outerFill D) (h0 : StripPair m a0 a1 M0 N0 b0 b1)
    (hE0 : E.finish = (push φ N0).start) (hF0 : F.start = (push φ N0).finish)
    (hk : keepsStubs A D j ((A.join (push φ M0)).join D, (E.join (push φ N0)).join F))
    (h1 : StripPair m a0 a1 M N b0 b1)
    (M00 : (push φ M0).start = A.finish) (M01 : (push φ M0).finish = D.start) :
    orderedLifts (heldLift ((A.join (push φ M)).join D)) (relativeLift (heldLift ((A.join (push φ M)).join D)) ((E.join (push φ N)).join F))
      ((A.join (push φ M)).join D, (E.join (push φ N)).join F) := by
  have T0 : 0 < fullTurn := fullTurn_pos'
  have pe := push_ends A D m φ h
  obtain ⟨As, -, Df, -⟩ := keeps_ends hk
  obtain ⟨Λ, ch, lim⟩ := push_chart A D m φ h As Df
  have ord0 := hk.2.2.2.2.2.2.2
  set p0 := heldLift ((A.join (push φ M0)).join D) with hp0
  set q0 := relativeLift p0 ((E.join (push φ N0)).join F) with hq0
  have iA : A.trace ⊆ innerFill A := fun z hz h => connectedComponentIn_subset _ _ h hz
  have iD : D.trace ⊆ outerFill D := fun z hz h => connectedComponentIn_subset _ _ h hz
  -- the arcs
  have arcM : ∀ Y Z : Curve, StripPair m a0 a1 Y Z b0 b1 →
      IGBlueprint.Lib.N77_4Surgery.Arc m φ ((a0 : ℂ) * Complex.I) ((m : ℂ) + (a1 : ℂ) * Complex.I)
          (fun u => value (Y.run u)) ∧
        push φ Y = Curve.ofFun (φ ∘ fun u => value (Y.run u)) ∧
        (∀ u ∈ unitInterval, value (Y.run u) ∈ range (IGBlueprint.Lib.N77_4Band.lineOf Y)) ∧
        φ ((a0 : ℂ) * Complex.I) ∈ innerFill A ∧ φ ((m : ℂ) + (a1 : ℂ) * Complex.I) ∈ outerFill D :=
    fun Y Z k => cross_arc A D hdis m φ h a0 a1 Y k.1 (strip_sep h.pos k).1
  have arcN : ∀ Y Z : Curve, StripPair m a0 a1 Y Z b0 b1 →
      IGBlueprint.Lib.N77_4Surgery.Arc m φ ((b0 : ℂ) * Complex.I) ((m : ℂ) + (b1 : ℂ) * Complex.I)
          (fun u => value (Z.run u)) ∧
        push φ Z = Curve.ofFun (φ ∘ fun u => value (Z.run u)) ∧
        (∀ u ∈ unitInterval, value (Z.run u) ∈ range (IGBlueprint.Lib.N77_4Band.lineOf Z)) ∧
        φ ((b0 : ℂ) * Complex.I) ∈ innerFill A ∧ φ ((m : ℂ) + (b1 : ℂ) * Complex.I) ∈ outerFill D := by
    exact fun Y Z k => cross_arc A D hdis m φ h b0 b1 Z k.2.1 (strip_sep h.pos k).2.2
  -- disjointness of the arcs of a pair
  have re0 : ∀ (y : ℝ), ((y : ℂ) * Complex.I).re = 0 := fun y => by simp
  have dMN : ∀ Y Z : Curve, StripPair m a0 a1 Y Z b0 b1 → ∀ i : ℤ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      value (Y.run u) ≠ IGBlueprint.deck i (value (Z.run v)) ∧
      value (Z.run v) ≠ IGBlueprint.deck i (value (Y.run u)) := by
    intro Y Z k i u hu v hv
    have s := (strip_sep h.pos k).2.1
    have ly := (arcM Y Z k).2.2.1 u (Ioo_subset_Icc_self hu)
    have lz := (arcN Y Z k).2.2.1 v (Ioo_subset_Icc_self hv)
    constructor
    · intro e
      refine s (-i) _ ly ?_
      rw [show value (Y.run u) + ((-i : ℤ) : ℂ) * period = value (Z.run v) by
        rw [e]; unfold IGBlueprint.deck period; push_cast; ring]
      exact lz
    · intro e
      refine s i _ ly ?_
      rw [show value (Y.run u) + (i : ℂ) * period = value (Z.run v) by
        rw [e]; unfold IGBlueprint.deck period; ring]
      exact lz
  have noint : ∀ i : ℤ, b0 - a0 ≠ (i : ℝ) * fullTurn := by
    intro i e
    obtain ⟨-, -, c1, -, c3, -⟩ := h0
    have p : 0 < (i : ℝ) * fullTurn := by linarith
    have q : (i : ℝ) * fullTurn < 1 * fullTurn := by linarith
    have p' : (0 : ℝ) < i := pos_of_mul_pos_left p T0.le
    have q' : (i : ℝ) < 1 := lt_of_mul_lt_mul_right q T0.le
    have : (0 : ℤ) < i := by exact_mod_cast p'
    have : i < (1 : ℤ) := by exact_mod_cast q'
    omega
  have wfar : ∀ (y z z' : ℝ) (Y : Curve), IGBlueprint.Lib.N77_4Surgery.Arc m φ ((z : ℂ) * Complex.I)
        ((m : ℂ) + (z' : ℂ) * Complex.I) (fun u => value (Y.run u)) →
      (∀ i : ℤ, y - z ≠ (i : ℝ) * fullTurn) → ∀ i : ℤ, ∀ v ∈ unitInterval,
        (y : ℂ) * Complex.I ≠ IGBlueprint.deck i (value (Y.run v)) := by
    intro y z z' Y ar ne i v hv e
    have re := congrArg Complex.re e
    rw [re0] at re
    have dre : (IGBlueprint.deck i (value (Y.run v))).re = (value (Y.run v)).re := by simp [IGBlueprint.deck]
    rw [dre] at re
    rcases hv.1.eq_or_lt with c | c
    · have g0 : value (Y.run v) = (z : ℂ) * Complex.I := by rw [← c]; exact ar.g0
      rw [g0] at e
      have im := congrArg Complex.im e
      simp [IGBlueprint.deck] at im
      exact ne i (by rw [im]; ring)
    rcases hv.2.eq_or_lt with d | d
    · have g1 : value (Y.run v) = (m : ℂ) + (z' : ℂ) * Complex.I := by rw [d]; exact ar.g1
      rw [g1] at re
      simp at re
      exact h.pos.ne re
    have := (ar.mem ⟨c, d⟩).1
    exact this.ne re
  have dwM : ∀ Y Z : Curve, StripPair m a0 a1 Y Z b0 b1 → ∀ i : ℤ, ∀ v ∈ unitInterval,
      (a0 : ℂ) * Complex.I ≠ IGBlueprint.deck i (value (Z.run v)) := fun Y Z k =>
    wfar a0 b0 b1 Z (arcN Y Z k).1 fun i e => noint (-i) (by push_cast; linarith)
  have dwN : ∀ Y Z : Curve, StripPair m a0 a1 Y Z b0 b1 → ∀ i : ℤ, ∀ v ∈ unitInterval,
      (b0 : ℂ) * Complex.I ≠ IGBlueprint.deck i (value (Y.run v)) := fun Y Z k =>
    wfar b0 a0 a1 Y (arcM Y Z k).1 noint
  -- the two surgeries
  have walls : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ closedStrip m ∧ (m : ℂ) + (y : ℂ) * Complex.I ∈ closedStrip m := by
    intro y
    exact ⟨by simp [closedStrip, h.pos.le], by simp [closedStrip, h.pos.le]⟩
  have wre : ∀ y : ℝ, ((y : ℂ) * Complex.I).re ∈ Icc 0 m ∧ ((m : ℂ) + (y : ℂ) * Complex.I).re ∈ Icc 0 m :=
    fun y => ⟨(walls y).1, (walls y).2⟩
  have AM0 := arcM M0 N0 h0
  have AN0 := arcN M0 N0 h0
  have Ef : A.finish = φ ((a0 : ℂ) * Complex.I) := by rw [← M00, (pe _ _ M0 h0.1).1]
  have Fs : D.start = φ ((m : ℂ) + (a1 : ℂ) * Complex.I) := by rw [← M01, (pe _ _ M0 h0.1).2]
  have Ef' : E.finish = φ ((b0 : ℂ) * Complex.I) := by rw [hE0, (pe _ _ N0 h0.2.1).1]
  have Fs' : F.start = φ ((m : ℂ) + (b1 : ℂ) * Complex.I) := by rw [hF0, (pe _ _ N0 h0.2.1).2]
  have ne1 : φ ((a0 : ℂ) * Complex.I) ≠ φ ((m : ℂ) + (a1 : ℂ) * Complex.I) := fun e =>
    hdis.le_bot ⟨AM0.2.2.2.1, e ▸ AM0.2.2.2.2⟩
  have ne2 : φ ((b0 : ℂ) * Complex.I) ≠ φ ((m : ℂ) + (b1 : ℂ) * Complex.I) := fun e =>
    hdis.le_bot ⟨AN0.2.2.2.1, e ▸ AN0.2.2.2.2⟩
  have Zends := lift_ends ord0.2.1
  have NZ : (push φ N0).finish = F.start := hF0.symm
  have EN : E.finish = (push φ N0).start := hE0
  have cZ := IGBlueprint.Lib.N77_4Stubs.continuousOn_three EN NZ
  rw [IGBlueprint.Lib.N77_4Stubs.join_join EN NZ, IGBlueprint.Lib.N4_3Rep.start_ofFun cZ,
    IGBlueprint.Lib.N77_4Narrow.finish_ofFun cZ] at Zends
  have Es : E.start = pt 0 := by
    have := Zends.1
    rw [three_first E _ F (by norm_num), mul_zero] at this
    exact this
  have Ff : F.finish = pole := by
    have := Zends.2
    rw [three_last NZ (by norm_num), show (3 : ℝ) * 1 - 2 = 1 by norm_num] at this
    exact this
  have SX := IGBlueprint.Lib.N77_4Surgery.surgery ch A D ((a0 : ℂ) * Complex.I) ((m : ℂ) + (a1 : ℂ) * Complex.I)
    (wre a0).1 (wre a1).2 (lim _ (walls a0).1) (lim _ (walls a1).2) ne1 (Or.inl AM0.2.2.2.1)
    (Or.inr AM0.2.2.2.2) As Df Ef Fs (iA.trans subset_union_left) (iD.trans subset_union_right) AM0.1 p0
    ord0.1.1 (by rw [← AM0.2.1]; exact ord0.1.2)
  have SZ := IGBlueprint.Lib.N77_4Surgery.surgery ch E F ((b0 : ℂ) * Complex.I) ((m : ℂ) + (b1 : ℂ) * Complex.I)
    (wre b0).1 (wre b1).2 (lim _ (walls b0).1) (lim _ (walls b1).2) ne2 (Or.inl AN0.2.2.2.1)
    (Or.inr AN0.2.2.2.2) Es Ff Ef' Fs' (hE.trans subset_union_left) (hF.trans subset_union_right) AN0.1 q0
    ord0.2.1.1 (by rw [← AN0.2.1]; exact ord0.2.1.2)
  obtain ⟨TX, kX, hTX, SX⟩ := SX
  obtain ⟨TZ, kZ, hTZ, SZ⟩ := SZ
  set RX : Curve → Set ℂ := fun Y => IGBlueprint.Lib.N77_4Surgery.ran Λ TX kX (fun u => value (Y.run u)) with hRX
  set RZ : Curve → Set ℂ := fun Z => IGBlueprint.Lib.N77_4Surgery.ran Λ TZ kZ (fun u => value (Z.run u)) with hRZ
  have lX : ∀ Y Z : Curve, StripPair m a0 a1 Y Z b0 b1 → ∀ n : ℤ, ∃ a : Passage, a.line ∧
      a.lifts ((A.join (push φ Y)).join D) ∧ range a.pos = IGBlueprint.deck n '' RX Y := by
    intro Y Z k n
    obtain ⟨a, al, am, ar⟩ := (SX _ (arcM Y Z k).1).1
    have l : a.lifts ((A.join (push φ Y)).join D) := ⟨al, by rw [(arcM Y Z k).2.1]; exact am⟩
    exact ⟨a.translate n, line_translate al n, lifts_translate l n, by rw [range_translate, ar]⟩
  have lZ : ∀ Y Z : Curve, StripPair m a0 a1 Y Z b0 b1 → ∀ n : ℤ, ∃ a : Passage, a.line ∧
      a.lifts ((E.join (push φ Z)).join F) ∧ range a.pos = IGBlueprint.deck n '' RZ Z := by
    intro Y Z k n
    obtain ⟨a, al, am, ar⟩ := (SZ _ (arcN Y Z k).1).1
    have l : a.lifts ((E.join (push φ Z)).join F) := ⟨al, by rw [(arcN Y Z k).2.1]; exact am⟩
    exact ⟨a.translate n, line_translate al n, lifts_translate l n, by rw [range_translate, ar]⟩
  -- the invariant
  set Ord : Curve → Curve → ℤ → Prop := fun Y Z d => ∀ i : ℤ, ∀ a b c : Passage, a.line → b.line → c.line →
    range a.pos = IGBlueprint.deck i '' RX Y → range b.pos = IGBlueprint.deck (i + d) '' RZ Z →
    range c.pos = IGBlueprint.deck (i + 1) '' RX Y →
    IGBlueprint.Lib.N77_4Swap.Low a b ∧ IGBlueprint.Lib.N77_4Swap.Low b c ∧ ¬ a.sharedAny b ∧ ¬ b.sharedAny c
    with hOrd
  -- change of the second arc
  have chN : ∀ (Y Z Z' : Curve) (d : ℤ), StripPair m a0 a1 Y Z b0 b1 → StripPair m a0 a1 Y Z' b0 b1 →
      Ord Y Z d → Ord Y Z' d := by
    intro Y Z Z' d k k' o i a b' c al bl cl ar br cr
    obtain ⟨b, bl0, -, br0⟩ := lZ Y Z k (i + d)
    obtain ⟨p1, p2, p3, p4⟩ := o i a b c al bl0 cl ar br0 cr
    exact IGBlueprint.Lib.N77_4Surgery.move ch al bl0 bl cl p1 p2 p3 p4 (arcN Y Z k).1 (arcN Y Z' k').1
      (arcM Y Z k).1 (re0 b0) (fun n u hu v hv => (dMN Y Z k n v hv u hu).2)
      (fun n u hu v hv => (dMN Y Z' k' n v hv u hu).2) (dwN Y Z k) hTX ar cr br0 br
  -- change of the first arc
  have chM : ∀ (Y Y' Z : Curve) (d : ℤ), StripPair m a0 a1 Y Z b0 b1 → StripPair m a0 a1 Y' Z b0 b1 →
      Ord Y Z d → Ord Y' Z d := by
    intro Y Y' Z d k k' o i a' b c' al bl cl ar br cr
    have dg : ∀ W : Curve, StripPair m a0 a1 W Z b0 b1 → ∀ n : ℤ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
        value (W.run u) ≠ IGBlueprint.deck n (value (Z.run v)) := fun W kw n u hu v hv => (dMN W Z kw n u hu v hv).1
    have e1 : i - 1 + 1 = i := by ring
    obtain ⟨bm, bml, -, bmr⟩ := lZ Y Z k (i - 1 + d)
    obtain ⟨bp, bpl, -, bpr⟩ := lZ Y Z k (i + 1 + d)
    obtain ⟨as, asl, -, asr⟩ := lX Y Z k i
    obtain ⟨cs, csl, -, csr⟩ := lX Y Z k (i + 1)
    obtain ⟨am, aml, -, amr⟩ := lX Y Z k (i - 1)
    obtain ⟨cp, cpl, -, cpr⟩ := lX Y Z k (i + 1 + 1)
    have q1 := o (i - 1) am bm as aml bml asl amr bmr (by rw [e1]; exact asr)
    have q2 := o i as b cs asl bl csl asr br csr
    have q3 := o (i + 1) cs bp cp csl bpl cpl csr bpr cpr
    have first := IGBlueprint.Lib.N77_4Surgery.move ch bml asl al bl q1.2.1 q2.1 q1.2.2.2 q2.2.2.1
      (arcM Y Z k).1 (arcM Y' Z k').1 (arcN Y Z k).1 (re0 a0) (dg Y k) (dg Y' k') (dwM Y Z k) hTZ bmr br asr ar
    have second := IGBlueprint.Lib.N77_4Surgery.move ch bl csl cl bpl q2.2.1 q3.1 q2.2.2.2 q3.2.2.1
      (arcM Y Z k).1 (arcM Y' Z k').1 (arcN Y Z k).1 (re0 a0) (dg Y k) (dg Y' k') (dwM Y Z k) hTZ br bpr csr cr
    exact ⟨first.2.1, second.1, first.2.2.2, second.2.2.1⟩
  -- the old pair
  obtain ⟨jX, hjX⟩ : ∃ n : ℤ, range p0.pos = IGBlueprint.deck n '' RX M0 :=
    (SX _ AM0.1).2 p0 ord0.1.1 (by rw [← AM0.2.1]; exact ord0.1.2)
  obtain ⟨jZ, hjZ⟩ : ∃ n : ℤ, range q0.pos = IGBlueprint.deck n '' RZ N0 :=
    (SZ _ AN0.1).2 q0 ord0.2.1.1 (by rw [← AN0.2.1]; exact ord0.2.1.2)
  set d : ℤ := jZ - jX with hd
  have base : Ord M0 N0 d := by
    set As : ℤ → Passage := fun i => p0.translate (i - jX) with hAs
    set Bs : ℤ → Passage := fun i => q0.translate (i - jX) with hBs
    have asl : ∀ i, (As i).line := fun i => line_translate ord0.1.1 _
    have bsl : ∀ i, (Bs i).line := fun i => line_translate ord0.2.1.1 _
    have asr : ∀ i, range (As i).pos = IGBlueprint.deck i '' RX M0 := by
      intro i
      show range (p0.translate (i - jX)).pos = _
      rw [range_translate, hjX, image_deck, sub_add_cancel]
    have bsr : ∀ i, range (Bs i).pos = IGBlueprint.deck (i + d) '' RZ N0 := by
      intro i
      show range (q0.translate (i - jX)).pos = _
      rw [range_translate, hjZ, image_deck, show i - jX + jZ = i + d by rw [hd]; ring]
    have spec : ∀ i, IGBlueprint.Lib.N77_4Swap.Low (As i) (Bs i) ∧
        IGBlueprint.Lib.N77_4Swap.Low (Bs i) (As (i + 1)) ∧
        ¬ (As i).sharedAny (Bs i) ∧ ¬ (Bs i).sharedAny (As (i + 1)) := by
      intro i
      obtain ⟨l1, l2, n1, n2, -⟩ := ord0.2.2 (i - jX)
      have e : As (i + 1) = p0.translate (i - jX + 1) := by
        show p0.translate (i + 1 - jX) = _
        rw [show i + 1 - jX = i - jX + 1 by ring]
      rw [e]
      exact ⟨l1, l2, n1, n2⟩
    intro i a b c al bl cl ar br cr
    have e1 : i - 1 + 1 = i := by ring
    have dg : ∀ n : ℤ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
        value (M0.run u) ≠ IGBlueprint.deck n (value (N0.run v)) :=
      fun n u hu v hv => (dMN M0 N0 h0 n u hu v hv).1
    have dg2 : ∀ n : ℤ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
        value (N0.run u) ≠ IGBlueprint.deck n (value (M0.run v)) :=
      fun n u hu v hv => (dMN M0 N0 h0 n v hv u hu).2
    have s1 := IGBlueprint.Lib.N77_4Surgery.move ch (asl i) (bsl i) bl (asl (i + 1)) (spec i).1 (spec i).2.1
      (spec i).2.2.1 (spec i).2.2.2 AN0.1 AN0.1 AM0.1 (re0 b0) dg2 dg2 (dwN M0 N0 h0) hTX (asr i) (asr (i + 1))
      (bsr i) br
    have q1 := spec (i - 1)
    rw [e1] at q1
    have s2 := IGBlueprint.Lib.N77_4Surgery.move ch (bsl (i - 1)) (asl i) al bl q1.2.1 s1.1 q1.2.2.2 s1.2.2.1
      AM0.1 AM0.1 AN0.1 (re0 a0) dg dg (dwM M0 N0 h0) hTZ (bsr (i - 1)) br (asr i) ar
    have q3 := spec (i + 1)
    have s3 := IGBlueprint.Lib.N77_4Surgery.move ch bl (asl (i + 1)) cl (bsl (i + 1)) s1.2.1 q3.1 s1.2.2.2 q3.2.2.1
      AM0.1 AM0.1 AN0.1 (re0 a0) dg dg (dwM M0 N0 h0) hTZ br (bsr (i + 1)) (asr (i + 1)) cr
    exact ⟨s2.2.1, s3.1, s2.2.2.2, s3.2.2.1⟩
  -- step by step to the new pair
  obtain ⟨K, r, s, r0K, rK, hs⟩ := strip_chain m a0 a1 b0 b1 h.pos M0 N0 M N h0 h1
  have all : ∀ k, k ≤ K → ∀ Y, StripPair m a0 a1 Y (r k) b0 b1 → Ord Y (r k) d := by
    intro k
    induction k with
    | zero =>
      intro _ Y kY
      rw [r0K] at kY ⊢
      exact chM M0 Y N0 d h0 kY base
    | succ k ih =>
      intro hkK Y kY
      have st := hs k (by omega)
      have o1 := ih (by omega) (s k) st.1
      have o2 := chN (s k) (r k) (r (k + 1)) d st.1 st.2 o1
      exact chM (s k) Y (r (k + 1)) d st.2 kY o2
  have fin : Ord M N d := by
    have := all K le_rfl M (by rw [rK]; exact h1)
    rwa [rK] at this
  -- the lifts of the new pair
  have hex : ∃ a : Passage, a.lifts ((A.join (push φ M)).join D) ∧
      (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn := by
    obtain ⟨a, -, al, -⟩ := lX M N h1 0
    set n : ℤ := ⌊(a.pos (sInf {s | 0 ≤ (a.pos s).re})).im / fullTurn⌋ with hn
    refine ⟨a.translate (-n), lifts_translate al (-n), ?_⟩
    have same : {s | 0 ≤ ((a.translate (-n)).pos s).re} = {s | 0 ≤ (a.pos s).re} := by
      ext t
      simp [Passage.translate, IGBlueprint.deck]
    rw [same]
    have im : ∀ t, ((a.translate (-n)).pos t).im = (a.pos t).im - (n : ℝ) * fullTurn := by
      intro t
      simp [Passage.translate, IGBlueprint.deck]
      ring
    rw [im]
    have f1 := Int.floor_le ((a.pos (sInf {s | 0 ≤ (a.pos s).re})).im / fullTurn)
    have f2 := Int.lt_floor_add_one ((a.pos (sInf {s | 0 ≤ (a.pos s).re})).im / fullTurn)
    rw [← hn] at f1 f2
    rw [le_div_iff₀ T0] at f1
    rw [div_lt_iff₀ T0] at f2
    exact ⟨by linarith, by linarith⟩
  set p := heldLift ((A.join (push φ M)).join D) with hp
  have sp : p.lifts ((A.join (push φ M)).join D) ∧
      (p.pos (sInf {s | 0 ≤ (p.pos s).re})).im ∈ Ico 0 fullTurn :=
    Classical.epsilon_spec (p := fun a : Passage => a.lifts ((A.join (push φ M)).join D) ∧
      (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn) hex
  obtain ⟨jp, hjp⟩ : ∃ n : ℤ, range p.pos = IGBlueprint.deck n '' RX M :=
    (SX _ (arcM M N h1).1).2 p sp.1.1 (by rw [← (arcM M N h1).2.1]; exact sp.1.2)
  obtain ⟨q, ql, qlf, qr⟩ := lZ M N h1 (jp + d)
  have qo : orderedLifts p q ((A.join (push φ M)).join D, (E.join (push φ N)).join F) := by
    refine ⟨sp.1, qlf, fun i => ?_⟩
    intro a b c
    have al : a.line := line_translate sp.1.1 i
    have bl : b.line := line_translate ql i
    have cl : c.line := line_translate sp.1.1 (i + 1)
    have ar : range a.pos = IGBlueprint.deck (jp + i) '' RX M := by
      show range (p.translate i).pos = _
      rw [range_translate, hjp, image_deck, add_comm]
    have br : range b.pos = IGBlueprint.deck (jp + i + d) '' RZ N := by
      show range (q.translate i).pos = _
      rw [range_translate, qr, image_deck, show i + (jp + d) = jp + i + d by ring]
    have cr : range c.pos = IGBlueprint.deck (jp + i + 1) '' RX M := by
      show range (p.translate (i + 1)).pos = _
      rw [range_translate, hjp, image_deck, show i + 1 + jp = jp + i + 1 by ring]
    obtain ⟨l1, l2, n1, n2⟩ := fin (jp + i) a b c al bl cl ar br cr
    refine ⟨l1, l2, n1, n2, IGBlueprint.Lib.N77_4Exchange.partition al bl cl ?_ l1 l2 n1 n2⟩
    funext t
    show IGBlueprint.deck (i + 1) (p.pos t) = IGBlueprint.deck 1 (IGBlueprint.deck i (p.pos t))
    rw [IGBlueprint.Lib.N77_4Surgery.deck_deck, add_comm]
  have rs := Classical.epsilon_spec (p := fun b : Passage => b.lifts ((E.join (push φ N)).join F) ∧
      orderedLifts p b (p.packedLine.map expPacked, (E.join (push φ N)).join F))
    ⟨q, qlf, by rw [sp.1.2]; exact qo⟩
  have sw : ∀ b : Passage, orderedLifts p b (p.packedLine.map expPacked, (E.join (push φ N)).join F) →
      orderedLifts p b ((A.join (push φ M)).join D, (E.join (push φ N)).join F) := fun b hb => by
    rw [sp.1.2] at hb
    exact hb
  exact sw _ rs.2

/-- Replacing the middle arcs by others with the same strip ends keeps the two stubs, the winding and the order of the
lifts. -/
theorem push_keeps (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ)
    (φ : ℂ → Sph) (h : StubChart A D m φ) (a0 a1 b0 b1 : ℝ) (E F M0 N0 M N : Curve)
    (hE : E.trace ⊆ innerFill A) (hF : F.trace ⊆ outerFill D) (h0 : StripPair m a0 a1 M0 N0 b0 b1)
    (hE0 : E.finish = (push φ N0).start) (hF0 : F.start = (push φ N0).finish)
    (hk : keepsStubs A D j ((A.join (push φ M0)).join D, (E.join (push φ N0)).join F))
    (h1 : StripPair m a0 a1 M N b0 b1)
    (M00 : (push φ M0).start = A.finish) (M01 : (push φ M0).finish = D.start) :
    keepsStubs A D j ((A.join (push φ M)).join D, (E.join (push φ N)).join F) := by
  have v := push_visits A D j hdis m φ h a0 a1 b0 b1 E F M0 N0 M N hE hF h0 hE0 hF0 hk h1 M00 M01
  have t := push_turns A D j hdis m φ h a0 a1 b0 b1 E F M0 N0 M N hE hF h0 hE0 hF0 hk h1 M00 M01
  have l := push_lifts A D j hdis m φ h a0 a1 b0 b1 E F M0 N0 M N hE hF h0 hE0 hF0 hk h1 M00 M01
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := v
  exact ⟨v1, v2, v3, v4, v5, v6, t.trans hk.2.2.2.2.2.2.1, l⟩

end StubStrip

open StubStrip in
/-- Every ribbon pair lifts. The end heights of the first arc do not depend on the pair. -/
theorem stub_lift (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ) (φ : ℂ → Sph)
    (h : StubChart A D m φ) :
    ∃ a0 a1 : ℝ, ∀ B C, ribbonPair B C A D j → ∃ (M N : Curve) (b0 b1 : ℝ), StripPair m a0 a1 M N b0 b1 ∧
      B.model = push φ M ∧ C.model = push φ N := by
  have lifts : ∀ B C, ribbonPair B C A D j → ∃ (y0 y1 z0 z1 : ℝ) (M N : Curve),
      IGBlueprint.Lib.N77_4Band.Cross m y0 y1 M ∧ IGBlueprint.Lib.N77_4Band.Cross m z0 z1 N ∧
      push φ M = B.model ∧ push φ N = C.model := by
    intro B C hBC
    obtain ⟨hA, -, hD, -⟩ := stub_ends A D j B C hBC
    obtain ⟨i1, i2, s1, s2, a, b, c, d⟩ := models_inside A D j B C hdis hA hD hBC
    obtain ⟨y0, y1, M, hM, eM⟩ := arc_lift A D hdis hA hD m φ h B.model s1 i1 a b
    obtain ⟨z0, z1, N, hN, eN⟩ := arc_lift A D hdis hA hD m φ h C.model s2 i2 c d
    exact ⟨y0, y1, z0, z1, M, N, hM, hN, eM, eN⟩
  by_cases ex : ∃ B C, ribbonPair B C A D j
  swap
  · exact ⟨0, 0, fun B C hBC => absurd ⟨B, C, hBC⟩ ex⟩
  obtain ⟨B0, C0, h0⟩ := ex
  obtain ⟨a0, a1, -, -, M0, -, hM0, -, e0, -⟩ := lifts B0 C0 h0
  refine ⟨a0, a1, fun B C hBC => ?_⟩
  obtain ⟨y0, y1, z0, z1, M, N, hM, hN, eM, eN⟩ := lifts B C hBC
  obtain ⟨k, k0, k1⟩ := same_heights A D j hdis m φ h B0 C0 B C h0 hBC M0 M a0 a1 y0 y1 hM0 hM e0 eM
  obtain ⟨hM', eM'⟩ := shift_facts A D m φ h y0 y1 (-k) M hM
  have c0 : y0 + ((-k : ℤ) : ℝ) * fullTurn = a0 := by rw [k0]; push_cast; ring
  have c1 : y1 + ((-k : ℤ) : ℝ) * fullTurn = a1 := by rw [k1]; push_cast; ring
  rw [c0, c1] at hM'
  obtain ⟨-, vC, -, -, dBC, -, eB, xB, E, F, hE, hF, iE, iF, hk⟩ := id hBC
  have vB := hBC.1
  have cs : C.model.start = C.entry := vC.2.2.2.2.2.1
  have cf : C.model.finish = C.exit := vC.2.2.2.2.2.2.1
  have dm : Disjoint B.model.openTrace C.model.openTrace :=
    dBC.mono (vB.2.2.2.2.2.2.2.trans vB.2.1) (vC.2.2.2.2.2.2.2.trans vC.2.1)
  obtain ⟨n, hn⟩ := order_strip A D j hdis m φ h E F (shiftArc (-k) M) N hE hF a0 a1 z0 z1 hM' hN
    (by rw [eN, cs]; exact iE) (by rw [eN, cf]; exact iF) (by rw [eM'.trans eM, eN]; exact dm)
    (by rw [eM'.trans eM, eN]; exact hk) (by rw [eM'.trans eM]; exact vB.2.2.2.2.2.1.trans eB)
    (by rw [eM'.trans eM]; exact vB.2.2.2.2.2.2.1.trans xB)
  exact ⟨_, _, _, _, hn, (eM'.trans eM).symm,
    ((shift_facts A D m φ h z0 z1 n N hN).2.trans eN).symm⟩

open StubStrip in
/-- A strip pair whose second arc has the ends of the second arc of a ribbon pair is again one. (Other ends would be
wrong: the pockets `E`, `F` fix the access.) -/
theorem stub_push (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ) (φ : ℂ → Sph)
    (h : StubChart A D m φ) (a0 a1 b0 b1 : ℝ) (B C : Ribbon) (hBC : ribbonPair B C A D j) (M0 N0 M N : Curve)
    (h0 : StripPair m a0 a1 M0 N0 b0 b1) (hB : B.model = push φ M0) (hC : C.model = push φ N0)
    (h1 : StripPair m a0 a1 M N b0 b1) :
    ∃ B' C' : Ribbon, ribbonPair B' C' A D j ∧ B'.model = push φ M ∧ C'.model = push φ N := by
  obtain ⟨B', C', v1, v2, f1, f2, d1, d2, e1, e2, e3, e4, m1, m2⟩ := strip_ribbons A D hdis m φ h a0 a1 b0 b1 M N h1
  obtain ⟨vB, vC, -, -, -, -, g1, g2, E, F, hE, hF, i1, i2, hk⟩ := hBC
  have cs : C.model.start = C.entry := vC.2.2.2.2.2.1
  have cf : C.model.finish = C.exit := vC.2.2.2.2.2.2.1
  have k' := push_keeps A D j hdis m φ h a0 a1 b0 b1 E F M0 N0 M N hE hF h0
    (by rw [← hC, cs]; exact i1) (by rw [← hC, cf]; exact i2) (by rw [← hB, ← hC]; exact hk) h1
    (by rw [← hB]; exact vB.2.2.2.2.2.1.trans g1) (by rw [← hB]; exact vB.2.2.2.2.2.2.1.trans g2)
  have pe := push_ends A D m φ h
  have eBe : B'.entry = B.entry := by
    rw [e1, (pe _ _ M h1.1).1, ← (pe _ _ M0 h0.1).1, ← hB]; exact vB.2.2.2.2.2.1
  have eBx : B'.exit = B.exit := by
    rw [e2, (pe _ _ M h1.1).2, ← (pe _ _ M0 h0.1).2, ← hB]; exact vB.2.2.2.2.2.2.1
  have eCe : C'.entry = C.entry := by
    rw [e3, (pe _ _ N h1.2.1).1, ← (pe _ _ N0 h0.2.1).1, ← hC]; exact cs
  have eCx : C'.exit = C.exit := by
    rw [e4, (pe _ _ N h1.2.1).2, ← (pe _ _ N0 h0.2.1).2, ← hC]; exact cf
  refine ⟨B', C', ⟨v1, v2, f1, f2, d1, d2, eBe.trans g1, eBx.trans g2, E, F, hE, hF, i1.trans eCe.symm,
    i2.trans eCx.symm, ?_⟩, m1, m2⟩
  rw [m1, m2]; exact k'

open StubStrip IGBlueprint.Lib.N77_4Band in
/-- Two disjoint simple arcs of the annulus which keep the stubs are the models of a ribbon pair. -/
theorem stub_ribbons (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m : ℝ) (φ : ℂ → Sph)
    (h : StubChart A D m φ) (β γ E F : Curve) (sβ : β.Simple) (sγ : γ.Simple)
    (iβ : β.openTrace ⊆ (innerFill A ∪ outerFill D)ᶜ) (iγ : γ.openTrace ⊆ (innerFill A ∪ outerFill D)ᶜ)
    (hd : Disjoint β.openTrace γ.openTrace) (β0 : β.start = A.finish) (β1 : β.finish = D.start)
    (γ0 : E.finish = γ.start) (γ1 : F.start = γ.finish) (hE : E.trace ⊆ innerFill A) (hF : F.trace ⊆ outerFill D)
    (hk : keepsStubs A D j ((A.join β).join D, (E.join γ).join F)) :
    ∃ B C : Ribbon, ribbonPair B C A D j ∧ B.model = β ∧ C.model = γ := by
  obtain ⟨hA, -, hD, -⟩ := keeps_ends hk
  have inA : A.trace ⊆ innerFill A := fun z hz h => connectedComponentIn_subset _ _ h hz
  have inD : D.trace ⊆ outerFill D := fun z hz h => connectedComponentIn_subset _ _ h hz
  obtain ⟨y0, y1, M, hM, eM⟩ := arc_lift A D hdis hA hD m φ h β sβ iβ
    (β0 ▸ inA ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (β1 ▸ inD ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  obtain ⟨z0, z1, N, hN, eN⟩ := arc_lift A D hdis hA hD m φ h γ sγ iγ
    (γ0 ▸ hE ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (γ1 ▸ hF ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  obtain ⟨n, hn⟩ := order_strip A D j hdis m φ h E F M N hE hF y0 y1 z0 z1 hM hN (by rw [eN]; exact γ0)
    (by rw [eN]; exact γ1) (by rw [eM, eN]; exact hd) (by rw [eM, eN]; exact hk) (by rw [eM]; exact β0)
    (by rw [eM]; exact β1)
  obtain ⟨B, C, v1, v2, f1, f2, d1, d2, e1, e2, e3, e4, m1, m2⟩ :=
    strip_ribbons A D hdis m φ h y0 y1 _ _ M (shiftArc n N) hn
  have eS : push φ (shiftArc n N) = γ := (shift_facts A D m φ h z0 z1 n N hN).2.trans eN
  rw [eM] at e1 e2 m1
  rw [eS] at e3 e4 m2
  refine ⟨B, C, ⟨v1, v2, f1, f2, d1, d2, e1.trans β0, e2.trans β1, E, F, hE, hF, γ0.trans e3.symm,
    γ1.trans e4.symm, ?_⟩, m1, m2⟩
  rw [m1, m2]; exact hk


/-- `deformation_stubs` from the strip chart, the ribbons of the strip, and the two statements about ribbon pairs. -/
theorem deformation_stubs_of (hchart : type_of% @StubStrip.exists_stripChart) (hrib : type_of% @stub_ribbons)
    (hnear : type_of% @near_first_stubs) (hnear2 : type_of% @near_second_stubs) (hcross : type_of% @cross_second_stubs)
    (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) :
    ∃ level : Curve → Curve → ℕ,
    (∀ X Y, keepsStubs A D j (X,Y) → 0 < level X Y →
      ∃ X', keepsStubs A D j (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → keepsStubs A D j (X'',Y) →
        ∃ Y', keepsStubs A D j (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → keepsStubs A D j (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ S : Set (Ribbon × Ribbon), S.Countable ∧ (∀ k ∈ S, ribbonPair k.1 k.2 A D j) ∧
      ∀ X Y, keepsStubs A D j (X,Y) → level X Y = 0 →
        ∃ k ∈ S, k.1.confined (X.between k.1.entry k.1.exit) ∧ keepsStubs A D j (X, secondModel A D j k.2) := by
  classical
  refine ⟨IGBlueprint.Lib.N77_4S.level A D j, IGBlueprint.Lib.N77_4S.drop A D j hdis, ?_⟩
  have near := fun k : {k : Ribbon × Ribbon // ribbonPair k.1 k.2 A D j} => hnear A D j hdis k.1.1 k.1.2 k.2
  choose ε ε0 H using near
  -- each pair keeps the stubs with its own two models
  have own : ∀ k : {k : Ribbon × Ribbon // ribbonPair k.1 k.2 A D j},
      keepsStubs A D j ((A.join k.1.1.model).join D, secondModel A D j k.1.2) := by
    intro k
    obtain ⟨B0, -, -, hpair0, -, -, -, -, -, hKS0⟩ := secondModel_spec A D j k.1.1 k.1.2 k.2
    have hcell : secondModel A D j k.1.2 ∈ secondCell A D k.1.2 := by
      obtain ⟨e, he, hn⟩ := hnear2 A D j hdis B0 k.1.2 hpair0
      exact hn _ _ hKS0 (by rw [IGBlueprint.Lib.N1_1J.fd_self]; exact he)
    exact hcross A D j hdis k.1.1 k.1.2 k.2 _ _ hcell hKS0
  have near2 := fun k : {k : Ribbon × Ribbon // ribbonPair k.1 k.2 A D j} => hnear2 A D j hdis k.1.1 k.1.2 k.2
  choose δ δ0 G using near2
  -- countably many pairs, dense among those whose first ball has a given size
  set P : {k : Ribbon × Ribbon // ribbonPair k.1 k.2 A D j} → Curve × Curve :=
    fun k => ((A.join k.1.1.model).join D, secondModel A D j k.1.2) with hP
  have dense : ∀ n : ℕ, ∃ T : Set {k : Ribbon × Ribbon // ribbonPair k.1 k.2 A D j}, T.Countable ∧
      (∀ k ∈ T, 1 / ((n:ℝ) + 1) < ε k) ∧ P '' {k | 1 / ((n:ℝ) + 1) < ε k} ⊆ closure (P '' T) := by
    intro n
    obtain ⟨t, ts, tc, td⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
      (P '' {k | 1 / ((n:ℝ) + 1) < ε k})).exists_countable_dense_subset
    have pre : ∀ x ∈ t, ∃ k, 1 / ((n:ℝ) + 1) < ε k ∧ P k = x := fun x hx => ts hx
    choose g hg hpg using pre
    have := tc.to_subtype
    refine ⟨range fun x : t => g x.1 x.2, countable_range _, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hg _ _
    · exact td.trans (closure_mono fun x hx => ⟨g x hx, ⟨⟨x, hx⟩, rfl⟩, hpg x hx⟩)
  choose T Tc Tε Td using dense
  refine ⟨Subtype.val '' ⋃ n, T n, (countable_iUnion Tc).image _, ?_, ?_⟩
  · rintro _ ⟨k, -, rfl⟩
    exact k.2
  intro X Y hXY h0
  have hk : IGBlueprint.Lib.N77_4S.keeps A D j (X, Y) := hXY
  obtain ⟨rr, -⟩ := IGBlueprint.Lib.N77_4S.real_of_keeps (A := A) (D := D) (j := j) hdis hk
  obtain ⟨u, v, p, q, R, el⟩ := IGBlueprint.Lib.N77_4S.level_real (A := A) (D := D) (j := j) hdis hk
  have hn : IGBlueprint.Lib.N77_4.Nice u p q := by
    by_contra c
    rw [h0, IGBlueprint.Lib.N77_4.lvl, if_neg c] at el
    omega
  obtain ⟨β, γ, E, F, sβ, sγ, iβ, iγ, hd, β0, β1, γ0, γ1, hE, hF, hX, hk'⟩ :=
    IGBlueprint.Lib.N77_4S.split_nice (A := A) (D := D) (j := j) hdis rr R hn
  obtain ⟨hA, hA', hD, hD'⟩ := keeps_ends hXY
  obtain ⟨m, φ, hφ⟩ := hchart A D hdis hA hA' hD hD'
  obtain ⟨B, C, hp, mB, -⟩ := hrib A D j hdis m φ hφ β γ E F sβ sγ iβ iγ hd β0 β1 γ0 γ1 hE hF hk'
  have eX : (A.join B.model).join D = X := by rw [mB]; exact hX
  set k0 : {k : Ribbon × Ribbon // ribbonPair k.1 k.2 A D j} := ⟨(B, C), hp⟩ with hk0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ε0 k0)
  have m0 : P k0 ∈ closure (P '' T n) := Td n ⟨k0, hn, rfl⟩
  obtain ⟨_, ⟨k, hkT, rfl⟩, hd'⟩ := Metric.mem_closure_iff.1 m0 _
    (lt_min (show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity) (δ0 k0))
  have e0 : (P k0).1 = X := eX
  have d1 : dist X (P k).1 < ε k := by
    rw [← e0]
    exact ((le_max_left _ _).trans_lt (hd'.trans_le (min_le_left _ _))).trans (Tε n k hkT)
  have d2 : dist (P k0).2 (P k).2 < δ k0 := (le_max_right _ _).trans_lt (hd'.trans_le (min_le_right _ _))
  have conf : k.1.1.confined (X.between k.1.1.entry k.1.1.exit) := by
    refine H k X Y hXY ?_
    rw [← IGBlueprint.Lib.CurveBorel.dist_eq_fd, dist_comm]
    exact d1
  have hcell : (P k).2 ∈ secondCell A D k0.1.2 :=
    G k0 _ _ (own k) (by rw [← IGBlueprint.Lib.CurveBorel.dist_eq_fd]; exact d2)
  refine ⟨k.1, ⟨k, mem_iUnion.2 ⟨n, hkT⟩, rfl⟩, conf, ?_⟩
  have := hcross A D j hdis k0.1.1 k0.1.2 k0.2 _ _ hcell (own k)
  rw [← e0]
  exact this

/-- The statement of `deformation_stubs`, word for word. -/
theorem deformation_stubs (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) :
    ∃ level : Curve → Curve → ℕ,
    (∀ X Y, keepsStubs A D j (X,Y) → 0 < level X Y →
      ∃ X', keepsStubs A D j (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → keepsStubs A D j (X'',Y) →
        ∃ Y', keepsStubs A D j (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → keepsStubs A D j (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ S : Set (Ribbon × Ribbon), S.Countable ∧ (∀ k ∈ S, ribbonPair k.1 k.2 A D j) ∧
      ∀ X Y, keepsStubs A D j (X,Y) → level X Y = 0 →
        ∃ k ∈ S, k.1.confined (X.between k.1.entry k.1.exit) ∧ keepsStubs A D j (X, secondModel A D j k.2) :=
  deformation_stubs_of (@StubStrip.exists_stripChart) (@stub_ribbons) (@near_first_stubs) (@near_second_stubs)
    (@cross_second_stubs)
    A D j hdis

def ArcsStubs (A D : Curve) (j : ℤ) (m : Curve × Curve) : Prop :=
  ∃ B C : Ribbon, ribbonPair B C A D j ∧ (B.model, C.model) = m

/-- OPEN (IG.tex 35143-35168; the stub form of c5's `arcs_connected` (`arcs_of_good`, `good_chain`, `good_of_arcs`):
here both ends of both arcs are fixed points). -/
theorem arcs_stubs (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D)) (m m' : Curve × Curve)
    (hm : ArcsStubs A D j m) (hm' : ArcsStubs A D j m') :
    Relation.ReflTransGen (fun a b => ArcsStubs A D j a ∧ ArcsStubs A D j b ∧ (a.1 = b.1 ∨ a.2 = b.2)) m m' := by
  obtain ⟨B, C, hBC, rfl⟩ := hm
  obtain ⟨B', C', hBC', rfl⟩ := hm'
  obtain ⟨sA, hA, sD, hD⟩ := stub_ends A D j B C hBC
  obtain ⟨μ, φ, hφ⟩ := StubStrip.exists_stripChart A D hdis sA hA sD hD
  obtain ⟨a0, a1, lift⟩ := stub_lift A D j hdis μ φ hφ
  obtain ⟨M, N, b0, b1, hs, eM, eN⟩ := lift B C hBC
  obtain ⟨M', N', b0', b1', hs', eM', eN'⟩ := lift B' C' hBC'
  obtain ⟨N'', hs''⟩ := StubStrip.strip_move μ a0 a1 b0 b1 b0' b1' hφ.pos M N M' N' hs hs'
  obtain ⟨K, r, s, r0, rK, H⟩ := StubStrip.strip_chain μ a0 a1 b0' b1' hφ.pos M N'' M' N' hs'' hs'
  set f := StubStrip.push φ with hf
  set R := fun a b : Curve × Curve => ArcsStubs A D j a ∧ ArcsStubs A D j b ∧ (a.1 = b.1 ∨ a.2 = b.2) with hR
  have Q : ∀ x y, StubStrip.StripPair μ a0 a1 x y b0' b1' → ArcsStubs A D j (f x, f y) := by
    intro x y hxy
    obtain ⟨B1, C1, h1, e1, e2⟩ :=
      stub_push A D j hdis μ φ hφ a0 a1 b0' b1' B' C' hBC' M' N' x y hs' eM' eN' hxy
    exact ⟨B1, C1, h1, by rw [e1, e2]⟩
  have m0 : ArcsStubs A D j (B.model, C.model) := ⟨B, C, hBC, rfl⟩
  have m1 : ArcsStubs A D j (B'.model, C'.model) := ⟨B', C', hBC', rfl⟩
  have p0 := Q M N'' hs''
  have start : Relation.ReflTransGen R (B.model, C.model) (f M, f N'') :=
    Relation.ReflTransGen.single ⟨m0, p0, Or.inl eM⟩
  have walk : ∀ n ≤ K, ∃ x, ArcsStubs A D j (x, f (r n)) ∧
      Relation.ReflTransGen R (B.model, C.model) (x, f (r n)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨f M, by rw [r0]; exact p0, by rw [r0]; exact start⟩
    | succ n ih =>
      intro hn
      obtain ⟨x, hx, w⟩ := ih (by omega)
      have q1 := Q _ _ (H n (by omega)).1
      have q2 := Q _ _ (H n (by omega)).2
      exact ⟨f (s n), q2, (w.tail ⟨hx, q1, Or.inr rfl⟩).tail ⟨q1, q2, Or.inl rfl⟩⟩
  obtain ⟨x, hx, w⟩ := walk K le_rfl
  refine w.tail ⟨hx, m1, Or.inr ?_⟩
  show f (r K) = C'.model
  rw [rK, eN']

/-! ## First half: proved from the pieces -/

theorem narrow_stubs_first (A D : Curve) (j : ℤ) (B1 B2 C1 C2 : Ribbon) (h1 : ribbonPair B1 C1 A D j)
    (h2 : ribbonPair B2 C2 A D j) (hm : B1.model = B2.model) :
    ∃ B : Ribbon, (∀ C, ribbonPair B1 C A D j → ribbonPair B C A D j) ∧
      (∀ C, ribbonPair B2 C A D j → ribbonPair B C A D j) := by
  obtain ⟨v1, -, f1, -⟩ := h1
  obtain ⟨v2, -, f2, -⟩ := h2
  obtain ⟨B, v, f, s1, s2, e⟩ := narrow_ribbon B1 B2 _ v1 v2 f1 f2 hm
  refine ⟨B, ?_, ?_⟩
  all_goals intro C h
  all_goals obtain ⟨w, vC, -, fC, d1, d2, en, ex, E, F, hE⟩ := h
  · have a : B.entry = B1.entry := by
      rw [← v.2.2.2.2.2.1, e, w.2.2.2.2.2.1]
    have b : B.exit = B1.exit := by
      rw [← v.2.2.2.2.2.2.1, e, w.2.2.2.2.2.2.1]
    exact ⟨v, vC, f, fC, d1.mono_left s1, d2.mono_left (union_subset_union_left _ s1), a.trans en, b.trans ex,
      E, F, by rw [e]; exact hE⟩
  · have a : B.entry = B2.entry := by
      rw [← v.2.2.2.2.2.1, e, hm, w.2.2.2.2.2.1]
    have b : B.exit = B2.exit := by
      rw [← v.2.2.2.2.2.2.1, e, hm, w.2.2.2.2.2.2.1]
    exact ⟨v, vC, f, fC, d1.mono_left s2, d2.mono_left (union_subset_union_left _ s2), a.trans en, b.trans ex,
      E, F, by rw [e, hm]; exact hE⟩

theorem narrow_stubs_second (A D : Curve) (j : ℤ) (B1 B2 C1 C2 : Ribbon) (h1 : ribbonPair B1 C1 A D j)
    (h2 : ribbonPair B2 C2 A D j) (hm : C1.model = C2.model) :
    ∃ C : Ribbon, (∀ B, ribbonPair B C1 A D j → ribbonPair B C A D j) ∧
      (∀ B, ribbonPair B C2 A D j → ribbonPair B C A D j) := by
  obtain ⟨-, v1, -, f1, -⟩ := h1
  obtain ⟨-, v2, -, f2, -⟩ := h2
  obtain ⟨C, v, f, s1, s2, e⟩ := narrow_ribbon C1 C2 _ v1 v2 f1 f2 hm
  refine ⟨C, ?_, ?_⟩
  all_goals intro B h
  all_goals obtain ⟨vB, w, fB, -, d1, d2, en, ex, E, F, t1, t2, t3, t4, t5⟩ := h
  · have a : C.entry = C1.entry := by
      rw [← v.2.2.2.2.2.1, e, w.2.2.2.2.2.1]
    have b : C.exit = C1.exit := by
      rw [← v.2.2.2.2.2.2.1, e, w.2.2.2.2.2.2.1]
    exact ⟨vB, v, fB, f, d1.mono_right s1, d2.mono_left (union_subset_union_right _ s1), en, ex,
      E, F, t1, t2, t3.trans a.symm, t4.trans b.symm, by rw [e]; exact t5⟩
  · have a : C.entry = C2.entry := by
      rw [← v.2.2.2.2.2.1, e, hm, w.2.2.2.2.2.1]
    have b : C.exit = C2.exit := by
      rw [← v.2.2.2.2.2.2.1, e, hm, w.2.2.2.2.2.2.1]
    exact ⟨vB, v, fB, f, d1.mono_right s2, d2.mono_left (union_subset_union_right _ s2), en, ex,
      E, F, t1, t2, t3.trans a.symm, t4.trans b.symm, by rw [e, hm]; exact t5⟩

/-- As `Lib.N6_3.ordered_adjacent`. -/
theorem ordered_adjacent (a b : ℝ) : (Word.adjacent a b).ordered := by
  have hL : ∀ i, (Word.adjacent a b).xL i = 0 := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.adjacent] using hn
    subst this; rfl
  have hR : ∀ i, (Word.adjacent a b).xR i = 0 := fun i => by
    obtain ⟨n, hn⟩ := i
    have : n = 0 := by simpa [Word.adjacent] using hn
    subst this; rfl
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · rw [hL, hL]
  · rw [hL]
  · rw [hR, hR]
  · rw [hR]

def cellsStubs (A D : Curve) (j : ℤ) (p : PairParameters) (Z : Sph → Sph → Measure (Curve × Curve)) : Cells where
  ι := Ribbon
  κ := Ribbon
  cr := keepsStubs A D j
  pair B C := ribbonPair B C A D j
  U B := {X | B.confined (X.between B.entry B.exit)}
  V C := secondCell A D C
  m1 B := (A.join B.model).join D
  m2 := secondModel A D j
  M1 B := (B.reference p.q .bare).map fun m => (A.join m).join D
  M2 C := ((C.reference p.q p.word).prod (Z C.entry C.exit)).map fun z => (z.2.1.join z.1).join z.2.2

theorem connected_stubs (A D : Curve) (j : ℤ) (hdis : Disjoint (innerFill A) (outerFill D))
    (p : PairParameters) (Z : Sph → Sph → Measure (Curve × Curve)) (a b : Ribbon × Ribbon)
    (ha : ribbonPair a.1 a.2 A D j) (hb : ribbonPair b.1 b.2 A D j) :
    Relation.ReflTransGen (cellsStubs A D j p Z).Step a b := by
  let S : Ribbon × Ribbon → Ribbon × Ribbon → Prop := fun k k' =>
    ribbonPair k.1 k.2 A D j ∧ ribbonPair k'.1 k'.2 A D j ∧ (k.1 = k'.1 ∨ k.2 = k'.2)
  show Relation.ReflTransGen S a b
  have same : ∀ k k' : Ribbon × Ribbon, ribbonPair k.1 k.2 A D j → ribbonPair k'.1 k'.2 A D j →
      (k.1.model = k'.1.model ∨ k.2.model = k'.2.model) → Relation.ReflTransGen S k k' := by
    rintro ⟨B1, C1⟩ ⟨B2, C2⟩ h1 h2 (e | e)
    · obtain ⟨B, k1, k2⟩ := narrow_stubs_first A D j B1 B2 C1 C2 h1 h2 e
      exact ((Relation.ReflTransGen.single (r := S) (a := (B1, C1)) (b := (B, C1))
        ⟨h1, k1 _ h1, Or.inr rfl⟩).tail (c := (B, C2)) ⟨k1 _ h1, k2 _ h2, Or.inl rfl⟩).tail
        ⟨k2 _ h2, h2, Or.inr rfl⟩
    · obtain ⟨C, k1, k2⟩ := narrow_stubs_second A D j B1 B2 C1 C2 h1 h2 e
      exact ((Relation.ReflTransGen.single (r := S) (a := (B1, C1)) (b := (B1, C))
        ⟨h1, k1 _ h1, Or.inl rfl⟩).tail (c := (B2, C)) ⟨k1 _ h1, k2 _ h2, Or.inr rfl⟩).tail
        ⟨k2 _ h2, h2, Or.inl rfl⟩
  have H := arcs_stubs A D j hdis (a.1.model, a.2.model) (b.1.model, b.2.model)
    ⟨a.1, a.2, ha, rfl⟩ ⟨b.1, b.2, hb, rfl⟩
  have key : ∀ m m', Relation.ReflTransGen (fun x y => ArcsStubs A D j x ∧ ArcsStubs A D j y ∧
      (x.1 = y.1 ∨ x.2 = y.2)) m m' → ArcsStubs A D j m → ∀ k k' : Ribbon × Ribbon, ribbonPair k.1 k.2 A D j →
      ribbonPair k'.1 k'.2 A D j → (k.1.model, k.2.model) = m → (k'.1.model, k'.2.model) = m' →
      Relation.ReflTransGen S k k' := by
    intro m m' h
    induction h with
    | refl =>
      intro _ k k' h1 h2 e e'
      exact same k k' h1 h2 (Or.inl (congrArg Prod.fst (e.trans e'.symm)))
    | @tail y z _ hr ih =>
      intro hm k k' h1 h2 e e'
      obtain ⟨⟨B, C, hBC, hy⟩, -, hyz⟩ := hr
      have hu := ih hm k (B, C) h1 hBC e hy
      refine hu.trans (same (B, C) k' hBC h2 ?_)
      rw [← hy, ← e'] at hyz
      exact hyz
  exact key _ _ H ⟨a.1, a.2, ha, rfl⟩ a b ha hb rfl rfl

/-- 77.4, first half: the first conjunct of `n77_4` as in `S77Support.proposed.lean`, from the pieces above. -/
theorem first_half (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (p : PairParameters) (hp : p.good)
    (hP : IsProbabilityMeasure P) (hdis : Disjoint (innerFill A) (outerFill D))
    (hk : ∀ᵐ x ∂P, keepsStubs A D j x) (hs : pairSupport P A D j p) :
    (∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
      ∀ B C, ribbonPair B C A D j → Positive P {x | inStubRibbons B C x} := by
  obtain ⟨h1, h2, Z, hZ, h3⟩ := hs
  have hq : 0 < p.q := hp.1.1
  have hw : p.word.ordered := ordered_adjacent _ _
  have hfin : ∀ (B : Ribbon) (w : Word), w.ordered → IsFiniteMeasure (B.reference p.q w) := by
    intro B w hw
    have := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hq hw
    unfold Ribbon.reference inChart
    infer_instance
  set W : Set (Curve × Curve) := {z | z.1.trace ⊆ innerFill A ∧ z.2.trace ⊆ outerFill D} with hWd
  have hW : MeasurableSet W := by
    have hA : IsClosed (innerFill A) :=
      ((StubStrip.trace_closed A).isOpen_compl.connectedComponentIn).isClosed_compl
    have hD : IsClosed (outerFill D) :=
      ((StubStrip.trace_closed D).isOpen_compl.connectedComponentIn).isClosed_compl
    exact (measurable_fst (isClosed_traceSub hA).measurableSet).inter
      (measurable_snd (isClosed_traceSub hD).measurableSet)
  have hgood : (cellsStubs A D j p (fun a b => (Z a b).restrict W)).Good P := by
    refine ⟨h1, h2, fun B C hBC => ?_⟩
    have := hfin B .bare ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have := hfin C p.word hw
    have := hZ C.entry C.exit
    have : IsFiniteMeasure ((Z C.entry C.exit).restrict W) := inferInstance
    have hΦ1 : Measurable fun m : Curve => (A.join m).join D :=
      CurveMeas.measurable_join.comp
        ((CurveMeas.measurable_join.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const)
    have hΦ2 : Measurable fun z : Curve × (Curve × Curve) => (z.2.1.join z.1).join z.2.2 :=
      CurveMeas.measurable_join.comp
        ((CurveMeas.measurable_join.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd))
    refine ⟨?_, ?_, fun hpos => ?_⟩
    · show IsFiniteMeasure ((B.reference p.q .bare).map fun m => (A.join m).join D)
      infer_instance
    · show IsFiniteMeasure (((C.reference p.q p.word).prod ((Z C.entry C.exit).restrict W)).map
        fun z => (z.2.1.join z.1).join z.2.2)
      infer_instance
    · set S : Set DirectedPair := {x | inStubRibbons B C x} with hS
      set S' : Set DirectedPair := (cellsStubs A D j p (fun a b => (Z a b).restrict W)).cell B C with hS'
      have hSS : S' ⊆ S := fun x hx => ⟨hx.1, hx.2.1⟩
      have hpS : Positive P S := by
        obtain ⟨E, hEm, hEs, hE0⟩ := hpos
        exact ⟨E, hEm, hEs.trans hSS, hE0⟩
      have hE := h3 B C hBC hpS
      set T : DirectedPair → Curve × (Curve × (Curve × Curve)) := fun x =>
        (x.1.between B.entry B.exit, x.2.outerPart C.entry C.exit, x.2.pocketPart C.entry C.exit) with hTd
      have hT : Measurable T := measurable_record _ _ _ _
      set Φ : Curve × (Curve × (Curve × Curve)) → DirectedPair :=
        Prod.map (fun m => (A.join m).join D) (fun z => (z.2.1.join z.1).join z.2.2) with hΦd
      have hΦ : Measurable Φ := hΦ1.prodMap hΦ2
      have hR : MeasurableSet (univ ×ˢ (univ ×ˢ W) : Set (Curve × (Curve × (Curve × Curve)))) :=
        MeasurableSet.univ.prod (MeasurableSet.univ.prod hW)
      have hTS : T ⁻¹' (univ ×ˢ (univ ×ˢ W)) ∩ S = S' := by
        ext x
        constructor
        · rintro ⟨⟨-, -, hw⟩, h1, h2⟩
          exact ⟨h1, h2, hw⟩
        · rintro ⟨h1, h2, hw⟩
          exact ⟨⟨trivial, trivial, hw⟩, h1, h2⟩
      have hr : ((P.restrict S).map T).restrict (univ ×ˢ (univ ×ˢ W)) = (P.restrict S').map T := by
        rw [Measure.restrict_map hT hR, Measure.restrict_restrict (hT hR), hTS]
      have hp' : ((B.reference p.q .bare).prod ((C.reference p.q p.word).prod (Z C.entry C.exit))).restrict
            (univ ×ˢ (univ ×ˢ W))
          = (B.reference p.q .bare).prod ((C.reference p.q p.word).prod ((Z C.entry C.exit).restrict W)) := by
        rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_univ]
      have hid : (Φ ∘ T) =ᵐ[P.restrict S'] id := by
        have hm : MeasurableSet {x | (Φ ∘ T) x = id x} := measurableSet_eq_fun (hΦ.comp hT) measurable_id
        refine ae_iff.2 ?_
        show (P.restrict S') {x | (Φ ∘ T) x = id x}ᶜ = 0
        rw [Measure.restrict_apply hm.compl]
        refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hk)
        obtain ⟨hne, hxS⟩ := hx
        intro hkx
        apply hne
        have a : (A.join (x.1.between B.entry B.exit)).join D = x.1 := by
          rw [hBC.2.2.2.2.2.2.1, hBC.2.2.2.2.2.2.2.1]
          exact split_first A D j hdis x.1 x.2 hkx
        have b := split_second A D j hdis B C hBC x.1 x.2 hkx hxS.2
        exact Prod.ext a b
      have e1 : ((P.restrict S').map T).map Φ = P.restrict S' := by
        rw [Measure.map_map hΦ hT, Measure.map_congr hid, Measure.map_id]
      have e2 : ((B.reference p.q .bare).prod ((C.reference p.q p.word).prod ((Z C.entry C.exit).restrict W))).map Φ
          = ((B.reference p.q .bare).map fun m => (A.join m).join D).prod
            (((C.reference p.q p.word).prod ((Z C.entry C.exit).restrict W)).map
              fun z => (z.2.1.join z.1).join z.2.2) :=
        (Measure.map_prod_map _ _ hΦ1 hΦ2).symm
      have q1 := hE.1.restrict (univ ×ˢ (univ ×ˢ W))
      have q2 := hE.2.restrict (univ ×ˢ (univ ×ˢ W))
      rw [hr, hp'] at q1 q2
      refine ⟨?_, ?_⟩
      · have := q1.map hΦ
        rw [e1, e2] at this
        exact this
      · have := q2.map hΦ
        rw [e1, e2] at this
        exact this
  have htop : (cellsStubs A D j p (fun a b => (Z a b).restrict W)).TopoImg (fun B X => ImgPath A D B X) :=
    { near1 := fun B C h => near_first_stubs A D j hdis B C h
      near2 := fun B C h => near_second_stubs A D j hdis B C h
      cross1 := fun B C h X Y hX himg hXY => cross_first_stubs A D j hdis B C h X Y hX himg hXY
      cross2 := fun B C h X Y hY hXY => cross_second_stubs A D j hdis B C h X Y hY hXY
      deformation := deformation_stubs A D j hdis
      connected := fun a b ha hb => connected_stubs A D j hdis p _ a b ha hb }
  have himg : ∀ B C, ribbonPair B C A D j → ∀ᵐ X ∂((B.reference p.q .bare).map fun m => (A.join m).join D),
      ImgPath A D B X := by
    intro B C h
    obtain ⟨hBv, -, -, -, -, -, hen, hex, -⟩ := h
    exact IGBlueprint.Lib.N77_4Image.ae_image A D hBv.1.1.2 (hBv.1.2.1.trans hen) (hBv.1.2.2.trans hex) hq _
  have H := open_cells_img P (cellsStubs A D j p (fun a b => (Z a b).restrict W)) hP hk hgood htop himg
  refine ⟨H.1, fun B C hBC => ?_⟩
  obtain ⟨E, hEm, hEs, hE0⟩ := H.2 B C hBC
  exact ⟨E, hEm, fun x hx => ⟨(hEs hx).1, (hEs hx).2.1⟩, hE0⟩



end IGBlueprint.Lib.N77_4First
end
end N77_4First
