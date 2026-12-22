import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N1_1LiftChart
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_5ZF
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N37_3Uniq

/-!
# Node 27.4: initial arcs of a branch read through a pocket chart (cards 76-79)

`B` is a chord whose path is the image under a chart `g` of the path of `Q`. Then the initial
arcs of `B` are exactly the images of the initial arcs of `Q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_5ZF

/-- The point of the physical plane read from `Q` through the chart `g`. -/
def chartRead (g : SphereMap) (Q : Stage) (t : ℝ≥0) : ℂ := value (g (pt (Q.η t)))

/-- The facts about a chart from the half plane which the cards use. -/
structure IsReadChart (g : SphereMap) : Prop where
  cont : ContinuousOn g (closure half)
  inj : InjOn g (closure half)
  zero : g (pt 0) = pt 0
  top : g pole = pole

private theorem pt_value_of_ne {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

/-- Card 76: a full chord pocket of a half chord gives a read chart. -/
theorem isReadChart_of_pocket {p : Pocket} {c : Curve} (hp : p.ofChord c) (h0 : p.first = 0)
    (h1 : p.last = 1) (hc : halfChord c) : IsReadChart p.chart := by
  have h := hp.2.2.2.2.1
  refine ⟨h.1.1.2, h.2, ?_, ?_⟩
  · have e := h.1.2.1
    rw [h0] at e
    exact e.trans hc.1
  · have e := h.1.2.2
    rw [h1] at e
    exact e.trans hc.2.1

private theorem pt_eta_mem {Q : Stage} (hQ : Q.generated) (hl : Q.life = ⊤) (t : ℝ≥0) :
    pt (Q.η t) ∈ closure half :=
  N1_1.pt_mem_cl (hQ.2.1 t (hl ▸ le_top))

theorem pt_chartRead {g : SphereMap} (hg : IsReadChart g) {Q : Stage} (hQ : Q.generated)
    (hl : Q.life = ⊤) (t : ℝ≥0) : pt (chartRead g Q t) = g (pt (Q.η t)) :=
  pt_value_of_ne fun h => OnePoint.coe_ne_infty (Q.η t)
    (hg.inj (pt_eta_mem hQ hl t) N1_1.pole_mem_closure_half (h.trans hg.top.symm))

theorem chartRead_zero {g : SphereMap} (hg : IsReadChart g) {Q : Stage} (hQ : Q.generated) :
    chartRead g Q 0 = 0 := by
  have h0 : Q.η 0 = 0 := hQ.1.1
  unfold chartRead
  rw [h0, hg.zero]
  rfl

theorem continuous_chartRead {g : SphereMap} (hg : IsReadChart g) {Q : Stage} (hQ : Q.generated)
    (hl : Q.life = ⊤) (hη : Continuous Q.η) : Continuous (chartRead g Q) := by
  have h1 : Continuous fun t => g (pt (Q.η t)) :=
    hg.cont.comp_continuous (OnePoint.continuous_coe.comp hη) (pt_eta_mem hQ hl)
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h2 : ContinuousAt value (pt (chartRead g Q t)) :=
    OnePoint.continuousAt_coe.2 (continuousAt_id : ContinuousAt (fun z : ℂ => z) _)
  rw [pt_chartRead hg hQ hl t] at h2
  exact h2.comp (f := fun t => g (pt (Q.η t))) h1.continuousAt

theorem injective_chartRead {g : SphereMap} (hg : IsReadChart g) {Q : Stage} (hQ : Q.generated)
    (hl : Q.life = ⊤) (hinj : Function.Injective Q.η) : Function.Injective (chartRead g Q) := by
  intro v w h
  have h1 : g (pt (Q.η v)) = g (pt (Q.η w)) := by
    rw [← pt_chartRead hg hQ hl v, ← pt_chartRead hg hQ hl w, h]
  have h2 := hg.inj (pt_eta_mem hQ hl v) (pt_eta_mem hQ hl w) h1
  exact hinj (Option.some_injective _ h2)

/-- The raw path of the branch and the chart image of the raw path of `Q` match. -/
private theorem match_chart_path {g : SphereMap} (hg : IsReadChart g) {B Q : Stage}
    (hB : B.generated) (hQ : Q.generated) (hlQ : Q.life = ⊤)
    (hfol : B.path.trace ⊆ g '' closure half)
    (hpath : B.path.map (InverseOn g (closure half)) = Q.path) :
    ∃ q : RawCurve, (∀ u, q u = g (raw Q u)) ∧ matchCost (raw B) q = 0 := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hKim : IsCompact (g '' closure half) := hK.image_of_continuousOn hg.cont
  have spec : ∀ y ∈ g '' closure half,
      InverseOn g (closure half) y ∈ closure half ∧ g (InverseOn g (closure half) y) = y :=
    fun y hy => Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ g x = y) hy
  have hInv : ContinuousOn (InverseOn g (closure half)) (g '' closure half) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨g '' (closure half ∩ C),
      ((hK.inter_right hC).image_of_continuousOn (hg.cont.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      exact ⟨⟨_, ⟨(spec y hyK).1, hy⟩, (spec y hyK).2⟩, hyK⟩
    · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, hyK⟩
      refine ⟨?_, hyK⟩
      have e : InverseOn g (closure half) (g x) = x := hg.inj (spec _ hyK).1 hx (spec _ hyK).2
      rw [mem_preimage, e]
      exact hxC
  have hBraw : B.path = Curve.ofRaw (raw B) := path_eq_raw (good_of_generated hB)
  have hmemB : ∀ u, raw B u ∈ g '' closure half := fun u => by
    refine hfol ?_
    rw [hBraw, N19_2.trace_ofRaw]
    exact mem_range_self u
  have e1 : B.path.map (InverseOn g (closure half)) =
      Curve.ofRaw (N17_2Chart.comp (InverseOn g (closure half)) (raw B) hInv hmemB) := by
    rw [hBraw]
    exact N17_2Chart.map_ofRaw hKim hmemB hInv
  have e2 : Curve.ofRaw (N17_2Chart.comp (InverseOn g (closure half)) (raw B) hInv hmemB) =
      Curve.ofRaw (raw Q) :=
    e1.symm.trans (hpath.trans (path_eq_raw (good_of_generated hQ)))
  have hm := CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact e2)
  have hp : ∀ u, N17_2Chart.comp (InverseOn g (closure half)) (raw B) hInv hmemB u ∈
      closure half := fun u => (spec _ (hmemB u)).1
  have hq : ∀ u, raw Q u ∈ closure half := fun u => by
    rw [raw_apply, if_pos (good_of_generated hQ)]
    unfold Stage.fromTime
    split_ifs
    · exact pt_eta_mem hQ hlQ _
    · rw [Stage.endPoint, if_pos hlQ]
      exact N1_1.pole_mem_closure_half
  have h := N17_2Chart.matchCost_comp_eq_zero hK hg.cont hp hq hm
  have e3 : N17_2Chart.comp g (N17_2Chart.comp (InverseOn g (closure half)) (raw B) hInv hmemB)
      hg.cont hp = raw B := ContinuousMap.ext fun u => (spec _ (hmemB u)).2
  rw [e3] at h
  exact ⟨N17_2Chart.comp g (raw Q) hg.cont hq, fun u => rfl, h⟩

private theorem par_le_iff (x y : ℝ≥0) : par x ≤ par y ↔ x ≤ y := by
  change (x : ℝ) / (1 + x) ≤ (y : ℝ) / (1 + y) ↔ x ≤ y
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← NNReal.coe_le_coe]
  constructor <;> intro h <;> nlinarith

private theorem exists_par_of_lt {v : unitInterval} (hv : (v : ℝ) < 1) : ∃ t : ℝ≥0, par t = v := by
  have hd : (0 : ℝ) < 1 - v := by linarith
  have hn : (0 : ℝ) ≤ v / (1 - v) := div_nonneg v.2.1 hd.le
  refine ⟨Real.toNNReal (v / (1 - v)), Subtype.ext ?_⟩
  change (Real.toNNReal ((v : ℝ) / (1 - v)) : ℝ) / (1 + Real.toNNReal ((v : ℝ) / (1 - v))) = v
  rw [Real.coe_toNNReal _ hn]
  field_simp
  ring

/-- Card 77: every initial arc of the branch is the chart image of an initial arc of `Q`. -/
theorem exists_chart_time {g : SphereMap} (hg : IsReadChart g) {B Q : Stage}
    (hB : B.generated) (hQ : Q.generated) (hlQ : Q.life = ⊤)
    (hfol : B.path.trace ⊆ g '' closure half)
    (hpath : B.path.map (InverseOn g (closure half)) = Q.path) (s : ℝ≥0) :
    ∃ t : ℝ≥0, B.η s = chartRead g Q t ∧ B.track s = chartRead g Q '' Icc 0 t := by
  obtain ⟨q, hq, hm⟩ := match_chart_path hg hB hQ hlQ hfol hpath
  obtain ⟨v, hv, h1, h2⟩ := N37_3Ed.exists_match2 hm (par s)
  rw [raw_par hB] at hv
  -- a point of the chart image which is finite is read at a finite time
  have hfin : ∀ (w : unitInterval) (z : ℂ), q w = pt z → ∃ y : ℝ≥0, par y = w ∧
      chartRead g Q y = z := by
    intro w z hw
    have hw1 : (w : ℝ) < 1 := by
      refine lt_of_le_of_ne w.2.2 fun h => ?_
      have e : raw Q w = pole := by
        rw [raw_apply, if_pos (good_of_generated hQ)]
        unfold Stage.fromTime
        rw [if_neg (by rw [h]; exact lt_irrefl _), Stage.endPoint, if_pos hlQ]
      rw [hq, e, hg.top] at hw
      exact OnePoint.coe_ne_infty z hw.symm
    obtain ⟨y, rfl⟩ := exists_par_of_lt hw1
    refine ⟨y, rfl, ?_⟩
    rw [hq, raw_par hQ] at hw
    unfold chartRead
    rw [hw]
    rfl
  obtain ⟨t, htv, hte⟩ := hfin v _ hv
  refine ⟨t, hte.symm, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v', hv'v, hv'⟩ := h2 (par x) ((par_le_iff x s).2 hx.2)
    rw [raw_par hB] at hv'
    obtain ⟨y, hyv, hye⟩ := hfin v' _ hv'
    refine ⟨y, ⟨zero_le, (par_le_iff y t).1 ?_⟩, hye⟩
    rw [hyv, htv]
    exact hv'v
  · rintro ⟨y, hy, rfl⟩
    have hyv : par y ≤ v := htv ▸ (par_le_iff y t).2 hy.2
    obtain ⟨u', hu', he⟩ := h1 (par y) hyv
    have hu1 : (u' : ℝ) < 1 := lt_of_le_of_lt hu' (par_lt s)
    obtain ⟨x, rfl⟩ := exists_par_of_lt hu1
    refine ⟨x, ⟨zero_le, (par_le_iff x s).1 hu'⟩, ?_⟩
    rw [raw_par hB, hq, raw_par hQ, ← pt_chartRead hg hQ hlQ] at he
    exact Option.some_injective _ he

/-- Card 78: an endpoint occurrence identifies the whole initial arc (input of card 74). -/
theorem track_eq_chart_image {g : SphereMap} (hg : IsReadChart g) {B Q : Stage}
    (hB : B.generated) (hQ : Q.generated) (hlQ : Q.life = ⊤) (hinj : Function.Injective Q.η)
    (hfol : B.path.trace ⊆ g '' closure half)
    (hpath : B.path.map (InverseOn g (closure half)) = Q.path) {s t : ℝ≥0}
    (hs : B.η s = chartRead g Q t) : B.track s = chartRead g Q '' Icc 0 t := by
  obtain ⟨t0, h0, htr⟩ := exists_chart_time hg hB hQ hlQ hfol hpath s
  have e : t0 = t := injective_chartRead hg hQ hlQ hinj (h0.symm.trans hs)
  rw [htr, e]

/-- A finite point of the branch path is reached by the branch trace at some time. -/
theorem exists_eta_eq_of_mem_trace {B : Stage} (hB : B.generated) (hl : B.life = ⊤) {x : ℂ}
    (hx : pt x ∈ B.path.trace) : ∃ s : ℝ≥0, B.η s = x := by
  rw [path_eq_raw (good_of_generated hB), N19_2.trace_ofRaw] at hx
  obtain ⟨u, hu⟩ := hx
  have hu1 : (u : ℝ) < 1 := by
    refine lt_of_le_of_ne u.2.2 fun h => ?_
    have e : raw B u = pole := by
      rw [raw_apply, if_pos (good_of_generated hB)]
      unfold Stage.fromTime
      rw [if_neg (by rw [h]; exact lt_irrefl _), Stage.endPoint, if_pos hl]
    exact OnePoint.coe_ne_infty x (hu.symm.trans e)
  obtain ⟨s, rfl⟩ := exists_par_of_lt hu1
  rw [raw_par hB] at hu
  exact ⟨s, Option.some_injective _ hu⟩

/-- Card 79: a later contact of the branch is read at a later time of `Q`, with a rational time
strictly between. -/
theorem exists_later_chart_time {g : SphereMap} (hg : IsReadChart g) {B Q : Stage}
    (hB : B.generated) (hQ : Q.generated) (hlQ : Q.life = ⊤) (hinj : Function.Injective Q.η)
    (hfol : B.path.trace ⊆ g '' closure half)
    (hpath : B.path.map (InverseOn g (closure half)) = Q.path) {s s' t : ℝ≥0}
    (hs : B.η s = chartRead g Q t) (hnot : B.η s' ∉ B.track s) :
    ∃ tv : ℝ≥0, t < tv ∧ B.η s' = chartRead g Q tv ∧
      ∃ r : ℚ, (t : ℝ) < r ∧ (r : ℝ) < tv := by
  obtain ⟨tv, htv, -⟩ := exists_chart_time hg hB hQ hlQ hfol hpath s'
  have hlt : t < tv := by
    by_contra h
    refine hnot ?_
    rw [track_eq_chart_image hg hB hQ hlQ hinj hfol hpath hs, htv]
    exact ⟨tv, ⟨zero_le, le_of_not_gt h⟩, rfl⟩
  exact ⟨tv, hlt, htv, exists_rat_btwn (NNReal.coe_lt_coe.2 hlt)⟩

/-- The pocket form of the two hypotheses on the branch path. -/
theorem branch_path_of_pocket {p : Pocket} {c d : Curve} (hp : p.ofChord c) (h0 : p.first = 0)
    (h1 : p.last = 1) (hc : halfChord c) (hd : halfChord d) (hsimp : d.Simple)
    (hfol : p.follows d) :
    d.trace ⊆ p.chart '' closure half ∧ p.branch d = d.map (InverseOn p.chart (closure half)) := by
  have hg := isReadChart_of_pocket hp h0 h1 hc
  have h := hp.2.2.2.2.1
  have hentry : p.entry = pt 0 := hg.zero
  have hexit : p.exit = pole := hg.top
  have hd0 : d.run 0 = pt 0 := hd.1
  have hd1 : d.run 1 = pole := hd.2.1
  have ht0 : d.firstTime {pt 0} = 0 := by
    have hmem : (0 : ℝ) ∈ insert 1 {t ∈ unitInterval | d.run t ∈ ({pt 0} : Set Sph)} :=
      mem_insert_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, hd0⟩
    have hlow : (0 : ℝ) ∈ lowerBounds (insert 1 {t ∈ unitInterval | d.run t ∈ ({pt 0} : Set Sph)}) := by
      rintro t (rfl | ⟨ht, -⟩)
      · exact zero_le_one
      · exact ht.1
    exact le_antisymm (csInf_le ⟨0, hlow⟩ hmem) (le_csInf ⟨0, hmem⟩ hlow)
  have ht1 : d.firstTime {pole} = 1 := by
    have hset : insert 1 {t ∈ unitInterval | d.run t ∈ ({pole} : Set Sph)} = {(1 : ℝ)} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
      rintro t (rfl | ⟨ht, he⟩)
      · rfl
      · exact hsimp ht ⟨zero_le_one, le_rfl⟩ ((mem_singleton_iff.1 he).trans hd1.symm)
    unfold Curve.firstTime
    rw [hset, csInf_singleton]
  have hbet : d.between p.entry p.exit = d := by
    unfold Curve.between
    rw [hentry, hexit, ht0, ht1, N1_1.part_zero_one]
  refine ⟨?_, by unfold Pocket.branch; rw [hbet]⟩
  have hsub : d.trace ⊆ closure (onSphere p.dom) := hbet ▸ hfol.2
  refine hsub.trans (closure_minimal ?_ ?_)
  · rw [← h.1.1.1.2.2.1.image_eq]
    exact image_mono subset_closure
  · exact (isClosed_closure.isCompact.image_of_continuousOn hg.cont).isClosed

end IGBlueprint.Lib.N27_4
