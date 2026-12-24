import IGBlueprint.Lib.N11_4SgcRun
import IGBlueprint.Lib.N11_4SdgKer

/-! # Node 11.4, `CodeStep`: the chords of the states are a Borel family

`meas_tidy`: a word without its marks of no weight is a Borel function of the word. `stateFam`: over the pairs (environment, state) which a pass reaches with a
ready word, the chords `chS` are a family as in `N11_4RgdFam`. `back_congr`: a path back depends on the chart on the closed half-plane only. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdg IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N3_2 (BankMap fillChart)
open IGBlueprint.Lib.N8_1Fin (bk bk_congr fill_bk st)
open IGBlueprint.Lib.N11_4Rgd (Back ChordFam meas_fill)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### Tidy words -/

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- The marks which satisfy a Borel condition. -/
theorem measurable_filter {l : Ω → Marks} (hl : Measurable l) {P : Set (Ω × (ℝ × ℝ))} (hP : MeasurableSet P) :
    Measurable fun ω => (l ω).filter fun m => (ω, m) ∈ P := by
  have h1 : ∀ L : List ℕ, Measurable fun ω => ((L.map fun i => (l ω).getD i (0, 0)).filter fun m => (ω, m) ∈ P) := by
    intro L
    induction L with
    | nil => exact measurable_const
    | cons i L ih =>
      have e : (fun ω => (((i :: L).map fun i => (l ω).getD i (0, 0)).filter fun m => (ω, m) ∈ P)) = fun ω =>
          if (ω, (l ω).getD i (0, 0)) ∈ P then (l ω).getD i (0, 0) :: ((L.map fun i => (l ω).getD i (0, 0)).filter fun m => (ω, m) ∈ P)
          else ((L.map fun i => (l ω).getD i (0, 0)).filter fun m => (ω, m) ∈ P) := by
        funext ω
        rw [List.map_cons, List.filter_cons]
        simp only [decide_eq_true_eq]
      rw [e]
      exact Measurable.ite ((measurable_id.prodMk (measurable_get hl i)) hP) (measurable_cons ih (measurable_get hl i)) ih
  have h2 : Measurable fun p : ℕ × Ω => (((List.range p.1).map fun i => (l p.2).getD i (0, 0)).filter fun m => (p.2, m) ∈ P) :=
    measurable_from_prod_countable_right fun n => h1 (List.range n)
  convert h2.comp ((measurable_len hl).prodMk measurable_id) using 1
  funext ω
  have e : l ω = (List.range (l ω).length).map fun i => (l ω).getD i (0, 0) := by
    refine List.ext_getElem (by simp) fun i a b => ?_
    simp [a]
  show (l ω).filter _ = ((List.range (l ω).length).map fun i => (l ω).getD i (0, 0)).filter _
  rw [← e]
  rfl

end

theorem netAt_sum (l : Marks) (p : ℝ) : netAt l p = (l.map fun m => if m.1 = p then m.2 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [netAt_cons, ih, List.map_cons, List.sum_cons]

theorem meas_tidyMarks : Measurable tidyMarks := by
  have h : Measurable fun x : Marks × (ℝ × ℝ) => netAt x.1 x.2.1 := by
    simp_rw [netAt_sum]
    exact measurable_sum (Ω := Marks × (ℝ × ℝ)) measurable_fst (f := fun q => if q.2.1 = q.1.2.1 then q.2.2 else 0)
      (Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const)
  refine (congrArg Measurable (funext fun l => List.filter_congr fun m _ => ?_)).mpr
    (measurable_filter measurable_id (P := {x | netAt x.1 x.2.1 ≠ 0}) (h (measurableSet_singleton 0)).compl)
  exact decide_eq_decide.2 Iff.rfl

theorem meas_tidy : Measurable tidy := measurable_word (meas_tidyMarks.comp measurable_left) (meas_tidyMarks.comp measurable_right)

/-! ### The chord of a cursor -/

variable {k : ℝ} {t : Side} {u : Wall} {h : HField} {c : Cursor} {φ : SphereMap}

/-- The chord of a cursor with a ready word is good. -/
theorem tidyData_good (hk : ordinary k) (hS : St k t u h c) (hr : c.w.ready) (hφ : Cht φ) : (tidyData φ c).good := by
  obtain ⟨V, hV, hs⟩ := hφ.ext
  obtain ⟨h1, h2⟩ := extended_emb hV hs hS.trav.emb
  exact ⟨(tidy_same hk.1 hS.ord).2.1.2 hr, h1, h2.trans hs⟩

/-- The chord of a state, in the chart `φ`. -/
def chS (φ : SphereMap) (s : Cst) : ChordData := ⟨tidy s.2.1, φ ∘ fillChart s.2.2⟩

theorem chS_eq (hS : St k t u h c) : (tidyData φ c).w = (chS φ (st c)).w ∧ EqOn (tidyData φ c).f (chS φ (st c)).f (closure half) :=
  ⟨rfl, fun _ hp => congrArg φ (fill_bk hS.trav.emb.cont hp).symm⟩

/-- **The chords of the states** are a Borel family. -/
theorem stateFam (hk : ordinary k) {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {V : Set Y} {w : Y → Wall} {φ : Y → SphereMap}
    {f : Y × Sph → Sph} (hV : Ana V) (mw : Measurable w) (mf : Measurable f)
    (H : ∀ v ∈ V, (w v).valid ∧ Cht (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half)) :
    ChordFam {x : Y × Cst | x.1 ∈ V ∧ (w x.1, x.2) ∈ Reach k t ∧ x.2.2.1.ready} fun x => chS (φ x.1) x.2 := by
  have m2 : Measurable fun x : Y × Cst => x.2.2.1 := measurable_snd.snd.fst
  refine ⟨(hV.preimage measurable_fst).inter (((ana_reach k t).preimage ((mw.comp measurable_fst).prodMk measurable_snd)).inter
    (m2 measurableSet_rdy).ana), ?_, ⟨_, meas_tidy.comp m2, fun _ _ => rfl⟩,
    ⟨fun x => f (x.1.1, fillChart x.1.2.2.2 x.2), mf.comp (measurable_fst.fst.prodMk
      (meas_fill.comp (measurable_fst.snd.snd.snd.prodMk measurable_snd))), ?_⟩⟩
  · rintro ⟨v, s⟩ ⟨hv, hR, hr⟩
    obtain ⟨c, hc, rfl⟩ := (runs_iff hk (H v hv).1 s).2 hR
    obtain ⟨h, hS⟩ := runs_st hk (H v hv).1 hc
    exact N11_4Gate.good_congr (chS_eq hS).1.symm (chS_eq hS).2.symm (tidyData_good hk hS hr (H v hv).2.1)
  · rintro ⟨v, s⟩ ⟨hv, hR, hr⟩ p hp
    obtain ⟨c, hc, rfl⟩ := (runs_iff hk (H v hv).1 s).2 hR
    obtain ⟨h, hS⟩ := runs_st hk (H v hv).1 hc
    refine (H v hv).2.2 ?_
    show fillChart (bk c.chart) p ∈ closure half
    rw [fill_bk hS.trav.emb.cont hp]; exact hS.trav.emb.maps hp

/-! ### Paths back -/

/-- The chart after a path back maps the closed half-plane into itself. -/
theorem seg_maps {g : ChordData} {z b : Curve} (hb : Back g z b) : MapsTo (StrongMarkov.segChart b) (closure half) (closure half) := by
  intro p hp
  obtain ⟨a, v, ha, -, hs⟩ := hb.stage
  obtain ⟨m1, -⟩ := N11_3Fin.zip_maps ha hs.1
  have e : StrongMarkov.segChart (a.segment v) p = a.zipChart v p := StrongMarkov.segChart_spec ha hs.1 hp
  rw [hs.2.2]; exact e ▸ m1 hp

/-- A path back depends on the word, and on the chart on the closed half-plane. -/
theorem back_congr {g g' : ChordData} {z b : Curve} (hw : g'.w = g.w) (hf : EqOn g'.f g.f (closure half)) (hb : Back g z b) : Back g' z b := by
  refine ⟨hw ▸ hb.stage, hb.simple, hb.sub, ?_, N11_4Gate.good_congr (d := N11_4Rgd.slit g b) (congrArg (fun w => StrongMarkov.segWord w b) hw)
    (fun p hp => hf (seg_maps hb hp)) hb.good⟩
  rw [← hb.img, N14_4.mapOnTrace_apply hb.sub, N14_4.mapOnTrace_apply hb.sub]
  exact N17_2Chart.map_congr hb.sub hf

end IGBlueprint.Lib.N11_4Sgc
