import IGBlueprint.Lib.N78_MofGap
import IGBlueprint.Lib.N78_MufFib

/-!
# Node 78.1, `LawStep`, part (a): the chart and the chord of the lens `n` are measurable in the pair

`Rel n x F c`: `F` is the chart of the lens `n` of `x.1` (in the covering plane) and `c` is the chord of `x.2` in it, on codes; this is analytic (`ana_rel`,
as in `N78_MofGap`, whose relation has a fixed point in place of the index). `rel_iff`: on good pairs this is what it should be. `chart_aem`: both are a.e. measurable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Muf.Jm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Plane IGBlueprint.Lib.N77_1Fin IGBlueprint.Lib.N77_1Fin.Lin
open IGBlueprint.Lib.N77_2Fin (Core core_of_ordered ordered_of_core rel_spec packed_time incident_time proper_deck)

abbrev Wx := SeedM.Wt × Ln × RawCurve × C(unitInterval,ℝ)

/-- Some code over the held line of `x` has the index `j`, the chart `F` and the path `c`. -/
def Rel (j : ℕ) (x : DirectedPair) (F : C(Hs,ℂ)) (c : Curve) : Prop :=
  ∃ (n : ℕ) (w : SeedM.Wt) (g : Ln) (r : RawCurve) (χ : C(unitInterval,ℝ)),
    SeedM.Wit x w ∧ (Core w.1.1 g ∧ x.1 = pack w.1.1 ∧ x.2 = pack g) ∧
    (ProperLine w.1.1 ∧ denseSeq ℂ n ∈ Gap w.1.1 (deck 1 ∘ w.1.1)) ∧ ChartOK n j w.1.1 F ∧ PathOK g F r χ ∧ c = Curve.ofRaw r

theorem ana_rel (j : ℕ) : Ana fun z : DirectedPair × (C(Hs,ℂ) × Curve) => Rel j z.1 z.2.1 z.2.2 := by
  have mc : Measurable fun v : (DirectedPair × (C(Hs,ℂ) × Curve)) × Wx => (((v.1.2.1,0),(v.2.1.1.1,v.2.2.1),v.2.2.2.1,v.2.2.2.2) : Cd) := by fun_prop
  have h (n : ℕ) : Ana fun z : DirectedPair × (C(Hs,ℂ) × Curve) => ∃ w : Wx, SeedM.Wit z.1 w.1 ∧
      (Core w.1.1.1 w.2.1 ∧ z.1.1 = pack w.1.1.1 ∧ z.1.2 = pack w.2.1) ∧
      (ProperLine w.1.1.1 ∧ denseSeq ℂ n ∈ Gap w.1.1.1 (deck 1 ∘ w.1.1.1)) ∧
      ChartOK n j w.1.1.1 z.2.1 ∧ PathOK w.2.1 z.2.1 w.2.2.1 w.2.2.2 ∧ z.2.2 = Curve.ofRaw w.2.2.1 := by
    refine Ana.ex (P := fun v : (DirectedPair × (C(Hs,ℂ) × Curve)) × Wx => SeedM.Wit v.1.1 v.2.1 ∧
      (Core v.2.1.1.1 v.2.2.1 ∧ v.1.1.1 = pack v.2.1.1.1 ∧ v.1.1.2 = pack v.2.2.1) ∧
      (ProperLine v.2.1.1.1 ∧ denseSeq ℂ n ∈ Gap v.2.1.1.1 (deck 1 ∘ v.2.1.1.1)) ∧
      ChartOK n j v.2.1.1.1 v.1.2.1 ∧ PathOK v.2.2.1 v.1.2.1 v.2.2.2.1 v.2.2.2.2 ∧ v.1.2.2 = Curve.ofRaw v.2.2.2.1) ?_
    have h0 : Measurable fun v : (DirectedPair × (C(Hs,ℂ) × Curve)) × Wx => SeedM.Wit v.1.1 v.2.1 :=
      measurableSet_setOfPred.1 (SeedM.meas_wit (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))
    have h1 := ana_ends.comp (f := fun v : (DirectedPair × (C(Hs,ℂ) × Curve)) × Wx => (v.1.1,(v.2.1.1.1,v.2.2.1))) (by fun_prop)
    have h2 := (ana_gap (denseSeq ℂ n)).comp (f := fun v : (DirectedPair × (C(Hs,ℂ) × Curve)) × Wx => v.2.1.1.1) (by fun_prop)
    have h3 := (N29_8Plane.meas_chart n j).comp mc
    have h4 := meas_path.comp mc
    have h5 : Measurable fun v : (DirectedPair × (C(Hs,ℂ) × Curve)) × Wx => v.1.2.2 = Curve.ofRaw v.2.2.2.1 :=
      measurableSet_setOfPred.1 (measurableSet_eq_fun (by fun_prop) (measurable_ofRaw.comp (by fun_prop)))
    exact (Ana.of_meas h0).and (h1.and (h2.and (.of_meas (h3.and (h4.and h5)))))
  refine (Ana.exc h).congr fun z => exists_congr fun n => ?_
  exact ⟨fun ⟨w,h⟩ => ⟨w.1,w.2.1,w.2.2.1,w.2.2.2,h⟩,fun ⟨w,g,r,χ,h⟩ => ⟨(w,g,r,χ),h⟩⟩

variable {j : ℕ} {x : DirectedPair} {c : Curve} {F : C(Hs,ℂ)}

/-- Two lenses with one index are the same in the closed half-plane. -/
theorem same_lens (h : SeedM.Good x) {l : Lens} (hl : stubLensAt x.1 j l) (hj : j ∈ lensIdx x.1) :
    EqOn l.chart (lensAt x.1 j).chart (closure half) ∧ ∀ q, l.traversal q = (lensAt x.1 j).traversal q := by
  have h' : orderedLifts (heldLift x.1) (liftB x) x := h
  have hc := SeedM.core_of_ordered h'
  have hk := lensAt_spec hj
  obtain ⟨-, -, hbij, -⟩ := (N77_5Second.triple_of h').2.2.2
  obtain ⟨v, hv, ev⟩ := hl.2.1
  obtain ⟨w, hw, ew⟩ := hk.2.1
  obtain ⟨y, hy, e⟩ := hl.1.1.2.1
  obtain ⟨y', hy', e'⟩ := hk.1.1.2.1
  have hvw : v = w := hbij.injOn (connectedComponentIn_subset _ _ (e ▸ hv)) (connectedComponentIn_subset _ _ (e' ▸ hw)) (ev.trans ew.symm)
  subst hvw
  have hd : points l.dom = points (lensAt x.1 j).dom := by
    rw [e] at hv ⊢
    rw [e'] at hw ⊢
    exact (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hw).symm
  obtain ⟨h0,h1⟩ := N78_Mlp.ends_same (c := (heldLift x.1).translate 1) hc.lf (SeedM.proper_deck hc.lf 1) (hc.lo.trans hc.hi) hl.1.1 hk.1.1 hd
  have h2 := N78_Mlp.chart_same h' hl.1.1 hk.1.1 hl.1.2 hk.1.2 (TopologicalSpace.Opens.ext hd)
  exact ⟨h2, N78_Mlp.traversal_same h2 h0 h1⟩

/-- The chart of a code is the chart of the lens. -/
theorem chart_val {a b : Passage} {l : Lens} {n : ℕ} {r : RawCurve} {χ : C(unitInterval,ℝ)} (hc : Core a.pos b.pos) (hl : l.incident a (a.translate 1))
    (hs : l.scaled) (hn : denseSeq ℂ n ∈ points l.dom) (hF : ChartOK n (idx l) a.pos F) (hr : PathOK b.pos F r χ) (z : Hs) : F z = l.liftMap z := by
  obtain ⟨e,c,he⟩ := exists_log (cuts_right hc)
  let b' : Passage := {b with pos := b.pos ∘ c}
  have hc' : Core a.pos b'.pos := hc.time (OrderIso.refl ℝ) c
  obtain ⟨χ',h1⟩ := path_time hr c
  rw [←he] at h1
  have h2 := (map_eq (b := b') hc' he.symm hl hs hn hF h1).1 z z.2
  rwa [ext0_eq _ z.2] at h2

theorem idx_iff {l : Lens} (hl : l.incident (heldLift x.1) ((heldLift x.1).translate 1) ∧ l.scaled) (hne : ∃ i, planeList i ∈ l.physical) :
    idx l = j ↔ stubLensAt x.1 j l := by
  constructor
  · rintro rfl
    exact ⟨hl, Nat.sInf_mem (s := {i | planeList i ∈ l.physical}) hne, fun i hi h => Nat.notMem_of_lt_sInf hi h⟩
  · rintro ⟨-, h1, h2⟩
    exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨j, h1⟩ fun i hi => not_lt.1 fun hij => h2 i hij hi)

/-- **The relation on good pairs.** -/
theorem rel_iff (h : SeedM.Good x) : Rel j x F c ↔ j ∈ lensIdx x.1 ∧ (∀ z : Hs, F z = (lensAt x.1 j).liftMap z) ∧ c = lensPart x.1 (lensAt x.1 j) x.2 := by
  have h' : orderedLifts (heldLift x.1) (liftB x) x := h
  have hc := core_of_ordered h'
  have hD : DenseRange planeList := Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f) ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  constructor
  · rintro ⟨n,w,g,r,χ,hw,⟨hC,h1,h2⟩,⟨-,hn⟩,hF,hr,rfl⟩
    obtain ⟨-,o,-,ho,-⟩ := SeedM.good_of_wit hw
    have hO : orderedLifts (passOf w.1.1) (passOf g) x := by
      have := ordered_of_core (pass_lifts hC.lf) (pass_lifts hC.lg) hC
      rwa [←h1,←h2] at this
    obtain ⟨l,⟨hl,hs⟩,hd⟩ := (clauses (A := x.1) (B := x.2) hO).1 _ ⟨_,hn,rfl⟩
    have hn' : denseSeq ℂ n ∈ points l.dom := by rw [hd]; exact mem_connectedComponentIn hn
    have hV := image_eq (a := passOf w.1.1) (b := passOf g) hC hl hF hn'
    have hj : idx l = j := by
      have e (i : ℕ) : planeList i ∈ l.physical ↔ ∃ z, Complex.exp (F z) = planeList i := by
        show planeList i ∈ Complex.exp '' points l.dom ↔ _
        rw [←hV,←range_comp]; rfl
      refine le_antisymm (Nat.sInf_le ((e j).2 ?_)) (le_csInf ⟨j,(e j).2 ?_⟩ fun i hi => not_lt.1 fun hij => ?_)
      · exact hF.scale.imp fun z hz => hz.2
      · exact hF.scale.imp fun z hz => hz.2
      · obtain ⟨z,hz⟩ := (e i).1 hi
        exact hF.first i hij z hz
    have hl' : l.incident (heldLift x.1) ((heldLift x.1).translate 1) :=
      incident_time (a := passOf w.1.1) (c := (passOf w.1.1).translate 1) hC.lf (proper_deck hC.lf 1) o o ho
        (by show deck 1 ∘ (liftA x).pos = _; rw [ho]; rfl) hl
    have hst : stubLensAt x.1 j l := (idx_iff ⟨hl', hs⟩ (hD.exists_mem_open (Complex.isOpenMap_exp _ l.dom.isOpen) ⟨_, _, hn', rfl⟩)).1 hj
    have hji : j ∈ lensIdx x.1 := ⟨l, hst⟩
    obtain ⟨s1, s2⟩ := same_lens h hst hji
    subst hj
    have hmap := chart_val (a := passOf w.1.1) (b := passOf g) hC hl hs hn' hF hr
    have h3 := path_unique (a := passOf w.1.1) (b := passOf g) hC hl hs hn' hF hr
    refine ⟨hji, fun z => ?_, ?_⟩
    · rw [hmap z]
      show unpack (l.chart (pt z.1)) = unpack ((lensAt x.1 _).chart (pt z.1))
      rw [s1 (subset_closure ⟨_, z.2, rfl⟩)]
    · rw [h3]
      have h4 := (rel_spec (a := liftA x) (b := passOf g) (A := x.1) (B := x.2) (ordered_of_core h'.1 (by rw [h2]; exact pass_lifts hC.lg) (by
        rw [ho]; exact hC.time o (OrderIso.refl ℝ)))).2
      exact (congrArg l.traversal h4.symm).trans (s2 _)
  · rintro ⟨hj,hFl,rfl⟩
    have hk := lensAt_spec hj
    set l := lensAt x.1 j with hldef
    have hl := hk.1.1
    have hs := hk.1.2
    obtain ⟨w,hw,ha,hb⟩ := SeedM.wit_of_good h
    obtain ⟨n,hn⟩ := exists_dense hc hl
    obtain ⟨o,F',r,χ,h3,h4,h5⟩ := has_path hc hl hs hn
    have hc' := hc.time (OrderIso.refl ℝ) o
    have hix : idx l = j := (idx_iff hk.1 ⟨j, hk.2.1⟩).2 hk
    have hFF : F' = F := ContinuousMap.ext fun z =>
      (chart_val (b := {liftB x with pos := (liftB x).pos ∘ o}) hc' hl hs hn h3 h4 z).trans (hFl z).symm
    rw [hix] at h3
    subst hFF
    refine ⟨n,w,⟨_,hc'.lg.cont⟩,r,χ,hw,⟨?_,?_,(pack_eq h'.2.1 o).symm⟩,?_,?_,h4,h5.symm⟩
    · rw [←ha]; exact hc'
    · rw [←ha]; exact (pack_eq h'.1 (OrderIso.refl ℝ)).symm
    · rw [←ha]; exact ⟨hc.lf,dom_sub hl hn⟩
    · rw [←ha]; exact h3

/-- **The chart and the chord of the lens `j` are measurable in the pair.** -/
theorem chart_aem (j : ℕ) (μ : Measure DirectedPair) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, SeedM.Good x) :
    NullMeasurableSet {x : DirectedPair | j ∈ lensIdx x.1} μ ∧ AEMeasurable (fun x => allT x.1 x.2 j) μ ∧
      ∃ G : DirectedPair → C(Hs,ℂ), Measurable G ∧ ∀ᵐ x ∂μ, j ∈ lensIdx x.1 → ∀ z : Hs, G x z = (lensAt x.1 j).liftMap z := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  let z₀ : C(Hs,ℂ) × Curve := (0, default)
  let T : DirectedPair → C(Hs,ℂ) × Curve := fun x => if h : ∃ z : C(Hs,ℂ) × Curve, SeedM.Good x ∧ Rel j x z.1 z.2 then h.choose else z₀
  have hg {x : DirectedPair} {F : C(Hs,ℂ)} {c : Curve} (h : Rel j x F c) : SeedM.Good x := by
    obtain ⟨n,w,g,r,χ,hw,-⟩ := h
    exact (SeedM.good_of_wit hw).1
  have hT {x : DirectedPair} {z : C(Hs,ℂ) × Curve} (h : Rel j x z.1 z.2) : T x = z := by
    have h1 : ∃ z : C(Hs,ℂ) × Curve, SeedM.Good x ∧ Rel j x z.1 z.2 := ⟨z,hg h,h⟩
    show (if h : ∃ z : C(Hs,ℂ) × Curve, SeedM.Good x ∧ Rel j x z.1 z.2 then h.choose else z₀) = z
    rw [dite_eq_left h1]
    obtain ⟨-,a1,a2⟩ := (rel_iff (hg h)).1 h1.choose_spec.2
    obtain ⟨-,b1,b2⟩ := (rel_iff (hg h)).1 h
    exact Prod.ext (ContinuousMap.ext fun y => (a1 y).trans (b1 y).symm) (a2.trans b2.symm)
  have hm : AEMeasurable T μ := (ana_rel j).graph (T := T) (z₀ := z₀) (fun _ _ h => hT h)
    (fun x h => dite_eq_right fun ⟨z,h1⟩ => h ⟨z,h1.2⟩) μ
  have hex : ∀ {x : DirectedPair}, SeedM.Good x → j ∈ lensIdx x.1 → ∃ F : C(Hs,ℂ), Rel j x F (lensPart x.1 (lensAt x.1 j) x.2) := by
    intro x hx hj
    have h' : orderedLifts (heldLift x.1) (liftB x) x := hx
    have hL := lift_ok (core_of_ordered h') (lensAt_spec hj).1.1
    exact ⟨lensF hL, (rel_iff hx).2 ⟨hj, fun z => (ext0_eq _ z.2).symm.trans (lensF_ext hL z.2), rfl⟩⟩
  have hN : NullMeasurableSet {x : DirectedPair | j ∈ lensIdx x.1} μ := by
    refine ((ana_rel j).ex.null μ).congr ?_
    filter_upwards [hμ] with x hx
    refine propext ⟨fun ⟨z,hz⟩ => ((rel_iff hx).1 hz).1,fun hj => ?_⟩
    obtain ⟨F,hF⟩ := hex hx hj
    exact ⟨(F,_),hF⟩
  refine ⟨hN, ?_, fun x => (hm.mk T x).1, measurable_fst.comp hm.measurable_mk, ?_⟩
  · refine (measurable_snd.comp_aemeasurable hm).congr ?_
    filter_upwards [hμ] with x hx
    show (T x).2 = allT x.1 x.2 j
    by_cases hj : j ∈ lensIdx x.1
    · obtain ⟨F,hF⟩ := hex hx hj
      exact (congrArg Prod.snd (hT (z := (F,lensPart x.1 (lensAt x.1 j) x.2)) hF)).trans (ite_eq_left hj).symm
    · have h1 : T x = z₀ := dite_eq_right fun ⟨z,h1⟩ => hj ((rel_iff hx).1 h1.2).1
      rw [h1, allT, ite_eq_right hj]
  · filter_upwards [hμ, hm.ae_eq_mk] with x hx he hj z
    obtain ⟨F,hF⟩ := hex hx hj
    rw [← he, hT (z := (F,_)) hF]
    exact ((rel_iff hx).1 hF).2.1 z

end IGBlueprint.Lib.N78_Muf.Jm
