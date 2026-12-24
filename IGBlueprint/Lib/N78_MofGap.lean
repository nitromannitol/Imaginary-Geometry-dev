import IGBlueprint.Lib.N77_1FinMixCod
import IGBlueprint.Lib.N78_MlpCht
import IGBlueprint.Lib.N78_TrlFinGod
import IGBlueprint.Lib.N78_MkvTxt

/-!
# Node 78.1, `OneField`: the lens of the gap at a log point is measurable in the pair

`Rel s x c`: some code over the held line of the pair `x` has the log point `s` in its chart and the path `c`. `rel_iff`: these are the
traversals of the scaled lenses of the gap which hold `s`. `gap_aem`: the traversal is a.e. measurable. `null_hel`: the set of the held
curves with such a lens is null measurable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace

namespace IGBlueprint.Lib.N78_Mof.Gp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Plane IGBlueprint.Lib.N77_1Fin IGBlueprint.Lib.N77_1Fin.Lin
open IGBlueprint.Lib.N77_2Fin (Core core_of_ordered ordered_of_core rel_spec packed_time incident_time proper_deck)

/-- Some code over the held line of `x` has `s` in its chart and the path `c`. -/
def Rel (s : ℂ) (x : DirectedPair) (c : Curve) : Prop :=
  ∃ (n j : ℕ) (w : SeedM.Wt) (g : Ln) (F : C(Hs,ℂ)) (r : RawCurve) (χ : C(unitInterval,ℝ)) (z : Hs),
    (SeedM.Wit x w ∧ F z = s) ∧ (Core w.1.1 g ∧ x.1 = pack w.1.1 ∧ x.2 = pack g) ∧
    (ProperLine w.1.1 ∧ denseSeq ℂ n ∈ Gap w.1.1 (deck 1 ∘ w.1.1)) ∧ ChartOK n j w.1.1 F ∧ PathOK g F r χ ∧ c = Curve.ofRaw r

/-- The witnesses. -/
abbrev Wx := SeedM.Wt × Ln × C(Hs,ℂ) × RawCurve × C(unitInterval,ℝ) × Hs

instance : PolishSpace Hs := isOpen_Hp.polishSpace

/-- **The relation is analytic.** -/
theorem ana_rel (s : ℂ) : Ana fun z : DirectedPair × Curve => Rel s z.1 z.2 := by
  have mc : Measurable fun v : (DirectedPair × Curve) × Wx => (((v.2.2.2.1,0),(v.2.1.1.1,v.2.2.1),v.2.2.2.2.1,v.2.2.2.2.2.1) : Cd) := by fun_prop
  have h (n j : ℕ) : Ana fun z : DirectedPair × Curve => ∃ w : Wx, (SeedM.Wit z.1 w.1 ∧ w.2.2.1 w.2.2.2.2.2 = s) ∧
      (Core w.1.1.1 w.2.1 ∧ z.1.1 = pack w.1.1.1 ∧ z.1.2 = pack w.2.1) ∧
      (ProperLine w.1.1.1 ∧ denseSeq ℂ n ∈ Gap w.1.1.1 (deck 1 ∘ w.1.1.1)) ∧
      ChartOK n j w.1.1.1 w.2.2.1 ∧ PathOK w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 ∧ z.2 = Curve.ofRaw w.2.2.2.1 := by
    refine Ana.ex (P := fun v : (DirectedPair × Curve) × Wx => (SeedM.Wit v.1.1 v.2.1 ∧ v.2.2.2.1 v.2.2.2.2.2.2 = s) ∧
      (Core v.2.1.1.1 v.2.2.1 ∧ v.1.1.1 = pack v.2.1.1.1 ∧ v.1.1.2 = pack v.2.2.1) ∧
      (ProperLine v.2.1.1.1 ∧ denseSeq ℂ n ∈ Gap v.2.1.1.1 (deck 1 ∘ v.2.1.1.1)) ∧
      ChartOK n j v.2.1.1.1 v.2.2.2.1 ∧ PathOK v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 ∧ v.1.2 = Curve.ofRaw v.2.2.2.2.1) ?_
    have h0 : Measurable fun v : (DirectedPair × Curve) × Wx => SeedM.Wit v.1.1 v.2.1 :=
      measurableSet_setOfPred.1 (SeedM.meas_wit (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))
    have h0' : Measurable fun v : (DirectedPair × Curve) × Wx => v.2.2.2.1 v.2.2.2.2.2.2 = s :=
      measurableSet_setOfPred.1 (measurableSet_eq_fun ((continuous_eval.measurable : Measurable fun q : C(Hs,ℂ) × Hs => q.1 q.2).comp
        (by fun_prop : Measurable fun v : (DirectedPair × Curve) × Wx => (v.2.2.2.1,v.2.2.2.2.2.2))) measurable_const)
    have h1 := ana_ends.comp (f := fun v : (DirectedPair × Curve) × Wx => (v.1.1,(v.2.1.1.1,v.2.2.1))) (by fun_prop)
    have h2 := (ana_gap (denseSeq ℂ n)).comp (f := fun v : (DirectedPair × Curve) × Wx => v.2.1.1.1) (by fun_prop)
    have h3 := (N29_8Plane.meas_chart n j).comp mc
    have h4 := meas_path.comp mc
    have h5 : Measurable fun v : (DirectedPair × Curve) × Wx => v.1.2 = Curve.ofRaw v.2.2.2.2.1 :=
      measurableSet_setOfPred.1 (measurableSet_eq_fun (by fun_prop) (measurable_ofRaw.comp (by fun_prop)))
    exact (Ana.of_meas (h0.and h0')).and (h1.and (h2.and (.of_meas (h3.and (h4.and h5)))))
  refine (Ana.exc fun n => Ana.exc (h n)).congr fun z => exists_congr fun n => exists_congr fun j => ?_
  exact ⟨fun ⟨w,h⟩ => ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2,h⟩,fun ⟨w,g,F,r,χ,z',h⟩ => ⟨(w,g,F,r,χ,z'),h⟩⟩

variable {s : ℂ} {x : DirectedPair} {c : Curve}

/-- **The relation gives the traversals of the lenses of the gap which hold `s`.** -/
theorem rel_iff (h : SeedM.Good x) : Rel s x c ↔ ∃ l, gapLensProp (liftA x) s l ∧ c = l.traversal (liftB x).packedLine := by
  have h' : orderedLifts (liftA x) (liftB x) x := h
  have hc := core_of_ordered h'
  constructor
  · rintro ⟨n,j,w,g,F,r,χ,z,⟨hw,hz⟩,⟨hC,h1,h2⟩,⟨-,hn⟩,hF,hr,rfl⟩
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
    subst hj
    have h3 := path_unique (a := passOf w.1.1) (b := passOf g) hC hl hs hn' hF hr
    have hsd : s ∈ points l.dom := hV ▸ ⟨z,hz⟩
    obtain ⟨u,hu,hus⟩ := (lift_ok (a := passOf w.1.1) (b := passOf g) hC hl).surj hsd
    have hl' : l.incident (liftA x) ((liftA x).translate 1) :=
      incident_time (a := passOf w.1.1) (c := (passOf w.1.1).translate 1) hC.lf (proper_deck hC.lf 1) o o ho
        (by show deck 1 ∘ (liftA x).pos = _; rw [ho]; rfl) hl
    refine ⟨l,⟨hl',hs,hsd,u,hu,hus⟩,?_⟩
    rw [h3]
    have h4 := (rel_spec (a := liftA x) (b := passOf g) (A := x.1) (B := x.2) (ordered_of_core h'.1 (by rw [h2]; exact pass_lifts hC.lg) (by
      rw [ho]; exact hC.time o (OrderIso.refl ℝ)))).2
    exact congrArg l.traversal h4.symm
  · rintro ⟨l,⟨hl,hs,hsd,u,hu,hus⟩,rfl⟩
    obtain ⟨w,hw,ha,hb⟩ := SeedM.wit_of_good h
    obtain ⟨n,hn⟩ := exists_dense hc hl
    obtain ⟨o,F,r,χ,h3,h4,h5⟩ := has_path hc hl hs hn
    have hc' := hc.time (OrderIso.refl ℝ) o
    have hV := image_eq hc hl h3 hn
    obtain ⟨z,hz⟩ : s ∈ range F := hV ▸ hsd
    refine ⟨n,idx l,w,⟨_,hc'.lg.cont⟩,F,r,χ,z,⟨hw,hz⟩,⟨?_,?_,(pack_eq h'.2.1 o).symm⟩,?_,?_,h4,h5.symm⟩
    · rw [←ha]; exact hc'
    · rw [←ha]; exact (pack_eq h'.1 (OrderIso.refl ℝ)).symm
    · rw [←ha]; exact ⟨hc.lf,dom_sub hl hn⟩
    · rw [←ha]; exact h3

/-- Two lenses of the gap which hold one point have one traversal. -/
theorem gap_unique (h : SeedM.Good x) {l l' : Lens} (hl : gapLensProp (liftA x) s l) (hl' : gapLensProp (liftA x) s l') (q : Curve) :
    l.traversal q = l'.traversal q := by
  have h' : orderedLifts (liftA x) (liftB x) x := h
  have hc := SeedM.core_of_ordered h'
  have hd : points l.dom = points l'.dom := by
    obtain ⟨z,hz,hU⟩ := hl.1.2.1
    obtain ⟨z',hz',hU'⟩ := hl'.1.2.1
    have h1 := hl.2.2.1
    have h2 := hl'.2.2.1
    rw [hU] at h1 ⊢
    rw [hU'] at h2 ⊢
    rw [connectedComponentIn_eq h1,connectedComponentIn_eq h2]
  obtain ⟨h0,h1⟩ := N78_Mlp.ends_same (c := (liftA x).translate 1) hc.lf (SeedM.proper_deck hc.lf 1) (hc.lo.trans hc.hi) hl.1 hl'.1 hd
  exact N78_Mlp.traversal_same (N78_Mlp.chart_same h' hl.1 hl'.1 hl.2.1 hl'.2.1 (TopologicalSpace.Opens.ext hd)) h0 h1 q

/-- **The traversal of the lens of the gap which holds `s` is a.e. measurable.** -/
theorem gap_aem (s : ℂ) (μ : Measure DirectedPair) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, SeedM.Good x) :
    AEMeasurable (fun x => (gapLens (liftA x) s).traversal (liftB x).packedLine) (μ.restrict {x | ∃ l, gapLensProp (liftA x) s l}) := by
  classical
  let T : DirectedPair → Curve := fun x => if h : ∃ c, SeedM.Good x ∧ Rel s x c then h.choose else Curve.const pole
  have hg {x : DirectedPair} {c : Curve} (h : Rel s x c) : SeedM.Good x := by
    obtain ⟨n,j,w,g,F,r,χ,z,⟨hw,-⟩,-⟩ := h
    exact (SeedM.good_of_wit hw).1
  have hT {x : DirectedPair} {c : Curve} (h : Rel s x c) : T x = c := by
    have h1 : ∃ c, SeedM.Good x ∧ Rel s x c := ⟨c,hg h,h⟩
    show (if h : ∃ c, SeedM.Good x ∧ Rel s x c then h.choose else Curve.const pole) = c
    rw [dite_eq_left h1]
    obtain ⟨l,hl,e⟩ := (rel_iff (hg h)).1 h1.choose_spec.2
    obtain ⟨l',hl',e'⟩ := (rel_iff (hg h)).1 h
    rw [e,e']
    exact gap_unique (hg h) hl hl' _
  have hm : AEMeasurable T μ := (ana_rel s).graph (T := T) (z₀ := Curve.const pole) (fun _ _ h => hT h)
    (fun x h => dite_eq_right fun ⟨c,h1⟩ => h ⟨c,h1.2⟩) μ
  have hN : NullMeasurableSet {x | ∃ l, gapLensProp (liftA x) s l} μ := by
    refine ((ana_rel s).ex.null μ).congr ?_
    filter_upwards [hμ] with x hx
    refine propext ⟨fun ⟨c,hc⟩ => ?_,fun ⟨l,hl⟩ => ⟨_,(rel_iff hx).2 ⟨l,hl,rfl⟩⟩⟩
    obtain ⟨l,hl,-⟩ := (rel_iff hx).1 hc
    exact ⟨l,hl⟩
  refine (hm.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem₀ hN,ae_restrict_of_ae hμ] with x hx hG
  exact hT ((rel_iff hG).2 ⟨_,Classical.epsilon_spec (p := gapLensProp (liftA x) s) hx,rfl⟩)

/-- **The held curves with a lens of the gap which holds `s`.** -/
theorem null_hel (s : ℂ) (μ : Measure DirectedPair) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, SeedM.Good x) :
    NullMeasurableSet {q : Curve | ∃ l, gapLensProp (heldLift q) s l} (μ.map Prod.fst) := by
  let R (v : Curve × (Curve × SeedM.Wt)) : Prop := SeedM.Wit (v.1,v.2.1) v.2.2
  have hR : Ana R := .of_meas (measurableSet_setOfPred.1 (SeedM.meas_wit (by fun_prop) (by fun_prop)))
  have hG := (ana_gap s).comp (f := fun v : Curve × (Curve × SeedM.Wt) => v.2.2.1.1) (by fun_prop)
  have h1 := (hR.and hG).ex.null (μ.map Prod.fst)
  have h2 : ∀ᵐ q ∂μ.map Prod.fst, ∃ y, R (q,y) := by
    have h3 := hR.ex.null (μ.map Prod.fst)
    have h4 := Measure.map_apply₀ (measurable_fst (α := Curve) (β := Curve)).aemeasurable h3.compl
    refine h4.trans ?_
    have h5 : (Prod.fst : DirectedPair → Curve) ⁻¹' {q | ∃ y, R (q,y)}ᶜ ⊆ {x | ¬SeedM.Good x} := fun x hx hG => by
      obtain ⟨w,hw,-⟩ := SeedM.wit_of_good hG
      exact hx ⟨(x.2,w),hw⟩
    exact measure_mono_null h5 hμ
  refine h1.congr ?_
  filter_upwards [h2] with q hq
  have key {y : Curve × SeedM.Wt} (hy : SeedM.Wit (q,y.1) y.2) :
      (∃ l, gapLensProp (heldLift q) s l) ↔ s ∈ Gap y.2.1.1 (deck 1 ∘ y.2.1.1) := by
    obtain ⟨hg,o,-,ho,-⟩ := SeedM.good_of_wit hy
    have h' : orderedLifts (heldLift q) (liftB (q,y.1)) (q,y.1) := hg
    have hc := core_of_ordered h'
    have ho' : (heldLift q).pos = y.2.1.1 ∘ o := ho
    have hp : Gap (heldLift q).pos (deck 1 ∘ (heldLift q).pos) = Gap y.2.1.1 (deck 1 ∘ y.2.1.1) := by
      show upSet _ ∩ downSet _ = upSet _ ∩ downSet _
      rw [ho',←Function.comp_assoc,N77_2Fin.up_congr (N77_2Fin.range_time _ o),N77_2Fin.down_congr (N77_2Fin.range_time _ o)]
    rw [←hp]
    constructor
    · rintro ⟨l,hl,-,hs,-⟩
      exact dom_sub hl hs
    · intro hs
      obtain ⟨l,⟨hl,hs'⟩,hd⟩ := (clauses (A := q) (B := y.1) h').1 _ ⟨_,hs,rfl⟩
      have hsd : s ∈ points l.dom := by rw [hd]; exact mem_connectedComponentIn hs
      obtain ⟨u,hu,hus⟩ := (lift_ok hc hl).surj hsd
      exact ⟨l,hl,hs',hsd,u,hu,hus⟩
  refine propext ⟨fun ⟨y,hy,_,hs⟩ => (key hy).2 hs,fun h => ?_⟩
  obtain ⟨y,hy⟩ := hq
  exact ⟨y,hy,hy.2.2.2.lf,(key hy).1 h⟩

end IGBlueprint.Lib.N78_Mof.Gp
