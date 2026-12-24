import IGBlueprint.Lib.N78_MofMea

/-!
# Node 78.1, `WorldStep`: that two log points are in one lens of the gap is measurable

`Rel2 s s'`: the relation `Gp.Rel` of `N78_MofGap` with a second log point `s'` in the same chart. `null_both`: the pairs whose held path has a lens of the gap
with both points form a null measurable set. `Same`, `same_iff`: this is the case where the two chosen lenses have one domain. `null_same`: for both `j`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace

namespace IGBlueprint.Lib.N78_Mxv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Plane IGBlueprint.Lib.N77_1Fin IGBlueprint.Lib.N77_1Fin.Lin
open IGBlueprint.Lib.N77_2Fin (Core core_of_ordered ordered_of_core rel_spec packed_time incident_time proper_deck)
open IGBlueprint.Lib.N78_Mof (Hel measurable_pr)
open IGBlueprint.Lib.N78_Mof.Gp (Wx gap_unique)

attribute [-instance] IGBlueprint.curveTopology

/-- Some code over the held line of `x` has `s` and `s'` in its chart. -/
def Rel2 (s s' : ℂ) (x : DirectedPair) : Prop :=
  ∃ (n j : ℕ) (w : SeedM.Wt) (g : Ln) (F : C(Hs,ℂ)) (r : RawCurve) (χ : C(unitInterval,ℝ)) (z z' : Hs),
    (SeedM.Wit x w ∧ F z = s ∧ F z' = s') ∧ (Core w.1.1 g ∧ x.1 = pack w.1.1 ∧ x.2 = pack g) ∧
    (ProperLine w.1.1 ∧ denseSeq ℂ n ∈ Gap w.1.1 (deck 1 ∘ w.1.1)) ∧ ChartOK n j w.1.1 F ∧ PathOK g F r χ

/-- **The relation is analytic.** -/
theorem ana_rel2 (s s' : ℂ) : Ana fun x : DirectedPair => Rel2 s s' x := by
  have mc : Measurable fun v : DirectedPair × (Wx × Hs) => (((v.2.1.2.2.1,0),(v.2.1.1.1.1,v.2.1.2.1),v.2.1.2.2.2.1,v.2.1.2.2.2.2.1) : Cd) := by fun_prop
  have h (n j : ℕ) : Ana fun x : DirectedPair => ∃ y : Wx × Hs, (SeedM.Wit x y.1.1 ∧ y.1.2.2.1 y.1.2.2.2.2.2 = s ∧ y.1.2.2.1 y.2 = s') ∧
      (Core y.1.1.1.1 y.1.2.1 ∧ x.1 = pack y.1.1.1.1 ∧ x.2 = pack y.1.2.1) ∧
      (ProperLine y.1.1.1.1 ∧ denseSeq ℂ n ∈ Gap y.1.1.1.1 (deck 1 ∘ y.1.1.1.1)) ∧
      ChartOK n j y.1.1.1.1 y.1.2.2.1 ∧ PathOK y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2.1 := by
    refine Ana.ex (P := fun v : DirectedPair × (Wx × Hs) => (SeedM.Wit v.1 v.2.1.1 ∧ v.2.1.2.2.1 v.2.1.2.2.2.2.2 = s ∧ v.2.1.2.2.1 v.2.2 = s') ∧
      (Core v.2.1.1.1.1 v.2.1.2.1 ∧ v.1.1 = pack v.2.1.1.1.1 ∧ v.1.2 = pack v.2.1.2.1) ∧
      (ProperLine v.2.1.1.1.1 ∧ denseSeq ℂ n ∈ Gap v.2.1.1.1.1 (deck 1 ∘ v.2.1.1.1.1)) ∧
      ChartOK n j v.2.1.1.1.1 v.2.1.2.2.1 ∧ PathOK v.2.1.2.1 v.2.1.2.2.1 v.2.1.2.2.2.1 v.2.1.2.2.2.2.1) ?_
    have h0 : Measurable fun v : DirectedPair × (Wx × Hs) => SeedM.Wit v.1 v.2.1.1 :=
      measurableSet_setOfPred.1 (SeedM.meas_wit measurable_fst ((measurable_fst.comp measurable_fst).comp measurable_snd))
    have ev : ∀ (t : ℂ) {f : DirectedPair × (Wx × Hs) → C(Hs,ℂ) × Hs}, Measurable f → Measurable fun v => (f v).1 (f v).2 = t := fun t f hf =>
      measurableSet_setOfPred.1 (measurableSet_eq_fun ((continuous_eval.measurable : Measurable fun q : C(Hs,ℂ) × Hs => q.1 q.2).comp hf) measurable_const)
    have h0' := ev s (f := fun v => (v.2.1.2.2.1,v.2.1.2.2.2.2.2)) (by fun_prop)
    have h0'' := ev s' (f := fun v => (v.2.1.2.2.1,v.2.2)) (by fun_prop)
    have h1 := ana_ends.comp (f := fun v : DirectedPair × (Wx × Hs) => (v.1,(v.2.1.1.1.1,v.2.1.2.1))) (by fun_prop)
    have h2 := (ana_gap (denseSeq ℂ n)).comp (f := fun v : DirectedPair × (Wx × Hs) => v.2.1.1.1.1) (by fun_prop)
    have h3 := (N29_8Plane.meas_chart n j).comp mc
    have h4 := meas_path.comp mc
    exact (Ana.of_meas (h0.and (h0'.and h0''))).and (h1.and (h2.and (.of_meas (h3.and h4))))
  refine (Ana.exc fun n => Ana.exc (h n)).congr fun x => exists_congr fun n => exists_congr fun j => ?_
  exact ⟨fun ⟨w,h⟩ => ⟨w.1.1,w.1.2.1,w.1.2.2.1,w.1.2.2.2.1,w.1.2.2.2.2.1,w.1.2.2.2.2.2,w.2,h⟩,fun ⟨w,g,F,r,χ,z,z',h⟩ => ⟨((w,g,F,r,χ,z),z'),h⟩⟩

variable {s s' : ℂ} {x : DirectedPair}

/-- **The relation gives the lenses of the gap which hold `s` and `s'`.** -/
theorem rel2_iff (h : SeedM.Good x) : Rel2 s s' x ↔ ∃ l, gapLensProp (liftA x) s l ∧ gapLensProp (liftA x) s' l := by
  have h' : orderedLifts (liftA x) (liftB x) x := h
  have hc := core_of_ordered h'
  constructor
  · rintro ⟨n,j,w,g,F,r,χ,z,z',⟨hw,hz,hz'⟩,⟨hC,h1,h2⟩,⟨-,hn⟩,hF,hr⟩
    obtain ⟨-,o,-,ho,-⟩ := SeedM.good_of_wit hw
    have hO : orderedLifts (passOf w.1.1) (passOf g) x := by
      have := ordered_of_core (pass_lifts hC.lf) (pass_lifts hC.lg) hC
      rwa [←h1,←h2] at this
    obtain ⟨l,⟨hl,hs⟩,hd⟩ := (clauses (A := x.1) (B := x.2) hO).1 _ ⟨_,hn,rfl⟩
    have hn' : denseSeq ℂ n ∈ points l.dom := by rw [hd]; exact mem_connectedComponentIn hn
    have hV := image_eq (a := passOf w.1.1) (b := passOf g) hC hl hF hn'
    have hsd : s ∈ points l.dom := hV ▸ ⟨z,hz⟩
    have hsd' : s' ∈ points l.dom := hV ▸ ⟨z',hz'⟩
    obtain ⟨u,hu,hus⟩ := (lift_ok (a := passOf w.1.1) (b := passOf g) hC hl).surj hsd
    obtain ⟨u',hu',hus'⟩ := (lift_ok (a := passOf w.1.1) (b := passOf g) hC hl).surj hsd'
    have hl' : l.incident (liftA x) ((liftA x).translate 1) :=
      incident_time (a := passOf w.1.1) (c := (passOf w.1.1).translate 1) hC.lf (proper_deck hC.lf 1) o o ho
        (by show deck 1 ∘ (liftA x).pos = _; rw [ho]; rfl) hl
    exact ⟨l,⟨hl',hs,hsd,u,hu,hus⟩,⟨hl',hs,hsd',u',hu',hus'⟩⟩
  · rintro ⟨l,⟨hl,hs,hsd,-⟩,⟨-,-,hsd',-⟩⟩
    obtain ⟨w,hw,ha,hb⟩ := SeedM.wit_of_good h
    obtain ⟨n,hn⟩ := exists_dense hc hl
    obtain ⟨o,F,r,χ,h3,h4,h5⟩ := has_path hc hl hs hn
    have hc' := hc.time (OrderIso.refl ℝ) o
    have hV := image_eq hc hl h3 hn
    obtain ⟨z,hz⟩ : s ∈ range F := hV ▸ hsd
    obtain ⟨z',hz'⟩ : s' ∈ range F := hV ▸ hsd'
    refine ⟨n,idx l,w,⟨_,hc'.lg.cont⟩,F,r,χ,z,z',⟨hw,hz,hz'⟩,⟨?_,?_,(pack_eq h'.2.1 o).symm⟩,?_,?_,h4⟩
    · rw [←ha]; exact hc'
    · rw [←ha]; exact (pack_eq h'.1 (OrderIso.refl ℝ)).symm
    · rw [←ha]; exact ⟨hc.lf,dom_sub hl hn⟩
    · rw [←ha]; exact h3

/-- One lens of the gap holds both points. -/
def Same (q : Curve) (s s' : ℂ) : Prop := ∃ l, gapLensProp (heldLift q) s l ∧ gapLensProp (heldLift q) s' l

theorem null_both (s s' : ℂ) (μ : Measure DirectedPair) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, SeedM.Good x) :
    NullMeasurableSet {x | Same x.1 s s'} μ :=
  ((ana_rel2 s s').null μ).congr (hμ.mono fun _ hx => propext (rel2_iff hx))

theorem lens_dom {a c : Passage} {l l' : Lens} (hl : l.incident a c) (hl' : l'.incident a c) {s : ℂ} (h : s ∈ points l.dom) (h' : s ∈ points l'.dom) :
    points l.dom = points l'.dom := by
  obtain ⟨z,-,hU⟩ := hl.2.1
  obtain ⟨z',-,hU'⟩ := hl'.2.1
  rw [hU] at h ⊢
  rw [hU'] at h' ⊢
  rw [connectedComponentIn_eq h,connectedComponentIn_eq h']

/-- **One lens holds both points: both lenses exist and have the same domain.** -/
theorem same_iff {q : Curve} {b : Passage} {y : DirectedPair} (ho : orderedLifts (heldLift q) b y) : Same q s s' ↔ q ∈ Hel s ∧ q ∈ Hel s' ∧ (gapLens (heldLift q) s).dom = (gapLens (heldLift q) s').dom := by
  constructor
  · rintro ⟨l,h,h'⟩
    have g := Classical.epsilon_spec (p := gapLensProp (heldLift q) s) ⟨l,h⟩
    have g' := Classical.epsilon_spec (p := gapLensProp (heldLift q) s') ⟨l,h'⟩
    exact ⟨⟨l,h⟩,⟨l,h'⟩,Opens.ext ((lens_dom g.1 h.1 g.2.2.1 h.2.2.1).trans (lens_dom g'.1 h'.1 g'.2.2.1 h'.2.2.1).symm)⟩
  · rintro ⟨h,h',hd⟩
    obtain ⟨g1,g2,g3,g4⟩ := Classical.epsilon_spec (p := gapLensProp (heldLift q) s) h
    have g' := Classical.epsilon_spec (p := gapLensProp (heldLift q) s') h'
    have hm : s' ∈ points (gapLens (heldLift q) s).dom := by rw [hd]; exact g'.2.2.1
    exact ⟨_,⟨g1,g2,g3,g4⟩,⟨g1,g2,hm,(lift_ok (core_of_ordered ho) g1).surj hm⟩⟩

/-- **The pairs with both points in one lens of the held path.** -/
theorem null_same {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) (s s' : ℂ) :
    NullMeasurableSet {x | Same (pr x j) s s'} P := by
  have := hP.1
  cases j
  · exact null_both s s' P (SeedM.ae_good p P hP)
  · have hm : Measurable (Prod.swap : DirectedPair → DirectedPair) := measurable_swap
    have he : MeasurableEmbedding (Prod.swap : DirectedPair → DirectedPair) := (MeasurableEquiv.prodComm (α := Curve) (β := Curve)).measurableEmbedding
    have hG : ∀ᵐ x ∂P.map Prod.swap, SeedM.Good x := he.ae_map_iff.2 (Msc.ae_good_swap p P hP)
    have h := null_both s s' (P.map Prod.swap) hG
    have hq : Measure.QuasiMeasurePreserving Prod.swap P (P.map Prod.swap) := hm.quasiMeasurePreserving P
    have h1 := h.preimage hq
    have e : Prod.swap ⁻¹' {x : DirectedPair | Same x.1 s s'} = {x : DirectedPair | Same (pr x true) s s'} := Set.ext fun x => Iff.rfl
    rwa [e] at h1

end IGBlueprint.Lib.N78_Mxv
