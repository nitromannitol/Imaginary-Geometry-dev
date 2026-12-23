import IGBlueprint.Lib.N77_1FinMixRel
import IGBlueprint.Lib.N77_1FinKerWin

/-!
# Node 77.1, mixtures: the codes are analytic

`ana_ordered`, `ana_code`: the conditions `Ordered` and `Code'` are projections of Borel relations. `trav_aem`: the traversal with a
given index is a.e. measurable for each finite law of the pair.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N77_2Fin (Core exp_arc_cont exp_fun heldLift')

/-- The curve below a line depends on the line in a measurable way. -/
theorem exists_pack : ∃ M : Ln → Curve, Measurable M ∧ ∀ f : Ln, ProperLine f → M f = pack f := by
  refine exists_ext {f : Ln | ProperLine f} (fun f => pack f) ?_
  let R (f : {f : Ln | ProperLine f}) : RawCurve := ⟨fun u => expPacked (pt (lineArc f.1 u)),(exp_arc_cont f.2).domRestrict⟩
  have hR : Measurable R := by
    let _ := CurveBorel.sphMetric
    refine measurable_iff_comap_le.2 ?_
    change MeasurableSpace.comap R (borel RawCurve) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval,MeasurableSpace.comap_iSup]
    refine iSup_le fun u => ?_
    rw [MeasurableSpace.comap_comp]
    refine Measurable.comap_le (β := Sph) ?_
    have hc : Measurable fun f : {f : Ln | ProperLine f} => pt (Complex.exp (f.1 (N29_5Fin.lt u))) :=
      OnePoint.continuous_coe.measurable.comp (Complex.measurable_exp.comp ((ContinuousMap.measurable_eval _).comp measurable_subtype_coe))
    show Measurable fun f : {f : Ln | ProperLine f} => expPacked (pt (lineArc f.1 u))
    unfold lineArc
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact (congrArg Measurable (funext fun f => (N34_5FinPrj.expPacked_pk _).symm)).mp hc
  have h := measurable_ofRaw.comp hR
  refine (congrArg Measurable (funext fun f : {f : Ln | ProperLine f} => ?_)).mp h
  show Curve.ofRaw (R f) = (passOf f.1).packedLine.map expPacked
  rw [exp_fun (a := passOf f.1) f.2]
  exact (N1_2.ofFun_eq_ofRaw (q := R f) fun _ => rfl).symm

/-- The two lines of a pair. -/
theorem ana_ends : Ana fun z : DirectedPair × (Ln × Ln) => Core z.2.1 z.2.2 ∧ z.1.1 = pack z.2.1 ∧ z.1.2 = pack z.2.2 := by
  obtain ⟨M,hM,hMe⟩ := exists_pack
  have h1 : Measurable fun z : DirectedPair × (Ln × Ln) => z.1.1 = M z.2.1 :=
    measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (hM.comp (measurable_fst.comp measurable_snd)))
  have h2 : Measurable fun z : DirectedPair × (Ln × Ln) => z.1.2 = M z.2.2 :=
    measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (hM.comp (measurable_snd.comp measurable_snd)))
  refine ((ana_core.comp measurable_snd).and ((Ana.of_meas h1).and (.of_meas h2))).congr fun z => and_congr_right fun h => ?_
  rw [hMe _ h.lf,hMe _ h.lg]

theorem ana_ordered : Ana Ordered := by
  refine ana_ends.ex.congr fun x => ?_
  exact ⟨fun ⟨z,h⟩ => ⟨z.1,z.2,h⟩,fun ⟨f,g,h⟩ => ⟨(f,g),h⟩⟩

/-- The witnesses of a code. -/
abbrev Wit := (Ln × Ln) × C(Hs,ℂ) × RawCurve × C(unitInterval,ℝ)

/-- **The codes are analytic.** -/
theorem ana_code (j : ℕ) : Ana fun z : DirectedPair × Curve => Code' j z.1 z.2 := by
  have mc : Measurable fun v : (DirectedPair × Curve) × Wit => (((v.2.2.1,0),v.2.1,v.2.2.2) : Cd) := by fun_prop
  have h (n : ℕ) : Ana fun z : DirectedPair × Curve => ∃ w : Wit, ((Core w.1.1 w.1.2 ∧ z.1.1 = pack w.1.1 ∧ z.1.2 = pack w.1.2) ∧
      (ProperLine w.1.1 ∧ denseSeq ℂ n ∈ Gap w.1.1 (deck 1 ∘ w.1.1))) ∧
      ChartOK n j w.1.1 w.2.1 ∧ PathOK w.1.2 w.2.1 w.2.2.1 w.2.2.2 ∧ z.2 = Curve.ofRaw w.2.2.1 := by
    refine Ana.ex (P := fun v : (DirectedPair × Curve) × Wit => ((Core v.2.1.1 v.2.1.2 ∧ v.1.1.1 = pack v.2.1.1 ∧ v.1.1.2 = pack v.2.1.2) ∧
      (ProperLine v.2.1.1 ∧ denseSeq ℂ n ∈ Gap v.2.1.1 (deck 1 ∘ v.2.1.1))) ∧
      ChartOK n j v.2.1.1 v.2.2.1 ∧ PathOK v.2.1.2 v.2.2.1 v.2.2.2.1 v.2.2.2.2 ∧ v.1.2 = Curve.ofRaw v.2.2.2.1) ?_
    have h1 := ana_ends.comp (f := fun v : (DirectedPair × Curve) × Wit => (v.1.1,v.2.1)) (by fun_prop)
    have h2 := (ana_gap (denseSeq ℂ n)).comp (f := fun v : (DirectedPair × Curve) × Wit => v.2.1.1) (by fun_prop)
    have h3 := (N29_8Plane.meas_chart n j).comp mc
    have h4 := meas_path.comp mc
    have h5 : Measurable fun v : (DirectedPair × Curve) × Wit => v.1.2 = Curve.ofRaw v.2.2.2.1 :=
      measurableSet_setOfPred.1 (measurableSet_eq_fun (by fun_prop) (measurable_ofRaw.comp (by fun_prop)))
    exact (h1.and h2).and (.of_meas (h3.and (h4.and h5)))
  refine (Ana.exc h).congr fun z => exists_congr fun n => ?_
  constructor
  · rintro ⟨w,⟨⟨a,b,c⟩,-,d⟩,e,f,g⟩
    exact ⟨w.1.1,w.1.2,w.2.1,w.2.2.1,w.2.2.2,a,d,e,f,b,c,g⟩
  · rintro ⟨f,g,F,r,χ,a,d,e,f',b,c,g'⟩
    exact ⟨((f,g),F,r,χ),⟨⟨a,b,c⟩,a.lf,d⟩,e,f',g'⟩

open Classical in
/-- The traversal with the index `j`. -/
def trav (j : ℕ) (x : DirectedPair) : Curve := if h : ∃ c, Code' j x c then h.choose else Curve.const pole

theorem trav_eq {j : ℕ} {x : DirectedPair} {c : Curve} (h : Code' j x c) : trav j x = c := by
  have h1 : ∃ c, Code' j x c := ⟨c,h⟩
  rw [trav,dite_eq_left h1]
  exact code_unique h1.choose_spec h

/-- **The traversal with the index `j` is a.e. measurable.** -/
theorem trav_aem (j : ℕ) (μ : Measure DirectedPair) [IsFiniteMeasure μ] : AEMeasurable (trav j) μ :=
  (ana_code j).graph (T := trav j) (z₀ := Curve.const pole) (fun _ _ h => trav_eq h) (fun _ h => dite_eq_right h) μ

theorem trav_lens {j : ℕ} {x : DirectedPair} (h : Ordered x) {l : Lens} (hl : Has x.1 j l) :
    trav j x = l.traversal (relativeLift (heldLift' x.1) x.2).packedLine :=
  trav_eq ((code_iff h).2 ⟨l,hl,rfl⟩)

/-- Some lens has the index `j`. -/
def Hit (j : ℕ) (x : DirectedPair) : Prop := ∃ c, Code' j x c

theorem ana_hit (j : ℕ) : Ana (Hit j) := (ana_code j).ex

theorem hit_iff {j : ℕ} {x : DirectedPair} (h : Ordered x) : Hit j x ↔ ∃ l, Has x.1 j l :=
  ⟨fun ⟨_,hc⟩ => ((code_iff h).1 hc).imp fun _ hl => hl.1,fun ⟨l,hl⟩ => ⟨_,(code_iff h).2 ⟨l,hl,rfl⟩⟩⟩

end IGBlueprint.Lib.N77_1Fin
