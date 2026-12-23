import IGBlueprint.Lib.N77_4First

/-!
# Node 78.1, positive trials: `cell_positive`

The cell of node 77.4 with its pockets has positive probability. Node 77.4 states positive mass for the event that the two paths run in the two ribbons, for every ribbon
pair; its proof works with the smaller cell on which the pockets of the second path stay in the two filled stubs. `cells_spec` keeps what this proof shows of
the cells (`N77_4First.first_half`, the same steps), `some_cell` takes the first cell which is reached (`N77_4Cells.reaches`), so a ribbon pair exists as well.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mcp

open IGBlueprint IGBlueprint.Lib.N77_4First IGBlueprint.Lib.N77_4Cells

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.CurveMeas.sph_borel

/-- **The cells of 77.4 with the pockets**: the law has full conditional support and the product test on them, and they have the topology. -/
theorem cells_spec (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (p : PairParameters) (hp : p.good) (hdis : Disjoint (innerFill A) (outerFill D))
    (hk : ∀ᵐ x ∂P, keepsStubs A D j x) (hs : pairSupport P A D j p) :
    ∃ Z : Sph → Sph → Measure (Curve × Curve), (cellsStubs A D j p Z).Good P ∧
      (cellsStubs A D j p Z).TopoImg (fun B X => ImgPath A D B X) ∧
      ∀ B C, ribbonPair B C A D j → ∀ᵐ X ∂((B.reference p.q .bare).map fun m => (A.join m).join D), ImgPath A D B X := by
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
  exact ⟨_, hgood, htop, himg⟩

/-- **Some cell has positive mass.** -/
theorem some_cell (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (p : PairParameters) (hp : p.good)
    (hP : IsProbabilityMeasure P) (hdis : Disjoint (innerFill A) (outerFill D))
    (hk : ∀ᵐ x ∂P, keepsStubs A D j x) (hs : pairSupport P A D j p) :
    ∃ B C : Ribbon, ribbonPair B C A D j ∧
      Positive P {x | B.confined (x.1.between B.entry B.exit) ∧ x.2 ∈ secondCell A D C} := by
  obtain ⟨Z, hD, htop, himg⟩ := cells_spec P A D j p hp hdis hk hs
  have h0 : 0 < P {x : Curve × Curve | (fun _ : Curve => (0 : ℝ)) x.1 ∈ (univ : Set ℝ)} := by simp
  obtain ⟨k, hkp, W, hW, hsub, h1⟩ := reaches P (cellsStubs A D j p Z) hP hk hD htop himg (fun _ => 0) (fun _ => 0)
    measurable_const measurable_const (ae_of_all _ fun _ => rfl) univ .univ h0
  exact ⟨k.1, k.2, hkp, W, hW, fun x hx => (hsub hx).2, h1⟩

end IGBlueprint.Lib.N78_Mcp

namespace IGBlueprint.E3

/-- **Node 78.1, positive trials: the cell of node 77.4 with its pockets.** -/
theorem cell_positive (p : PairParameters) (hp : p.good) :
    ∀ μ : Measure DirectedPair, IsProbabilityMeasure μ → ∀ (A D : Curve) (j : ℤ),
      Disjoint (innerFill A) (outerFill D) → (∀ᵐ x ∂μ, keepsStubs A D j x) → pairSupport μ A D j p →
      ∃ B C : Ribbon, ribbonPair B C A D j ∧
        Positive μ {x | inStubRibbons B C x ∧
          (x.2.part 0 (x.2.lastTime C.entry)).trace ⊆ innerFill A ∧
          (x.2.part (x.2.firstTime {C.exit}) 1).trace ⊆ outerFill D} := by
  intro μ hμ A D j hdis hk hs
  obtain ⟨B, C, hBC, W, hW, hsub, h0⟩ := Lib.N78_Mcp.some_cell μ A D j p hp hμ hdis hk hs
  exact ⟨B, C, hBC, W, hW, fun x hx => ⟨⟨(hsub hx).1, (hsub hx).2.1⟩, (hsub hx).2.2⟩, h0⟩

end IGBlueprint.E3
