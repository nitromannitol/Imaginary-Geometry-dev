import IGBlueprint.Lib.N80_5FinEdbTop
import IGBlueprint.Lib.GaLines79

/-!
# Node 79.1: the clause `growthMeasurable`

`GaMeasurable79` has an older and stronger `GrowNull`. `fieldCodeAt` is `fieldCode` of `80.5/GrowRoot.lean` of the other group, with `GrowNullAt` (the Borel description of the
grown cut under the law of the field), which is proved. `growthMeasurable_of`: the clause from the pieces on lines; all pieces on measurability are proved.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.QMeas

open MeasureTheory ProbabilityTheory Set IGBlueprint IGBlueprint.Lib
open scoped ENNReal

theorem fieldCodeAt (p : PairParameters) (hL : LawCode p) (hA : EdgeAngleBorel)
    (hGr : GraphBorel p) (hN : GrowNullAt p) (hU : GraphUnique p) (R : Measure (AnnularCut × ℝ))
    [IsFiniteMeasure R] (hR : ∀ᵐ z ∂ R, GoodCut p z.1) : FieldCode p R := by
  classical
  set μ := R.map Prod.fst with hμdef
  have hμ : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable hR
  have back : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ, P I) → ∀ᵐ z ∂ R, P z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨κ, hκ, hae, read⟩ := code_kernel p hL R hR
  refine ⟨N79_1Field.Code, inferInstance, fun I => N79_1Field.decode I.window, κ, hκ, ?_, ?_, ?_⟩
  · filter_upwards [hae] with z h1
    exact ⟨(N79_1Field.measurable_decode _).aemeasurable, by rw [h1]; exact N79_1Field.map_decode _ _⟩
  · intro B hB
    exact hN R κ (hR.and hae) B hB
  · obtain ⟨θ, hθ, hθe⟩ := hA μ inferInstance (hμ.mono fun I h => h.1)
    obtain ⟨T0, hT0, h0⟩ := hGr μ inferInstance hμ false
    obtain ⟨T1, hT1, h1⟩ := hGr μ inferInstance hμ true
    set G : Set (((AnnularCut × ℝ) × N79_1Field.Code) × DirectedPair) :=
      {w | ((w.1.1.1, w.1.2), w.2.1) ∈ T0 ∧ ((w.1.1.1, w.1.2), w.2.2) ∈ T1} with hGdef
    have hbase : Measurable fun w : ((AnnularCut × ℝ) × N79_1Field.Code) × DirectedPair =>
        (w.1.1.1, w.1.2) :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)
    have hG : MeasurableSet G :=
      ((hbase.prodMk (measurable_fst.comp measurable_snd)) hT0).inter
        ((hbase.prodMk (measurable_snd.comp measurable_snd)) hT1)
    have hfib : ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ∀ A : DirectedPair, (((z, x), A) ∈ G ↔
        z.1.graphAt p (N79_1Field.decode z.1.window x) false A.1 ∧
          z.1.graphAt p (N79_1Field.decode z.1.window x) true A.2) ∧
        ∀ A' : DirectedPair, ((z, x), A) ∈ G → ((z, x), A') ∈ G → A = A' := by
      filter_upwards [read, back h0, back h1, hR] with z hr a0 a1 hz
      refine hr (P := fun h x => ∀ A : DirectedPair, (((z, x), A) ∈ G ↔
        z.1.graphAt p h false A.1 ∧ z.1.graphAt p h true A.2) ∧
        ∀ A' : DirectedPair, ((z, x), A) ∈ G → ((z, x), A') ∈ G → A = A') ?_
      filter_upwards [a0, a1, hU z.1 hz.1 hz.2.1] with h b0 b1 hu A
      have key : ∀ A : DirectedPair, ((z, N79_1Field.code z.1.window h), A) ∈ G ↔
          z.1.graphAt p h false A.1 ∧ z.1.graphAt p h true A.2 := fun A =>
        and_congr (b0 A.1) (b1 A.2)
      refine ⟨key A, fun A' g g' => ?_⟩
      have c := (key A).1 g
      have c' := (key A').1 g'
      exact Prod.ext (hu _ _ _ c.1 c'.1) (hu _ _ _ c.2 c'.2)
    have huniq : ∀ᵐ y ∂(R ⊗ₘ κ), ∀ A A', (y, A) ∈ G → (y, A') ∈ G → A = A' := by
      set U := {y : (AnnularCut × ℝ) × N79_1Field.Code | ∀ A A', (y, A) ∈ G → (y, A') ∈ G → A = A'}
        with hUdef
      have hUn : NullMeasurableSet U (R ⊗ₘ κ) := by
        have hbad : MeasurableSet {w : ((AnnularCut × ℝ) × N79_1Field.Code) × (DirectedPair × DirectedPair) |
            (w.1, w.2.1) ∈ G ∧ (w.1, w.2.2) ∈ G ∧ w.2.1 ≠ w.2.2} :=
          ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hG).inter
            (((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hG).inter
              (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
                (measurable_snd.comp measurable_snd)).compl)
        refine (N79_1Cross.nm_exists (R ⊗ₘ κ) hbad).compl.congr (Filter.Eventually.of_forall fun y => ?_)
        refine propext ⟨fun h A A' g g' => by_contra fun ne => h ⟨(A, A'), g, g', ne⟩,
          fun h ⟨q, g, g', ne⟩ => ne (h _ _ g g')⟩
      refine ae_compProd_of_nm hUn ?_
      filter_upwards [hfib] with z h
      filter_upwards [h] with x hx A A'
      exact (hx A).2 A'
    have hnm : NullMeasurableSet {y | ∃ A, (y, A) ∈ G ∧
        (y, A) ∈ {w : ((AnnularCut × ℝ) × N79_1Field.Code) × DirectedPair |
          CrossAt w.1.1.1 (fun t => θ (w.1.1.1, t)) w.2}} (R ⊗ₘ κ) := by
      refine N79_1Field.nm_exists_unique (R ⊗ₘ κ) hG huniq fun ν hν => ?_
      exact nm_crossAt (I := fun y : (AnnularCut × ℝ) × N79_1Field.Code => y.1.1)
        (measurable_fst.comp measurable_fst) hθ ν
    obtain ⟨T, hT, hTe⟩ := exists_fibre_version hnm
    refine ⟨T, hT, ?_⟩
    filter_upwards [hTe, hfib, back hθe] with z a b c
    filter_upwards [a, b] with x a b
    refine a.trans (exists_congr fun A => ?_)
    show (((z, x), A) ∈ G ∧ CrossAt z.1 (fun t => θ (z.1, t)) A) ↔ _
    rw [(b A).1, ← crossing_iff z.1 _ c A, and_assoc]

/-- **`growthMeasurable`** from the existence and the uniqueness of the lines and of the grown cut. -/
theorem growthMeasurable_of (p : PairParameters) (hp : p.good) (hN : Nested p) (hU : GraphUnique p) (hD : DrivenLines p) (hE : Exists79 p) :
    AnnularCut.growthMeasurable p := by
  have hFL : ∀ I : AnnularCut, I.marked → I.separated → IsFiniteMeasure (I.gaussian p) := fun I hI _ => by
    have := QLines.gaussian_prob p I hI
    infer_instance
  refine growth_measurable p hN hU hD (determined p) hE (cross_null p edgeAngle_borel hFL hE) fun R hR hgood => ?_
  have := hR
  exact fieldCodeAt p (N79_1Lwc.lawCode p) edgeAngle_borel (graphBorel_of p (rayExists p hp) (turnSpec p) (edgeBorel hp)) (growNullAt_good hp) hU R
    (hgood.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

end IGBlueprint.QMeas
