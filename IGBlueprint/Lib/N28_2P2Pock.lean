import IGBlueprint.Lib.N27_4FinWorld
import IGBlueprint.Lib.N28_2P2Con

/-!
# Node 28.2, piece P2: the pocket of the first line is independent of the past

`pocket_prod`: the field in the pocket of the first line is independent of this line. `indep_assoc`: independence of
three observations. `meas_chart_pair`: the inverse chart at the first contact is jointly measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P2

open InteractingSLE InteractingSLE.Restart IGBlueprint IGBlueprint.Lib.N27_4Fin
open IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N7_3Fin

/-- **The pair in the pocket of the first line is independent of this line.** -/
theorem pocket_prod {k m : ℝ} (hk : ordinary k) (hm : -2 < m) {e : Side} {w : Word}
    (hw : ∀ r, 0 ≤ r → w.cum e r = 0) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → Curve} {F : Ω → HField} (hC : Conditional P A (fun ω => (B ω, F ω)) (ReadsSecond k e w m))
    (hA : ∀ᵐ ω ∂P, A ω ∈ Clear e) (hB : ∀ᵐ ω ∂P, Good (B ω)) :
    AEMeasurable (fun ω => (markPath e (A ω, B ω), markField k e (A ω, F ω))) P ∧
      P.map (fun ω => (A ω, (markPath e (A ω, B ω), markField k e (A ω, F ω)))) =
        (P.map A).prod (paired k (Word.one e.opp 0 m)) := by
  obtain ⟨K, hG, hR⟩ := hC
  have hAm : AEMeasurable A P := hG.1
  have hBF : AEMeasurable (fun ω => (B ω, F ω)) P := hG.2.1
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_markField k e
  let T : Curve × (Curve × HField) → Curve × HField := fun x =>
    (markPath e (x.1, x.2.1), Φ (x.1, x.2.2))
  have hT : Measurable T :=
    ((measurable_obsBranch e 1).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hΦ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have heq : (fun ω => (markPath e (A ω, B ω), markField k e (A ω, F ω))) =ᵐ[P]
      fun ω => T (A ω, (B ω, F ω)) := by
    filter_upwards [hA] with ω h
    show _ = (markPath e (A ω, B ω), Φ (A ω, F ω))
    rw [hΦe _ h]
  have hTm : AEMeasurable (fun ω => T (A ω, (B ω, F ω))) P := hT.comp_aemeasurable (hAm.prodMk hBF)
  have hR' := ae_of_ae_map hAm hR
  have hBK : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (A ω), Good y.1 :=
    N8_1Fin.given_ae hG (p := fun x => Good x.2.1) hB
  have hpr : IsProbabilityMeasure (paired k (Word.one e.opp 0 m)) :=
    N4_5K.isProb_paired hk (N5_2.ready_of_legal (one_legal hm))
  have hfib : ∀ᵐ ω ∂P, (K (A ω)).map (fun y => T (A ω, y)) = paired k (Word.one e.opp 0 m) := by
    filter_upwards [hR', hBK, hA] with ω h1 h2 h3
    obtain ⟨p, hp, hs, -, hF⟩ := clear_pocket h3
    obtain ⟨v, hv, hP, -⟩ := h1.2.1 p hp hs
    have hp1 : AEMeasurable (Prod.fst : Curve × HField → Curve) (K (A ω)) := measurable_fst.aemeasurable
    have h4 : ∀ᵐ y ∂K (A ω), Pasted (A ω) y.1 e := ae_of_ae_map hp1 h1.1.2.1
    have h5 : ∀ᵐ y ∂K (A ω), T (A ω, y) = (p.branch y.1, p.inPocket k y.2) := by
      filter_upwards [h2, h4] with y a1 a2
      show (markPath e (A ω, y.1), Φ (A ω, y.2)) = _
      rw [hΦe _ h3, markField_eq hp hs hF, markPath_eq a1 hp hs hF a2]
    rw [Measure.map_congr h5, hP.2]
    subst hs
    exact read_one hk hm hw hv
  refine ⟨hTm.congr heq.symm, ?_⟩
  have heq' : (fun ω => (A ω, (markPath e (A ω, B ω), markField k e (A ω, F ω)))) =ᵐ[P]
      fun ω => (A ω, T (A ω, (B ω, F ω))) := by
    filter_upwards [heq] with ω h
    exact Prod.ext rfl h
  rw [Measure.map_congr heq']
  refine Measure.ext fun S hS => ?_
  let U : Curve × (Curve × HField) → Curve × (Curve × HField) := fun x => (x.1, T x)
  have hU : Measurable U := measurable_fst.prodMk hT
  have hUm : AEMeasurable (fun ω => U (A ω, (B ω, F ω))) P := hU.comp_aemeasurable (hAm.prodMk hBF)
  show P.map (fun ω => U (A ω, (B ω, F ω))) S = _
  rw [Measure.map_apply_of_aemeasurable hUm hS, Measure.prod_apply hS,
    lintegral_map' (measurable_measure_prodMk_left hS).aemeasurable hAm]
  have h7 := (N8_1Fin.given_lint hG (Λ := (U ⁻¹' S).indicator 1)
    ((measurable_one.indicator (hU hS)).comp_aemeasurable (hAm.prodMk hBF))).2.2
  have h8 : ∫⁻ ω, (U ⁻¹' S).indicator 1 (A ω, (B ω, F ω)) ∂P = P ((fun ω => U (A ω, (B ω, F ω))) ⁻¹' S) := by
    have hn : NullMeasurableSet ((fun ω => U (A ω, (B ω, F ω))) ⁻¹' S) P := hUm.nullMeasurableSet_preimage hS
    rw [← lintegral_indicator_one₀ hn]
    rfl
  rw [← h8, ← h7]
  refine lintegral_congr_ae (hfib.mono fun ω h => ?_)
  have hTA : Measurable fun y => T (A ω, y) := hT.comp measurable_prodMk_left
  have hSA : MeasurableSet (Prod.mk (A ω) ⁻¹' S) := measurable_prodMk_left hS
  show ∫⁻ y, (U ⁻¹' S).indicator 1 (A ω, y) ∂K (A ω) = paired k (Word.one e.opp 0 m) (Prod.mk (A ω) ⁻¹' S)
  rw [← h, Measure.map_apply hTA hSA, ← lintegral_indicator_one (hTA hSA)]
  rfl

/-- Independence of three observations. -/
theorem indep_assoc {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → X} {y : Ω → Y} {z : Ω → Z} (hx : AEMeasurable x P)
    (hy : AEMeasurable y P) (hz : AEMeasurable z P) (h1 : IndepFun x (fun ω => (y ω, z ω)) P)
    (h2 : IndepFun y z P) : IndepFun (fun ω => (x ω, y ω)) z P := by
  have := (Measure.isProbabilityMeasure_map_iff hx).2 (inferInstance : IsProbabilityMeasure P)
  have := (Measure.isProbabilityMeasure_map_iff hy).2 (inferInstance : IsProbabilityMeasure P)
  have := (Measure.isProbabilityMeasure_map_iff hz).2 (inferInstance : IsProbabilityMeasure P)
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map hx (hy.prodMk hz)).1 h1
  have h4 := (indepFun_iff_map_prod_eq_prod_map_map hy hz).1 h2
  have h5 : IndepFun x y P := h1.comp measurable_id measurable_fst
  have h6 := (indepFun_iff_map_prod_eq_prod_map_map hx hy).1 h5
  refine (indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy) hz).2 ?_
  have h7 : (fun ω => ((x ω, y ω), z ω)) = MeasurableEquiv.prodAssoc.symm ∘ fun ω => (x ω, (y ω, z ω)) := rfl
  rw [h7, ← AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable
    (hx.prodMk (hy.prodMk hz)), h3, h4, h6]
  exact ((measurePreserving_prodAssoc (P.map x) (P.map y) (P.map z)).symm _).map_eq

/-- The inverse chart is jointly measurable. -/
theorem meas_chart_pair {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C] {d : PairData Ω} (hd : d.IsMeasGood)
    {p : C → ℂ} (hp : Measurable p) (hpH : ∀ c, p c ∈ QuantumZipper.H) :
    Measurable fun q : Ω × C => (d.chart q.1).2.1 (p q.2) := by
  obtain ⟨hdom, hfwd, -⟩ := hd.chart_measurability
  have h1 : Measurable (Function.uncurry fun (i : QuantumZipper.H) (ω : Ω) => (d.chart ω).2.1 (i : ℂ)) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun i => ?_
    · exact ((hd.isConformal_chart ω).1.continuousOn).comp_continuous continuous_subtype_val fun i => i.2
    · exact Sec7.Lemma72B.measurable_inv_apply hd.isConformal_chart hdom hfwd i.2
  have h2 : Measurable fun q : Ω × C => ((⟨p q.2, hpH q.2⟩ : QuantumZipper.H), q.1) :=
    ((hp.comp measurable_snd).subtype_mk).prodMk measurable_fst
  exact h1.comp h2

end IGBlueprint.Lib.N28_2P2
