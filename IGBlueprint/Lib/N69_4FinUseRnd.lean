import IGBlueprint.Lib.N69_4FinUseFix
import IGBlueprint.Lib.N69_4FinUseMea
import IGBlueprint.Lib.N69_1FinPar

/-!
# Gap by gap: the programs in one gap with random data

**`gapB_rnd`**: `GapB` for random data, a random chart and a field with the conditional law of the data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (dual_flowing Open42_2 tipSteps tipSteps_valid)
open IGBlueprint.Lib.N47_3Fin (planOf crd planOf_complete after)
open IGBlueprint.Lib.N47_4Fin (angs)
open IGBlueprint.Lib.N69_1Fin (Chart Pool pool_valid plan_abs countable_pool trace_iff meas_fresh able_of)
open IGBlueprint.Lib.N69_3Fin (PerA RdmL Charts planR planR_valid planR_angles after_planR enc dec dec_enc per_congr tip_agree run_rt after_nil result_plan)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint

variable {K : ℝ} {b : Steps} {D : HitBook} {F : SphereMap} {G : HField} {q : HitProgram}

/-- The data of the returned word. -/
def tip (K : ℝ) (b : Steps) : Steps := tipSteps (dual K) (b.word (dual K) 0 0) 0

/-- **The program is the result of its plan, and it ends at the pole.** -/
theorem run_facts (hK : 4 < K) (hF : Chart F) (hq : q ∈ Pool) (hP : Path (dual K) (tip K b) (planOf q D F) G) :
    runB D K F b q G = Outward.result (dual K) (tip K b) (planOf q D F) G ∧ (runB D K F b q G).state.done = true ∧ (wayB D K F b q G).Simple ∧
      (wayB D K F b q G).start = pt 0 ∧ (wayB D K F b q G).finish = pole := by
  have hk := dual_flowing hK
  have hv := pool_valid (D := D) (hF.cont.mono subset_closure) hq
  have e1 : runB D K F b q G = Outward.result (dual K) (tip K b) (planOf q D F) G := result_plan (b := b) (q := q) (D := D) hF.cont hP
  have he := ended_bound hk hv.2.2 hP
  have e2 := result_eq hk hv.2.2 hP
  set N := bound (tip K b) (planOf q D F)
  have hst := hP.st N
  have hdn : (Outward.atStage (dual K) (tip K b) (planOf q D F) G N).state.done = true := he.elim id fun h => by
    have h4 := planOf_complete (p := q) (D := D) (F := F) hq.2 []
    rw [after_nil] at h4
    exact complete_done h4 _ h
  have hfin := hst.dead hdn
  refine ⟨e1, ?_⟩
  unfold wayB
  rw [e1, e2]
  exact ⟨hdn, hst.tame.simple ⟨pt 0, hst.tame.start ▸ N7_3Fin.start_mem _, pole, hfin ▸ N7_3Fin.finish_mem _, OnePoint.coe_ne_infty _⟩, hst.tame.start, hfin⟩

section Events

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}

theorem comp2O {G : Curve × Sph → ℝ≥0∞} (hG : Measurable G) {X : Ω → Curve} {z : Ω → Sph} (hX : AEMeasurable X ρ) (hz : AEMeasurable z ρ) :
    AEMeasurable (fun ω => G (X ω, z ω)) ρ :=
  have h : AEMeasurable (fun ω => (X ω, z ω)) ρ := hX.prodMk hz
  hG.comp_aemeasurable h

theorem mdistO {X : Ω → Curve} {z : Ω → Sph} (hX : AEMeasurable X ρ) (hz : AEMeasurable z ρ) : AEMeasurable (fun ω => infEDist (z ω) (X ω).trace) ρ :=
  comp2O (G := fun x => infEDist x.2 x.1.trace) N77_3Fin.Sup.trace_meas hX hz

theorem mrunO (t : ℝ) {X : Ω → Curve} (hX : AEMeasurable X ρ) : AEMeasurable (fun ω => (X ω).run t) ρ := (N1_1.measurable_run t).comp_aemeasurable hX

/-- The event that one curve lies on another. -/
theorem subO {X Z : Ω → Curve} (hX : AEMeasurable X ρ) (hZ : AEMeasurable Z ρ) : NullMeasurableSet {ω | (X ω).trace ⊆ (Z ω).trace} ρ := by
  have e : {ω | (X ω).trace ⊆ (Z ω).trace} = ⋂ r : ℚ, {ω | infEDist ((X ω).run (min 1 (max 0 (r : ℝ)))) (Z ω).trace = 0} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, ← mem_closure_iff_infEDist_zero, (N9_8.isClosed_trace _).closure_eq]
    exact trace_iff (N9_8.isClosed_trace _)
  rw [e]
  exact NullMeasurableSet.iInter fun r => nullMeasurableSet_eq_fun (mdistO hZ (mrunO _ hX)) aemeasurable_const

/-- The event that a curve lies in a closed set. -/
theorem inO {X : Ω → Curve} (hX : AEMeasurable X ρ) {A : Set Sph} (hA : IsClosed A) : NullMeasurableSet {ω | (X ω).trace ⊆ A} ρ := by
  have e : {ω | (X ω).trace ⊆ A} = ⋂ r : ℚ, {ω | (X ω).run (min 1 (max 0 (r : ℝ))) ∈ A} := by
    ext ω; simp only [mem_iInter, mem_ofPred_eq]; exact trace_iff hA
  rw [e]
  exact NullMeasurableSet.iInter fun r => (mrunO _ hX).nullMeasurableSet_preimage hA.measurableSet

/-- The event that countably many curves, each on its own event, are dense in another. -/
theorem denseO {ι : Type} [Countable ι] {X : Ω → Curve} {Z : ι → Ω → Curve} (hX : AEMeasurable X ρ) (hZ : ∀ i, AEMeasurable (Z i) ρ) {S : ι → Set Ω}
    (hS : ∀ i, NullMeasurableSet (S i) ρ) : NullMeasurableSet {ω | (X ω).trace ⊆ closure (⋃ i, if ω ∈ S i then (Z i ω).trace else ∅)} ρ := by
  have e : {ω | (X ω).trace ⊆ closure (⋃ i, if ω ∈ S i then (Z i ω).trace else ∅)} =
      ⋂ r : ℚ, {ω | (⨅ i, if ω ∈ S i then infEDist ((X ω).run (min 1 (max 0 (r : ℝ)))) (Z i ω).trace else ⊤) = 0} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    rw [trace_iff isClosed_closure]
    refine forall_congr' fun r => ?_
    rw [mem_closure_iff_infEDist_zero, infEDist_iUnion]
    refine iff_of_eq (congrArg (· = 0) (iInf_congr fun i => ?_))
    split_ifs
    exacts [rfl, infEDist_empty]
  rw [e]
  refine NullMeasurableSet.iInter fun r => nullMeasurableSet_eq_fun (AEMeasurable.iInf fun i => ?_) aemeasurable_const
  have hm := mdistO (hZ i) (mrunO (min 1 (max 0 (r : ℝ))) hX)
  refine ((hm.indicator₀ (hS i)).add ((aemeasurable_const (b := (⊤ : ℝ≥0∞))).indicator₀ (hS i).compl)).congr (Eventually.of_forall fun ω => ?_)
  by_cases h : ω ∈ S i <;> simp [h, indicator]

end Events

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure HField} [IsFiniteMeasure P] {old : HField → X}
  {κ : X → Measure HField} {B : HField → Steps} {f : HField → HField} {y : HField → Y} {Fr : Y → SphereMap}

/-- The random data for the returned word. -/
theorem rdm_tip (hK : 4 < K) (h : RdmL P (dual K) old κ B f (fun g => [enc (y g)])) : RdmL P (dual K) old κ (fun g => tip K (B g)) f (fun g => [enc (y g)]) := by
  have hw : ∀ b : Steps, b.valid → (tip K b).word (dual K) 0 0 = b.word (dual K) 0 0 ∧ (tip K b).law = b.law := fun b hb => by
    obtain ⟨S, hS, e⟩ := tip_agree hK hb
    exact ⟨N63_6Fin.word_congr_ae (tipSteps_valid _ _) hb hS e _, N47_2Fin.law_congr (tipSteps_valid _ _) hb hS e⟩
  refine ⟨⟨h.given, Eventually.of_forall fun g => tipSteps_valid _ _, h.word.congr (h.valid.mono fun g e => ((hw _ e).1).symm), h.fld, ?_, ?_⟩, h.log, h.slog⟩
  · exact h.same.mono fun g e => e.mono fun g' e' => by rw [e']
  · filter_upwards [h.valid, h.law] with g e1 e2
    exact ⟨e2.1, e2.2.trans (hw _ e1).2.symm⟩

/-- The programs whose first test is inside a random chart. -/
theorem frs_set (hF : Charts Fr) (q : HitProgram) : ∃ S : Set Y, MeasurableSet S ∧ ∀ y, Chart (Fr y) → (y ∈ S ↔ q ∈ Frs D (Fr y)) := by
  by_cases h0 : q ∈ HitProgram.dictionary D
  swap
  · exact ⟨∅, MeasurableSet.empty, fun y _ => ⟨fun h => h.elim, fun h => h0 h.1⟩⟩
  match ht : q.tests with
  | [] => exact ⟨univ, MeasurableSet.univ, fun y _ => ⟨fun _ => ⟨h0, fun i l h => by rw [ht] at h; cases h⟩, fun _ => mem_univ _⟩⟩
  | i::l =>
    obtain ⟨S, hS, h3⟩ := meas_fresh hF (N47_4Fin.isClosed_test D i.2).isCompact
    refine ⟨S, hS, fun y hy => (h3 y hy).trans ⟨fun h => ⟨h0, fun i' l' h' => ?_⟩, fun h => h.2 i l ht⟩⟩
    rw [ht] at h'; cases h'; exact h

/-- The union over the reached programs. -/
def Uni (D : HitBook) (K : ℝ) (F : SphereMap) (b : Steps) (G : HField) : Set Sph :=
  ⋃ q ∈ Frs D F, ⋃ (_ : RchF D (F ∘ (wayB D K F b q G).run) 1 0 q.tests), (wayB D K F b q G).trace

/-- What is not a property of the single programs. -/
def Rest (D : HitBook) (K : ℝ) (F : SphereMap) (b : Steps) (G : HField) : Prop :=
  (∀ q ∈ Pool, (wayB D K F b q G).trace ⊆ (chdB K b G).trace) ∧ (chdB K b G).trace ⊆ closure half ∧ (chdB K b G).trace ⊆ closure (Uni D K F b G)

/-- **The rest is a null-measurable event.** -/
theorem rest_null (hF : Charts Fr) (hFc : ∀ y, Continuous (Fr y)) (hFm : ∀ z, Measurable fun y => Fr y z) (hy : AEMeasurable y P)
    (hC : ∀ᵐ g ∂P, Chart (Fr (y g))) (mW : ∀ q ∈ Pool, AEMeasurable (fun g => wayB D K (Fr (y g)) (B g) q (f g)) P)
    (mC : AEMeasurable (fun g => chdB K (B g) (f g)) P) : NullMeasurableSet {g | Rest D K (Fr (y g)) (B g) (f g)} P := by
  have : Countable Pool := countable_pool.to_subtype
  choose S hS hS' using fun q => frs_set (D := D) hF q
  set T : Pool → Set HField := fun q => {g | y g ∈ S q ∧ RchF D (Fr (y g) ∘ (wayB D K (Fr (y g)) (B g) q (f g)).run) 1 0 q.1.tests} with hT
  have mT : ∀ q, NullMeasurableSet (T q) P := fun q => by
    refine (hy.nullMeasurableSet_preimage (hS q)).inter ?_
    have hj : Measurable (Function.uncurry fun (z : Sph) (y : Y) => Fr y z) := measurable_uncurry_of_continuous_of_measurable (fun y => hFc y) hFm
    have m1 := meas_rch (Ω := Y × Curve) (Γ := fun p t => Fr p.1 (p.2.run t)) (D := D)
      (fun t => hj.comp (((N1_1.measurable_run t).comp measurable_snd).prodMk measurable_fst)) (fun p => (hFc _).comp (N60_4Fin.run_cont _)) 1 q.1.tests
      (a := fun _ => 0) measurable_const
    exact (hy.prodMk (mW q q.2)).nullMeasurableSet_preimage m1
  have hAe : ∀ g, Chart (Fr (y g)) → (⋃ q : Pool, if g ∈ T q then (wayB D K (Fr (y g)) (B g) q (f g)).trace else ∅) =
      Uni D K (Fr (y g)) (B g) (f g) := fun g hg => by
    ext z
    unfold Uni
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q, hz⟩
      by_cases h : g ∈ T q
      · rw [ite_eq_left h] at hz; exact ⟨q, (hS' q _ hg).1 h.1, h.2, hz⟩
      · rw [ite_eq_right h] at hz; exact hz.elim
    · rintro ⟨q, hq, hr, hz⟩
      set q' : Pool := ⟨q, hq.1.1, hq.1.2.1⟩ with eq'
      have h1 : g ∈ T q' := ⟨(hS' q' _ hg).2 hq, hr⟩
      refine ⟨q', ?_⟩
      rw [ite_eq_left h1]; exact hz
  have n1 : NullMeasurableSet {g | ∀ q : Pool, (wayB D K (Fr (y g)) (B g) q (f g)).trace ⊆ (chdB K (B g) (f g)).trace} P := by
    rw [setOf_forall]; exact NullMeasurableSet.iInter fun q : Pool => subO (mW q q.2) mC
  have n2 : NullMeasurableSet {g | (chdB K (B g) (f g)).trace ⊆ closure half} P := inO mC isClosed_closure
  have n3 := denseO (S := T) mC (fun q : Pool => mW q q.2) mT
  have n4 : NullMeasurableSet {g | (chdB K (B g) (f g)).trace ⊆ closure (Uni D K (Fr (y g)) (B g) (f g))} P := by
    refine n3.congr (hC.mono fun g hg => propext ?_)
    have h0 := hAe g hg
    constructor
    · intro h
      change _ ⊆ closure _ at h
      have h1 : (chdB K (B g) (f g)).trace ⊆ closure (⋃ q : Pool, if g ∈ T q then (wayB D K (Fr (y g)) (B g) q (f g)).trace else ∅) := by convert h
      rw [h0] at h1; exact h1
    · intro h
      have h : (chdB K (B g) (f g)).trace ⊆ closure (Uni D K (Fr (y g)) (B g) (f g)) := h
      rw [← h0] at h
      change _ ⊆ closure _
      convert h
  have e : {g | Rest D K (Fr (y g)) (B g) (f g)} = {g | ∀ q : Pool, (wayB D K (Fr (y g)) (B g) q (f g)).trace ⊆ (chdB K (B g) (f g)).trace} ∩
      ({g | (chdB K (B g) (f g)).trace ⊆ closure half} ∩ {g | (chdB K (B g) (f g)).trace ⊆ closure (Uni D K (Fr (y g)) (B g) (f g))}) := by
    ext g
    exact ⟨fun h => ⟨fun q => h.1 q q.2, h.2.1, h.2.2⟩, fun h => ⟨fun q hq => h.1 ⟨q, hq⟩, h.2.1, h.2.2⟩⟩
  rw [e]
  exact n1.inter (n2.inter n4)

/-- **`GapB` for random data.** -/
theorem gapB_rnd (h42 : Open42_2) (hK : 4 < K) (hF : Charts Fr) (hFc : ∀ y, Continuous (Fr y)) (hFm : ∀ z, Measurable fun y => Fr y z) (hy : AEMeasurable y P)
    (h : RdmL P (dual K) old κ B f (fun g => [enc (y g)])) (hC : ∀ᵐ g ∂P, Chart (Fr (y g))) (hp : ∀ᵐ g ∂P, PerA (dual K) (B g))
    (hφ : ∀ᵐ g ∂P, ∃ φ ∈ angs, ((((B g).innerWord K).outerSteps K).word (dual K) 0 φ).ready) : ∀ᵐ g ∂P, GapB D K (Fr (y g)) (B g) (f g) := by
  have hk := dual_flowing hK
  have h' := rdm_tip hK h
  have hp' : ∀ᵐ g ∂P, PerA (dual K) (tip K (B g)) := by
    filter_upwards [h.valid, hp] with g e1 e2
    obtain ⟨S, hS, e⟩ := tip_agree hK e1
    exact per_congr (tipSteps_valid _ _) (S := hS.toFinset) (fun y hy => e y (by simpa using hy)) e2
  have hper : ∀ q ∈ Pool, ∀ᵐ g ∂P, (tip K (B g)).permits (dual K) (planR q D Fr) := fun q hq =>
    hp'.mono fun g e => e _ (planR_angles (able_of hq))
  have a1 : ∀ᵐ g ∂P, ∀ q ∈ Pool, Path (dual K) (tip K (B g)) (planOf q D (Fr (y g))) (f g) := by
    refine (ae_ball_iff countable_pool).2 fun q hq => ?_
    filter_upwards [h'.path hk (planR_valid (D := D) hF (able_of hq)) (hper q hq)] with g e
    rwa [after_planR] at e
  have a2 : ∀ᵐ g ∂P, ∀ q ∈ Pool, runB D K (Fr (y g)) (B g) q (f g) = Outward.result (dual K) (tip K (B g)) (planOf q D (Fr (y g))) (f g) ∧
      (runB D K (Fr (y g)) (B g) q (f g)).state.done = true ∧ (wayB D K (Fr (y g)) (B g) q (f g)).Simple ∧
      (wayB D K (Fr (y g)) (B g) q (f g)).start = pt 0 ∧ (wayB D K (Fr (y g)) (B g) q (f g)).finish = pole := by
    filter_upwards [a1, hC] with g e1 e2 q hq using run_facts hK e2 hq (e1 q hq)
  have mW : ∀ q ∈ Pool, AEMeasurable (fun g => wayB D K (Fr (y g)) (B g) q (f g)) P := fun q hq => by
    refine (h'.walk hk (planR_valid (D := D) hF (able_of hq)) (hper q hq)).congr ?_
    filter_upwards [a2] with g e
    unfold wayB
    rw [after_planR, (e q hq).1]
  have mC : AEMeasurable (fun g => chdB K (B g) (f g)) P :=
    (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp_aemeasurable (h.toRdm.chord hK)
  have hN : NullMeasurableSet {g | Rest D K (Fr (y g)) (B g) (f g)} P := rest_null hF hFc hFm hy hC mW mC
  have key := N36_2Fin.of_cond h.given hN (C := fun _ => True) (by
    filter_upwards [h.valid, h.same, h.law, hp, hφ, h.slog, hC] with g b1 b2 b3 b4 ⟨φ, b5, b6⟩ b7 b8 _
    have h2 := gapB_ae (D := D) h42 hK b1 b4 b5 b6 b8
    rw [← b3.2] at h2
    filter_upwards [b2, b7, ae_of_ae_map b3.1 h2] with g' c1 c2 c3
    have c4 : y g' = y g := by
      have := congrArg (dec Y) (List.cons.inj c2).1
      rwa [dec_enc, dec_enc] at this
    show Rest D K (Fr (y g')) (B g') (f g')
    rw [c1, c4]
    exact ⟨c3.chord, c3.half, c3.dense⟩)
  filter_upwards [key, a2, a1] with g d1 d2 d3
  obtain ⟨e1, e2, e3⟩ := d1 trivial
  exact ⟨fun q hq => (d2 q hq).2.1, fun q hq => (d2 q hq).2.2.1, fun q hq => (d2 q hq).2.2.2.1, fun q hq => (d2 q hq).2.2.2.2, e1, e2, e3, d3⟩

end IGBlueprint.Lib.N69_4Use
