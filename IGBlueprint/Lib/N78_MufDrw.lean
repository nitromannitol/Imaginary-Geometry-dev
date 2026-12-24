import IGBlueprint.Lib.N78_MufJoi
import IGBlueprint.Lib.N78_MokJon
import IGBlueprint.Lib.N78_MtoFin

/-!
# Node 78.1: the draw of `cross_exists` from the free pieces

`draw_of_pieces`: if on success the moving crossing, given the data and the held crossing, has free pieces (`Pieces`), then the prefix with its conditional
law, joined with a fresh line of the terminal word, is a `FlowPart`. `JoinStep` (a law with independent pieces exists) is the only other input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mok (full Joined JoinStep)

attribute [-instance] IGBlueprint.curveTopology

/-- A disintegration read on the pair. -/
theorem given_pair {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {M : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hF : Measurable F) (hG : Measurable G) (h : Given M F G K) : Given (M.map fun x => (F x, G x)) Prod.fst Prod.snd K := by
  have e : (M.map fun x => (F x, G x)).map Prod.fst = M.map F := by rw [Measure.map_map measurable_fst (hF.prodMk hG)]; rfl
  refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, e ▸ h.2.2.1, e ▸ h.2.2.2.1, fun A B hA hB => ?_⟩
  have hKB : AEMeasurable (fun a => K a B) (M.map F) := (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
  refine (Measure.map_apply (hF.prodMk hG) ((measurable_fst hA).inter (measurable_snd hB))).trans ?_
  refine (h.2.2.2.2 A B hA hB).trans ?_
  have a1 : ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂M = ∫⁻ a in A, K a B ∂M.map F := by
    rw [Measure.restrict_map hF hA, lintegral_map' _ hF.aemeasurable]
    rw [← Measure.restrict_map hF hA]; exact hKB.restrict
  have a2 : ∫⁻ z in Prod.fst ⁻¹' A, K z.1 B ∂M.map (fun x => (F x, G x)) = ∫⁻ a in A, K a B ∂M.map F := by
    rw [← e, Measure.restrict_map measurable_fst hA, lintegral_map' _ measurable_fst.aemeasurable]
    rw [← Measure.restrict_map measurable_fst hA, e]; exact hKB.restrict
  rw [a1, a2]

theorem measurable_cxW (j : Bool) : Measurable (cxW j) := measurable_trial_data.prodMk ((measurable_pr j).comp measurable_trial_crossing)

theorem measurable_cxC (j : Bool) : Measurable (cxC j) := (measurable_pr (!j)).comp measurable_trial_crossing

/-- A kernel followed by a jointly measurable map. -/
def pushK {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (κ : Kernel X Y) [IsMarkovKernel κ] {f : X × Y → Z} (hf : Measurable f) :
    Kernel X Z :=
  ⟨fun w => (κ w).map fun B => f (w, B), by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : ∀ w, ((κ w).map fun B => f (w, B)) s = κ w (Prod.mk w ⁻¹' (f ⁻¹' s)) := fun w =>
      Measure.map_apply (hf.comp measurable_prodMk_left) hs
    simp only [h1]
    exact Kernel.measurable_kernel_prodMk_left (hf hs)⟩

theorem pushK_markov {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (κ : Kernel X Y) [IsMarkovKernel κ] {f : X × Y → Z}
    (hf : Measurable f) : IsMarkovKernel (pushK κ hf) :=
  ⟨fun w => (Measure.isProbabilityMeasure_map_iff (μ := κ w) (hf.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩

theorem pushK_law {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (ρ : Measure X) [IsFiniteMeasure ρ] (κ : Kernel X Y)
    [IsMarkovKernel κ] {f : X × Y → Z} (hf : Measurable f) : (ρ ⊗ₘ κ).map (fun z => (z.1, f z)) = ρ ⊗ₘ pushK κ hf := by
  have := pushK_markov κ hf
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (measurable_fst.prodMk hf) (hA.prod hB), Measure.compProd_apply_prod hA hB,
    Measure.compProd_apply ((measurable_fst.prodMk hf) (hA.prod hB)), ← lintegral_indicator hA]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ A
  · rw [indicator_of_mem hw]
    refine Eq.trans ?_ (Measure.map_apply (μ := κ w) (hf.comp measurable_prodMk_left) hB).symm
    congr 1
    ext c; simp [hw]
  · rw [indicator_of_notMem hw]
    have : Prod.mk w ⁻¹' ((fun z => (z.1, f z)) ⁻¹' A ×ˢ B) = ∅ := by ext c; simp [hw]
    rw [this, measure_empty]

/-- The conditional law of a function of the condition and the variable. -/
theorem cond_push {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {σ : Measure Ω}
    [IsFiniteMeasure σ] {W : Ω → X} {C Q : Ω → Y} (hW : Measurable W) (hC : Measurable C) (hQ : AEMeasurable Q σ) {f : X × Y → Y} (hf : Measurable f)
    (hQf : Q =ᵐ[σ] fun x => f (W x, C x)) {K : X → Measure Y} (hK : Given σ W C K) :
    ∀ᵐ w ∂σ.map W, condDistrib Q W σ w = (K w).map fun B => f (w, B) := by
  obtain ⟨κ, hκ, hκK, hR⟩ := Root782.eq_compProd (given_pair hW hC hK)
  have e : (σ.map fun x => (W x, C x)).map Prod.fst = σ.map W := by rw [Measure.map_map measurable_fst (hW.prodMk hC)]; rfl
  rw [e] at hκK hR
  have := pushK_markov κ hf
  have key : σ.map (fun x => (W x, Q x)) = σ.map W ⊗ₘ pushK κ hf := by
    rw [← pushK_law, ← hR, Measure.map_map (measurable_fst.prodMk hf) (hW.prodMk hC)]
    exact Measure.map_congr (hQf.mono fun x hx => Prod.ext rfl hx)
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hW.aemeasurable hQ key, hκK] with w h1 h2
  rw [h1, ← h2]; rfl

/-- `B` up to a measurable point. -/
theorem measurable_upto_of {X : Type} [MeasurableSpace X] {t : X → Sph} (ht : Measurable t) :
    Measurable fun z : X × Curve => z.2.through {t z.1} := by
  have h : Measurable fun z : X × Curve => ((z.2, t z.1) : Curve × Sph) := measurable_snd.prodMk (ht.comp measurable_fst)
  have h1 : Measurable fun z : X × Curve => z.2.firstTime {t z.1} := by
    have := N14_1.measurable_firstTime_point.comp h
    simpa only [Function.comp_def] using this
  have h2 : Measurable fun z : X × Curve => ((z.2, (0 : ℝ), z.2.firstTime {t z.1}) : Curve × ℝ × ℝ) :=
    measurable_snd.prodMk (measurable_const.prodMk h1)
  have h3 := CurveMeas.measurable_part.comp h2
  simpa only [Function.comp_def, Curve.through] using h3

theorem pref_read {p : PairParameters} {j : Bool} {σ : Measure OuterTrial} {t : AnnularCut × Curve → Sph}
    (h : ∀ᵐ w ∂σ.map (cxW j), (cxTerm p j w).1 = t w) : cxPref p j =ᵐ[σ] fun x => (cxC j x).through {t (cxW j x)} := by
  filter_upwards [ae_of_ae_map (measurable_cxW j).aemeasurable h] with x hx
  unfold cxPref
  rw [hx]

/-- The conditional law of the prefix is the prefix of the conditional law. -/
theorem pre_law {p : PairParameters} {j : Bool} {σ : Measure OuterTrial} [IsFiniteMeasure σ]
    (hT : AEMeasurable (fun w => (cxTerm p j w).1) (σ.map (cxW j))) (hS : AEMeasurable (cxPref p j) σ) {K : AnnularCut × Curve → Measure Curve}
    (hK : Given σ (cxW j) (cxC j) K) :
    ∀ᵐ w ∂σ.map (cxW j), cxPre p j σ w = (K w).map fun B => B.through {(cxTerm p j w).1} := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  obtain ⟨t, htm, hte⟩ : ∃ t : AnnularCut × Curve → Sph, Measurable t ∧ ∀ᵐ w ∂σ.map (cxW j), (cxTerm p j w).1 = t w :=
    ⟨hT.mk _, hT.measurable_mk, hT.ae_eq_mk⟩
  have hfm := measurable_upto_of htm
  have hq := pref_read (p := p) hte
  have h := cond_push (f := fun z : (AnnularCut × Curve) × Curve => z.2.through {t z.1}) (measurable_cxW j) (measurable_cxC j) hS hfm hq hK
  filter_upwards [h, hte] with w h1 h3
  rw [h3]
  exact h1

/-- The draw is measurable. -/
theorem draw_measurable {p : PairParameters} {j : Bool} {σ : Measure OuterTrial} [IsFiniteMeasure σ]
    (hF : AEMeasurable (fun w => (cxTerm p j w).2) (σ.map (cxW j))) (hP : ∀ᵐ w ∂σ.map (cxW j), IsProbabilityMeasure (cxTerm p j w).2) :
    AEMeasurable (cxDraw p j σ) (σ.map (cxW j)) := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  set F := hF.mk _ with hFd
  have hFm : Measurable F := hF.measurable_mk
  let η : Kernel (AnnularCut × Curve) Curve := ⟨fun w => if F w univ = 1 then F w else Measure.dirac (Curve.const pole),
    Measurable.ite (((Measure.measurable_coe MeasurableSet.univ).comp hFm) (measurableSet_singleton 1)) hFm measurable_const⟩
  have hη : IsMarkovKernel η := ⟨fun w => ⟨by
    change (if F w univ = 1 then F w else Measure.dirac (Curve.const pole)) univ = 1
    split_ifs with h
    · exact h
    · exact measure_univ⟩⟩
  have hpm : IsMarkovKernel (cxPre p j σ) := by unfold cxPre; infer_instance
  refine ((((cxPre p j σ) ×ₖ η).map fun z => z.1.join z.2).measurable.aemeasurable).congr ?_
  filter_upwards [hF.ae_eq_mk, hP] with w h1 h2
  rw [Kernel.map_apply _ CurveMeas.measurable_join, Kernel.prod_apply]
  have : η w = (cxTerm p j w).2 := by
    change (if F w univ = 1 then F w else Measure.dirac (Curve.const pole)) = _
    rw [hFd, ← h1, ite_eq_left h2.measure_univ]
  rw [this]; rfl

/-- **The draw from the free pieces.** -/
theorem draw_of_pieces {p : PairParameters} (hp : p.good) (hJ : JoinStep) {j : Bool} {σ : Measure OuterTrial} [IsFiniteMeasure σ]
    (hH : CxHeldOK p j σ) (hT : CxTermOK p j σ) (hS : CxSplitOK p j σ) {K : AnnularCut × Curve → Measure Curve}
    (hK : Given σ (cxW j) (cxC j) K) (hL : ∀ᵐ w ∂σ.map (cxW j), Pieces p w (!j) (K w)) :
    AEMeasurable (cxDraw p j σ) (σ.map (cxW j)) ∧ ∀ᵐ w ∂σ.map (cxW j), (∀ᵐ b ∂cxPre p j σ w, b.finish = (cxTerm p j w).1) ∧
      IsProbabilityMeasure (cxDraw p j σ w) ∧ FlowPart w.1 p w.2 (!j) (cxDraw p j σ w) := by
  obtain ⟨hT1, hT2, hT3⟩ := hT
  refine ⟨draw_measurable hT2 (hT3.mono fun w h => h.2.1), ?_⟩
  filter_upwards [hH, hT3, pre_law hT1 hS.1 hK, hL, hK.2.2.2.1] with w a1 a2 a3 a4 a5
  obtain ⟨⟨D, hD, e, ht1, v, hv, ht2⟩, hprob, -⟩ := a2
  have hI := a1.1.1
  have hs := a1.1.2.1
  have hz : ∀ B, w.1.ordered (if (!j) then (w.2, B) else (B, w.2)) → B.Simple ∧ D.enter ∈ B.trace ∧ B.finish ≠ D.enter ∧ B.start = w.1.start (!j) :=
    fun B o => at_entrance hI hs o hD e
  obtain ⟨ν, hν, hj⟩ := hJ p hp j w a1.1
  have hfl := N78_Mok.fieldStep p hp j w a1.1 ν hν hj
  have hPν : Pieces p w (!j) ν := ⟨hj.2.2.2.2, fun D hD => (hj.1 D hD).2, hj.2.1⟩
  obtain ⟨-, -, ⟨D₀, hD₀, e₀, w₀, hw₀, -, hG⟩, -, hord⟩ := hj
  have hheld : HeldPath w.1 w.2 (!j) := hord.exists
  have hen : D₀.enter = D.enter := by
    obtain ⟨X, o⟩ := hheld
    exact (N78_Mto.last_same hI o hD₀ hD e₀ e).2
  rw [hen, terminal_law p hp w.1 hI w.2 (!j) hheld D₀ D hD₀ hD e₀ e w₀ v hw₀ hv, ← ht2] at hG
  have h0 : (∀ᵐ B ∂ν, B.start = D.enter) ∨ ∀ᵐ B ∂ν, B.start ≠ D.enter := by
    by_cases c : w.1.start (!j) = D.enter
    · exact Or.inl (hord.mono fun B o => (hz B o).2.2.2.trans c)
    · exact Or.inr (hord.mono fun B o k => c ((hz B o).2.2.2.symm.trans k))
  have hcut := cut_law (hord.mono fun B o => ⟨(hz B o).1, (hz B o).2.1, (hz B o).2.2.1⟩) h0 hG
  have hdraw : cxDraw p j σ w = ν := by
    rw [hcut, past_law hI hs hPν a4 hD e]
    unfold cxDraw
    rw [a3, ht1]
  refine ⟨?_, hdraw ▸ hν, hdraw ▸ hfl⟩
  rw [a3, ht1]
  refine (ae_map_iff (N79_1Rul.measurable_upto _).aemeasurable ?_).2 (a4.1.mono fun B o => ?_)
  · exact N1_1.measurable_finish (measurableSet_singleton _)
  · show (B.part 0 _).finish = _
    rw [N1_1J.part_finish]
    exact Piece.run_ft (hz B o).2.1

end IGBlueprint.Lib.N78_Muf
