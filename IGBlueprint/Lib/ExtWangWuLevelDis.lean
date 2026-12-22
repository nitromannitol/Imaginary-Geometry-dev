import IGBlueprint.Lib.ExtWangWuLevelFour
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N14_4Fiber
import IGBlueprint.Lib.N14_1PocketFieldLaw
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.S04Path

/-! # Conditional law of a line read in the pockets of another

If a curve `y` is pasted along `c` with every branch a fixed graph of the field in the pocket, then
given `c` the branches are independent chordal curves. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint

theorem iIndep_transfer {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Ω → X} (hF : AEMeasurable F Q) {n : ℕ}
    {Z : Fin n → X → Y} (hZ : ∀ i, AEMeasurable (Z i) (Q.map F)) :
    iIndepFun Z (Q.map F) ↔ iIndepFun (fun i => Z i ∘ F) Q := by
  have : IsProbabilityMeasure (Q.map F) := inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map hZ,
    iIndepFun_iff_map_fun_eq_pi_map fun i => (hZ i).comp_aemeasurable hF,
    AEMeasurable.map_map_of_aemeasurable (aemeasurable_pi_iff.2 hZ) hF]
  have h : (fun i => Measure.map (Z i ∘ F) Q) = fun i => Measure.map (Z i) (Measure.map F Q) :=
    funext fun i => (AEMeasurable.map_map_of_aemeasurable (hZ i) hF).symm
  rw [h]
  rfl

/-- The field law in the pockets on the side `s`, after a shift by `δ`, is that of the word `v`. -/
def PocketLaw (w w' v : Word) (s : Side) (b δ : ℝ) : Prop :=
  ∀ (c : Curve) (μ : Measure HField), IsProbabilityMeasure μ → PocketFields 4 w c μ →
    ∀ p : Pocket, p.ofChord c → p.side = s → p.eligible w c ∧ p.readsWord w' v b ∧
      Measurable (p.inPocket 4) ∧ μ.map (fun g => shift (p.inPocket 4 g) δ) = v.field 4

/-- **The holder law on one fibre.** -/
theorem holderLaw_fibre {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Ω → HField} (hF : Measurable F) {y : Ω → Curve}
    (hy : Measurable y) {w w' v : Word} (hv : v.ordered) {s : Side} {b δ : ℝ} {c : Curve}
    (hP : PocketFields 4 w c (Q.map F)) (hL : PocketLaw w w' v s b δ) {G : HField → Curve}
    (hG : ∀ᵐ g ∂v.field 4, G g = graphPath 4 v g)
    (hR : ∀ᵐ ω ∂Q, ReadsBy G s δ (F ω) c (y ω)) : HolderLaw 4 w' s b c (Q.map y) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hN : IsProbabilityMeasure (Q.map F) := inferInstance
  have hJ := (N15_6.fieldGraph_graphPath h4 hv).1
  have hsh : Measurable fun g : HField => shift g δ := N25_2.measurable_add_fld _
  -- the measurable version of a branch
  have key : ∀ p : Pocket, p.ofChord c → p.side = s →
      Measurable (fun g => graphPath 4 v (shift (p.inPocket 4 g) δ)) ∧
      (∀ᵐ ω ∂Q, graphPath 4 v (shift (p.inPocket 4 (F ω)) δ) = p.branch (y ω)) ∧
      Q.map (fun ω => graphPath 4 v (shift (p.inPocket 4 (F ω)) δ)) = chordal 4 v := by
    intro p hp hs
    obtain ⟨-, -, hpm, hlaw⟩ := hL c _ hN hP p hp hs
    have hΦ : Measurable fun g => shift (p.inPocket 4 g) δ := hsh.comp hpm
    have hΦF : Measurable fun ω => shift (p.inPocket 4 (F ω)) δ := hΦ.comp hF
    have hlawQ : Q.map (fun ω => shift (p.inPocket 4 (F ω)) δ) = v.field 4 := by
      rw [← hlaw, Measure.map_map hΦ hF]; rfl
    refine ⟨hJ.comp hΦ, ?_, ?_⟩
    · have hG' := hG
      rw [← hlawQ] at hG'
      filter_upwards [hR, ae_of_ae_map hΦF.aemeasurable hG'] with ω h1 h2
      rw [h1.2 p hp hs, N14_1.inPocket_shift hp, h2]
    · have hpath := N14_1.pathOf_graphPath h4 hv ⟨hΦF.aemeasurable, hlawQ⟩
      rw [← N15_6.paired_fst h4 hv, ← hpath.2,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpath.1]
      rfl
  have hbm : ∀ p : Pocket, p.ofChord c → p.side = s → AEMeasurable p.branch (Q.map y) :=
    fun p hp hs => AeFactor.aemeasurable_of_factor hy ((key p hp hs).1.comp hF) (key p hp hs).2.1
  refine ⟨inferInstance,
    AeFactor.ae_map_of_ae hy (hR.mono fun ω h => h.1), fun p hp hs => ?_, fun n p hp hinj => ?_⟩
  · refine ⟨v, (hL c _ hN hP p hp hs).2.1, hbm p hp hs, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (hbm p hp hs) hy.aemeasurable, ← (key p hp hs).2.2]
    exact Measure.map_congr ((key p hp hs).2.1.mono fun ω h => h.symm)
  · rw [iIndep_transfer hy.aemeasurable fun i => hbm (p i) (hp i).1 (hp i).2]
    have h1 := hP.2 n p (fun i => (hL c _ hN hP (p i) (hp i).1 (hp i).2).1) hinj
    have h2 := (iIndep_transfer hF.aemeasurable
      fun i => ((hL c _ hN hP (p i) (hp i).1 (hp i).2).2.2.1).aemeasurable).1 h1
    have h3 := h2.comp (fun _ g => graphPath 4 v (shift g δ)) fun _ => hJ.comp hsh
    exact h3.congr fun i => (key (p i) (hp i).1 (hp i).2).2.1

/-- **The conditional law of a read line.** -/
theorem conditional_reads {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → HField} {c y : Ω → Curve} {w w' v : Word} (hw : w.legal)
    (hc : PathOf 4 w P F c) (hy : AEMeasurable y P) (hv : v.ordered) {s : Side} {b δ : ℝ}
    (hL : PocketLaw w w' v s b δ) {G : HField → Curve}
    (hG : ∀ᵐ g ∂v.field 4, G g = graphPath 4 v g)
    (hR : ∀ᵐ ω ∂P, ReadsBy G s δ (F ω) (c ω) (y ω)) :
    Conditional P c y (HolderLaw 4 w' s b) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have h4 : ordinary 4 := ⟨by norm_num, le_rfl⟩
  have hcm : AEMeasurable c P := measurable_fst.comp_aemeasurable hc.1
  have hFm : AEMeasurable F P := measurable_snd.comp_aemeasurable hc.1
  set c₀ := hcm.mk c
  set F₀ := hFm.mk F
  set y₀ := hy.mk y
  have mc : Measurable c₀ := hcm.measurable_mk
  have mF : Measurable F₀ := hFm.measurable_mk
  have my : Measurable y₀ := hy.measurable_mk
  -- the kernel of 4.5
  obtain ⟨K, hK, hKP⟩ := (n4_5 4 w h4 (N5_2.ready_of_legal hw)).2.1
  have hprob : IsProbabilityMeasure (paired 4 w) := by
    have := isProb_coupled h4.1 hw.1
    unfold paired
    infer_instance
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd hK
  have hlaw : P.map (fun ω => (c₀ ω, F₀ ω)) = paired 4 w := by
    rw [← hc.2]
    refine Measure.map_congr ?_
    filter_upwards [hcm.ae_eq_mk, hFm.ae_eq_mk] with ω h1 h2
    rw [h1, h2]
  have hfst : (paired 4 w).map Prod.fst = P.map c₀ := by
    rw [← hlaw, Measure.map_map measurable_fst (mc.prodMk mF)]; rfl
  rw [hfst] at hκK hKP hpair
  have hpair' : P.map (fun ω => (c₀ ω, F₀ ω)) = P.map c₀ ⊗ₘ κ := by
    rw [hlaw, ← hpair]
    exact Measure.map_id.symm
  have hu1 := condDistrib_ae_eq_of_measure_eq_compProd mc.aemeasurable mF.aemeasurable hpair'
  have hu2 : condDistrib F₀ c₀ P =ᵐ[P.map c₀] (condDistrib id c₀ P).map F₀ :=
    condDistrib_comp (μ := P) mc.aemeasurable aemeasurable_id mF
  -- the good set
  have hall : ∀ᵐ ω ∂P, c₀ ω = c ω ∧ ReadsBy G s δ (F₀ ω) (c₀ ω) (y₀ ω) := by
    filter_upwards [hcm.ae_eq_mk, hFm.ae_eq_mk, hy.ae_eq_mk, hR] with ω h1 h2 h3 h4
    have e1 : c₀ ω = c ω := h1.symm
    have e2 : F₀ ω = F ω := h2.symm
    have e3 : y₀ ω = y ω := h3.symm
    rw [e1, e2, e3]
    exact ⟨rfl, h4⟩
  set S := (toMeasurable P {ω | ¬ (c₀ ω = c ω ∧ ReadsBy G s δ (F₀ ω) (c₀ ω) (y₀ ω))})ᶜ with hS
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSae : ∀ᵐ ω ∂P, ω ∈ S := by
    rw [ae_iff]
    show P {ω | ¬ ω ∈ S} = 0
    have : {ω | ¬ ω ∈ S} = toMeasurable P {ω | ¬ (c₀ ω = c ω ∧ ReadsBy G s δ (F₀ ω) (c₀ ω) (y₀ ω))} :=
      compl_compl _
    rw [this, measure_toMeasurable]
    exact ae_iff.1 hall
  have hSsub : ∀ ω ∈ S, ReadsBy G s δ (F₀ ω) (c₀ ω) (y₀ ω) := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ fun h' => h h'.2)
  have hfib1 := N77_5Cond.ae_condDistrib_of_ae mc.aemeasurable hSm hSae
  have hfib2 : ∀ᵐ x ∂P.map c₀, ∀ᵐ ω ∂condDistrib id c₀ P x, c₀ ω = x := by
    have hT : MeasurableSet {p : Curve × Ω | c₀ p.2 = p.1} :=
      measurableSet_eq_fun (mc.comp measurable_snd) measurable_fst
    refine Measure.ae_ae_of_ae_compProd (p := fun p : Curve × Ω => c₀ p.2 = p.1) ?_
    rw [compProd_map_condDistrib mc.aemeasurable aemeasurable_id]
    exact (ae_map_iff (mc.prodMk measurable_id).aemeasurable hT).2 (Eventually.of_forall fun ω => rfl)
  have hgiven : Given P c₀ y₀ (condDistrib y₀ c₀ P) :=
    N22_1Fin.given_condDistrib mc.aemeasurable my.aemeasurable
  have hu3 : condDistrib y₀ c₀ P =ᵐ[P.map c₀] (condDistrib id c₀ P).map y₀ :=
    condDistrib_comp (μ := P) mc.aemeasurable aemeasurable_id my
  refine ⟨condDistrib y₀ c₀ P, RMk.given_congr hgiven hcm.ae_eq_mk.symm hy.ae_eq_mk.symm, ?_⟩
  rw [Measure.map_congr hcm.ae_eq_mk]
  filter_upwards [hu1, hu2, hu3, hκK, hKP, hfib1, hfib2] with x h1 h2 h3 h5 h6 h7 h8
  rw [h3, Kernel.map_apply _ my]
  rw [← h5, ← h1, h2, Kernel.map_apply _ mF] at h6
  refine holderLaw_fibre mF my hv h6 hL hG ?_
  filter_upwards [h7, h8] with ω h9 h10
  have := hSsub ω h9
  rwa [h10] at this

end IGBlueprint.Lib.ExtWangWuLevel
