import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N2_3Code

/-!
# The strong Markov property at a stopping time, jointly with the past

`stage_strong_markov_joint`: for a functional `Y` of the past at `T` (with values in any
measurable space) and a measurable `D ⊆ Z × Curve`,

  `stageLaw K w {a ∈ B ∧ (Y a, rpathAt w T a) ∈ D} = ∫⁻_B chordal K (a.reword w (T a)) {r | (Y a, r) ∈ D}`.

The restart laws `chordal K (a.reword w (T a))` agree almost surely on `B` with the measurable
kernel `rker K w T` (`ae_reword`). The rectangles are `stage_strong_markov_ae` on `B ∩ Y⁻¹ A₂`,
and a π-λ argument gives every `D`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint IGBlueprint.Lib.N2_1 IGBlueprint.Lib.StageMarkov

/-- The restart kernel at `T`, read on stages. -/
def rker (K : ℝ) (w : Word) (T : Stage → ℝ≥0) (a : Stage) : Measure Curve :=
  (histLaw K w.ρL w.ρR (cSt w T a)).map (N61_1.pathOf ∘ Ψ w)

theorem measurable_rker {K : ℝ} (hK : 0 < K) (w : Word) {T : Stage → ℝ≥0} (hTm : Measurable T) :
    Measurable (rker K w T) :=
  (Measure.measurable_map _ (N61_1.measurable_pathOf.comp (measurable_Ψ w))).comp
    ((measurable_histLaw hK).comp (measurable_cSt w hTm))

theorem rker_univ_le (K : ℝ) (w : Word) (T : Stage → ℝ≥0) (a : Stage) : rker K w T a univ ≤ 1 := by
  rw [rker, Measure.map_apply (N61_1.measurable_pathOf.comp (measurable_Ψ w)) MeasurableSet.univ,
    preimage_univ]
  exact histLaw_univ_le _

/-- The stage law is a probability measure. -/
theorem isProbabilityMeasure_stageLaw' {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (stageLaw K w) := by
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, -⟩, -, hlaw⟩ := hS
  haveI := hEv.1
  rw [← hlaw]
  infer_instance

/-- **The restart laws are the measurable kernel**, almost surely on `B`. -/
theorem ae_reword {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {T : Stage → ℝ≥0}
    (hTm : Measurable T) {B : Set Stage} (hBm : MeasurableSet B)
    (hBT : ∀ a ∈ B, 0 < T a ∧ (T a : ℝ≥0∞) < a.life) :
    ∀ᵐ a ∂stageLaw K w, a ∈ B → chordal K (a.reword w (T a)) = rker K w T a := by
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, hfrz⟩, -, hlaw⟩ := hS
  haveI := hEv.1
  have hcont : ∀ᵐ ω ∂e.law, X ω ∈ ContStage := by
    filter_upwards [hfrz] with ω h
    exact ⟨h.1.1, h.1.2.1⟩
  have hcSt := measurable_cSt w hTm
  have hGm : MeasurableSet {a : Stage | a ∈ ContStage ∧ (a ∈ B → cSt w T a ∈ GoodStart)} := by
    have e1 : {a : Stage | a ∈ ContStage ∧ (a ∈ B → cSt w T a ∈ GoodStart)} =
        ContStage ∩ (Bᶜ ∪ cSt w T ⁻¹' GoodStart) := by
      ext a
      simp only [mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [e1]
    exact measurableSet_contStage.inter (hBm.compl.union (hcSt measurableSet_goodStart))
  have hgood : ∀ᵐ a ∂stageLaw K w, a ∈ ContStage ∧ (a ∈ B → cSt w T a ∈ GoodStart) := by
    rw [← hlaw, ae_map_iff hXm.aemeasurable hGm]
    filter_upwards [hcont, ae_startAtT_good hEv.2 (fun ω => T (X ω))] with ω h1 h2
    refine ⟨h1, fun hb => ?_⟩
    rw [cSt_eq w T h1]
    exact h2 (hBT _ hb).1 (hBT _ hb).2
  filter_upwards [hgood] with a ha haB
  have hgs := ha.2 haB
  rw [rker, cSt_eq w T ha.1] at *
  show chordal K (wd w (stSt w (T a) a)) = _
  rw [chordal_wd hK hgs]

/-- **The strong Markov property of a stage law, jointly with a past functional.** `Y` is read off
the past at `T` on `B`: every event `B ∩ {Y ∈ A₂}` is, before time `t`, almost surely an event of the
past at `t`. -/
theorem stage_strong_markov_joint {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    {T : Stage → ℝ≥0} (hTm : Measurable T)
    (hT : ∀ t : ℝ≥0, ∃ D, PastMeasurable w t D ∧ ∀ᵐ a ∂stageLaw K w, (T a ≤ t ↔ a ∈ D))
    {B : Set Stage} (hBm : MeasurableSet B)
    (hBT : ∀ a ∈ B, 0 < T a ∧ (T a : ℝ≥0∞) < a.life)
    {Z : Type} [MeasurableSpace Z] {Y : Stage → Z} (hYm : Measurable Y)
    (hY : ∀ A₂ : Set Z, MeasurableSet A₂ → ∀ t : ℝ≥0, ∃ D, PastMeasurable w t D ∧
      ∀ᵐ a ∂stageLaw K w, (a ∈ B ∧ Y a ∈ A₂ ∧ T a ≤ t ↔ a ∈ D))
    {D : Set (Z × Curve)} (hD : MeasurableSet D) :
    stageLaw K w {a | a ∈ B ∧ (Y a, rpathAt w T a) ∈ D} =
      ∫⁻ a in B, chordal K (a.reword w (T a)) (Prod.mk (Y a) ⁻¹' D) ∂stageLaw K w := by
  haveI := isProbabilityMeasure_stageLaw' hK hw
  set μ := stageLaw K w
  have hrp := measurable_rpathAt w hTm
  have hrk := measurable_rker hK w hTm
  set κ : Kernel Stage Curve := ⟨rker K w T, hrk⟩ with hκ
  haveI : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun a => rker_univ_le K w T a⟩⟩
  -- the restart laws are the kernel on `B`
  have hre := ae_reword hK hw hTm hBm hBT
  have hsec : ∀ {D : Set (Z × Curve)}, MeasurableSet D →
      Measurable fun a => rker K w T a (Prod.mk (Y a) ⁻¹' D) := fun {D} hD => by
    have h := Kernel.measurable_kernel_prodMk_left (κ := κ)
      (t := (fun p : Stage × Curve => (Y p.1, p.2)) ⁻¹' D)
      ((hYm.comp measurable_fst).prodMk measurable_snd hD)
    exact h
  have hrhs : ∀ {D : Set (Z × Curve)}, MeasurableSet D →
      ∫⁻ a in B, chordal K (a.reword w (T a)) (Prod.mk (Y a) ⁻¹' D) ∂μ =
        ∫⁻ a in B, rker K w T a (Prod.mk (Y a) ⁻¹' D) ∂μ := fun {D} _ => by
    refine setLIntegral_congr_fun_ae hBm ?_
    filter_upwards [hre] with a ha haB
    rw [ha haB]
  -- the two measures on `Z × Curve`
  have hpair : Measurable fun a => (Y a, rpathAt w T a) := hYm.prodMk hrp
  set m₁ : Measure (Z × Curve) := (μ.restrict B).map fun a => (Y a, rpathAt w T a)
  have hm₂m : Measurable fun a => (rker K w T a).map (Prod.mk (Y a)) := by
    refine Measure.measurable_of_measurable_coe _ fun D hD => ?_
    have e : (fun a => (rker K w T a).map (Prod.mk (Y a)) D) =
        fun a => rker K w T a (Prod.mk (Y a) ⁻¹' D) :=
      funext fun a => Measure.map_apply measurable_prodMk_left hD
    rw [e]
    exact hsec hD
  set m₂ : Measure (Z × Curve) := (μ.restrict B).bind fun a => (rker K w T a).map (Prod.mk (Y a))
  have hm₁ : ∀ {D : Set (Z × Curve)}, MeasurableSet D →
      m₁ D = μ {a | a ∈ B ∧ (Y a, rpathAt w T a) ∈ D} := fun {D} hD => by
    rw [Measure.map_apply hpair hD, Measure.restrict_apply (hpair hD), inter_comm]
    rfl
  have hm₂ : ∀ {D : Set (Z × Curve)}, MeasurableSet D →
      m₂ D = ∫⁻ a in B, rker K w T a (Prod.mk (Y a) ⁻¹' D) ∂μ := fun {D} hD => by
    rw [Measure.bind_apply hD hm₂m.aemeasurable]
    refine lintegral_congr fun a => ?_
    exact Measure.map_apply measurable_prodMk_left hD
  -- rectangles
  have hrect : ∀ {A₂ : Set Z} {A : Set Curve}, MeasurableSet A₂ → MeasurableSet A →
      m₁ (A₂ ×ˢ A) = m₂ (A₂ ×ˢ A) := fun {A₂} {A} hA₂ hA => by
    rw [hm₁ (hA₂.prod hA), hm₂ (hA₂.prod hA)]
    have hB' : MeasurableSet (B ∩ Y ⁻¹' A₂) := hBm.inter (hYm hA₂)
    have hmk := stage_strong_markov_ae hK hw hTm hT hB'
      (fun t => by
        obtain ⟨D, hD, hae⟩ := hY A₂ hA₂ t
        refine ⟨D, hD, ?_⟩
        filter_upwards [hae] with a h
        rw [← h]
        simp only [mem_inter_iff, mem_preimage, and_assoc])
      (fun a ha => hBT a ha.1) hA
    have e1 : {a | a ∈ B ∧ (Y a, rpathAt w T a) ∈ A₂ ×ˢ A} =
        {a | a ∈ B ∩ Y ⁻¹' A₂ ∧ rpathAt w T a ∈ A} := by
      ext a
      simp only [mem_setOf_eq, mem_prod, mem_inter_iff, mem_preimage, and_assoc]
    rw [e1, hmk]
    have e2 : ∀ a, rker K w T a (Prod.mk (Y a) ⁻¹' A₂ ×ˢ A) =
        (Y ⁻¹' A₂).indicator (fun a => rker K w T a A) a := fun a => by
      by_cases h : Y a ∈ A₂
      · rw [mk_preimage_prod_right h, indicator_of_mem (show a ∈ Y ⁻¹' A₂ from h)]
      · rw [mk_preimage_prod_right_eq_empty h, indicator_of_notMem (show a ∉ Y ⁻¹' A₂ from h),
          measure_empty]
    simp only [e2]
    rw [lintegral_indicator (hYm hA₂), Measure.restrict_restrict (hYm hA₂), inter_comm (Y ⁻¹' A₂) B]
    refine setLIntegral_congr_fun_ae hB' ?_
    filter_upwards [hre] with a ha haB
    rw [ha haB.1]
  -- the π-λ argument
  haveI : IsFiniteMeasure m₁ := inferInstance
  have hm : m₁ = m₂ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A₂, hA₂, A, hA, rfl⟩
      exact hrect hA₂ hA
    · rw [← univ_prod_univ]
      exact hrect MeasurableSet.univ MeasurableSet.univ
  rw [← hm₁ hD, hm, hm₂ hD, hrhs hD]

/-! ### Stages are decoded from their codes -/

/-- **Under the stage law, a stage is decoded from its standard Borel code.** -/
theorem ae_decode_stage {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw K w, N2_3.decode (N2_3.code a) = a := by
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, hfrz⟩, -, hlaw⟩ := hS
  have hG : ∀ᵐ a ∂stageLaw K w, N2_3.Good a := by
    rw [← hlaw]
    refine (ae_map_iff hXm.aemeasurable N2_3.measurableSet_good).2 ?_
    filter_upwards [hfrz, hEv.2.2.2.2.2] with ω hω hp
    exact N2_3.good_of_regular (w := w) ⟨hω.1, hω.2, hp.1, hp.2.1, hp.2.2.1⟩
  filter_upwards [hG] with a ha
  exact N2_3.decode_code ha

/-- **Conditional laws of curve functionals from stage-level data.** Under the chordal law
restricted to a measurable set `H`, the conditional law of `G` given `F` has a version satisfying
`R`, if on stages: `G ∘ path` is almost surely a measurable `G'` on `path ⁻¹' H`; a measurable family
`Q` satisfies the joint identity; and almost surely on `path ⁻¹' H` the law `Q a` is a function of
`F a.path` (any function) satisfying `R`. -/
theorem conditional_chordal {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {H : Set Curve}
    (hH : MeasurableSet H) {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {F : Curve → X} (hF : Measurable F) {G : Curve → Curve} {G' : Stage → Curve}
    (hG' : Measurable G') (hGG : ∀ᵐ a ∂stageLaw K w, a.path ∈ H → G' a = G a.path)
    {Q : Stage → Measure Curve} (hQ : ∀ A, MeasurableSet A → Measurable fun a => Q a A)
    {L : X → Measure Curve} (hQL : ∀ᵐ a ∂stageLaw K w, a.path ∈ H → Q a = L (F a.path))
    (hjoint : ∀ A₁ A, MeasurableSet A₁ → MeasurableSet A →
      stageLaw K w {a | a.path ∈ H ∧ F a.path ∈ A₁ ∧ G' a ∈ A} =
        ∫⁻ a in {a | a.path ∈ H ∧ F a.path ∈ A₁}, Q a A ∂stageLaw K w)
    {R : X → Measure Curve → Prop} (hR : ∀ᵐ a ∂stageLaw K w, a.path ∈ H → R (F a.path) (Q a)) :
    IGBlueprint.Conditional ((chordal K w).restrict H) F G R := by
  haveI := isProbabilityMeasure_stageLaw' hK hw
  set μ := stageLaw K w
  have hdc := ae_decode_stage hK hw
  set pM : Stage → Curve := fun a => Curve.ofRaw (PathMeasurable.raw a)
  have hpm : Measurable pM := PathMeasurable.measurable_path'
  -- the path agrees with its measurable version
  have hpath : ∀ᵐ a ∂μ, a.path = pM a := by
    have hS : IsStageLaw K w (stageLaw K w) :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
    obtain ⟨e, X, ⟨hXm, -, hfrz⟩, -, hlaw⟩ := hS
    have hg : ∀ᵐ a ∂μ, a ∈ PathMeasurable.good := by
      show ∀ᵐ a ∂stageLaw K w, _
      rw [← hlaw]
      refine (ae_map_iff hXm.aemeasurable PathMeasurable.measurableSet_good).2 ?_
      filter_upwards [hfrz] with ω hω
      exact PathMeasurable.good_of_generated hω.2
    filter_upwards [hg] with a ha
    exact PathMeasurable.path_eq_raw ha
  have hch : (chordal K w).restrict H = (μ.restrict (pM ⁻¹' H)).map pM := by
    rw [chordal, Measure.map_congr hpath, Measure.restrict_map hpm hH]
  rw [hch]
  have hHm : MeasurableSet (pM ⁻¹' H) := hpm hH
  have hr : ∀ {p : Stage → Prop}, (∀ᵐ a ∂μ, a.path ∈ H → p a) →
      ∀ᵐ a ∂μ.restrict (pM ⁻¹' H), p a := fun {p} h => by
    rw [ae_restrict_iff' hHm]
    filter_upwards [h, hpath] with a h1 h2 h3
    exact h1 (by rw [h2]; exact h3)
  haveI := N2_3.standardBorelSpace_stageCode
  refine AeFactor.conditional_of_ae_code N2_3.measurable_code N2_3.measurable_decode
    (ae_restrict_of_ae hdc) hpm hF hG' (hr ?_) hQ (L := L) (hr ?_) (fun A₁ A hA₁ hA => ?_) (hr ?_)
  · filter_upwards [hGG, hpath] with a h1 h2 h3
    rw [h1 h3, h2]
  · filter_upwards [hQL, hpath] with a h1 h2 h3
    rw [h1 h3, h2]
  · have hm1 : MeasurableSet {a | F (pM a) ∈ A₁ ∧ G' a ∈ A} := (hF.comp hpm hA₁).inter (hG' hA)
    have hm2 : MeasurableSet ((fun a => F (pM a)) ⁻¹' A₁) := hF.comp hpm hA₁
    rw [Measure.restrict_apply hm1, Measure.restrict_restrict hm2]
    have e1 : μ ({a | F (pM a) ∈ A₁ ∧ G' a ∈ A} ∩ pM ⁻¹' H) =
        μ {a | a.path ∈ H ∧ F a.path ∈ A₁ ∧ G' a ∈ A} := by
      refine measure_congr ?_
      filter_upwards [hpath] with a h
      simp only [eq_iff_iff]
      show (F (pM a) ∈ A₁ ∧ G' a ∈ A) ∧ pM a ∈ H ↔ a.path ∈ H ∧ F a.path ∈ A₁ ∧ G' a ∈ A
      rw [h]
      tauto
    have e2 : (fun a => F (pM a)) ⁻¹' A₁ ∩ pM ⁻¹' H =ᵐ[μ] {a | a.path ∈ H ∧ F a.path ∈ A₁} := by
      filter_upwards [hpath] with a h
      simp only [eq_iff_iff]
      show F (pM a) ∈ A₁ ∧ pM a ∈ H ↔ a.path ∈ H ∧ F a.path ∈ A₁
      rw [h]
      tauto
    rw [e1, hjoint A₁ A hA₁ hA, Measure.restrict_congr_set e2]
  · filter_upwards [hR, hpath] with a h1 h2 h3
    rw [← h2]
    exact h1 h3

end IGBlueprint.Lib.StrongMarkov
