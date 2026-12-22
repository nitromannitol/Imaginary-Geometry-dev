import IGBlueprint.Lib.N7_4FinAX

/-!
# Node 7.4: from the balance identity to the statement of the node

`Core k q`: the balance identity with its measurable data. `core_nz`: it holds for walls without zero steps,
given the pair laws. `fin_of`: it implies the three claims of node 7.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical ProbabilityTheory

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N9_4Fin (measurable_shields exists_joint given_map joint_lint joint_ae mkU measurable_mkU
  measurable_old measurable_draws measurable_new)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {q : Profile}

/-- **The balance identity** for the restricted law. -/
def Core (k : ℝ) (q : Profile) : Prop := ∃ (D : Set Shields) (Λ : Kernel Shields Curve), Rdk k q D Λ ∧
  AEMeasurable (q.K k) (q.restricted k) ∧ (∀ᵐ M ∂q.restricted k, ∀ᵐ W ∂q.K k M, shields W ∈ D) ∧
  ∀ G : Curve × Walks → ℝ≥0∞, Measurable G →
    ∫⁻ M, ∫⁻ W, G (M, W) ∂q.K k M ∂q.restricted k = ∫⁻ M, ∫⁻ W, RG Λ G (M, W) ∂q.K k M ∂q.restricted k

/-- **Walls without zero steps.** -/
theorem core_nz (hk : ordinary k) (hPL : ∀ s, HasPair k s) (hq : q.valid) (he : q.endsOK)
    (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0) : Core k q := by
  have hK : AEMeasurable (q.K k) (q.restricted k) := ⟨KK k q, (KK k q).measurable, K_ae hk hq he hz⟩
  rcases h1 : q.one with _ | s
  · obtain ⟨Λ, hR⟩ := rdk_two hk hq
    exact ⟨D2, Λ, hR, hK, two_ae hk hq he h1, fun G hG => bi_two hk hPL hq he h1 hz hR hG⟩
  · have h2 : ∀ d, q.required d ↔ d = s := fun d => by
      unfold Profile.required
      rw [h1]
      constructor
      · rintro (h | h)
        · cases h
        · exact (Option.some.inj h).symm
      · rintro rfl
        exact Or.inr rfl
    obtain ⟨Λ, hR⟩ := rdk_one hk hq s
    exact ⟨D1 s, Λ, hR, hK, one_ae hk hPL hq he h2 hz hR.meas, fun G hG => bi_one hk hPL hq he h2 hz hR hG⟩

theorem ord_facts (hk : ordinary k) (hq : q.valid) (he : q.endsOK) : 0 < q.mass k ∧
    IsProbabilityMeasure (q.ordinaryLaw k) ∧ ∃ c : ℝ≥0∞, q.ordinaryLaw k = c • q.restricted k := by
  obtain ⟨-, -, -, -, h⟩ := IGBlueprint.n7_2 k q hk hq
  have h0 := (h he).2.1
  have hp : IsProbabilityMeasure (chordal k (q.actual k)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (act_ready hk hq he).1
  have hf : q.restricted k univ ≠ ⊤ := by
    unfold Profile.restricted
    exact measure_ne_top _ _
  refine ⟨h0, ⟨?_⟩, _, rfl⟩
  show ((q.restricted k univ)⁻¹ • q.restricted k) univ = 1
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0.ne' hf

/-- **The balance identity implies the claims of node 7.4.** -/
theorem fin_of (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (h : Core k q) :
    0 < q.mass k ∧ q.balanced k (q.ordinaryLaw k) ∧ q.stationary k (q.ordinaryLaw k) := by
  obtain ⟨D, Λ, hR, hK, hD, hBI⟩ := h
  obtain ⟨h0, hμ, c, hc⟩ := ord_facts hk hq he
  set μ := q.ordinaryLaw k with hμd
  have hK' : AEMeasurable (q.K k) μ := by rw [hc]; exact hK.smul_measure c
  have hD' : ∀ᵐ M ∂μ, ∀ᵐ W ∂q.K k M, shields W ∈ D := by rw [hc]; exact Measure.ae_smul_measure hD c
  have hmid : ∀ᵐ M ∂μ, q.isMiddle M := by rw [hc]; exact Measure.ae_smul_measure (ae_mid hk hq he) c
  obtain ⟨J, hJ, hJμ, hJG⟩ := exists_joint hK' (Eventually.of_forall fun M => K_prob M)
  have hsh : Measurable fun z : Curve × Walks => shields z.2 := measurable_shields.comp measurable_snd
  have hJD : ∀ᵐ z ∂J, shields z.2 ∈ D := joint_ae (G := {z : Curve × Walks | shields z.2 ∈ D}) hJμ hJG
    (hsh hR.meas) hD'
  have := hR.fin
  -- the balance identity under the joint law
  have bal : ∀ G : Curve × Walks → ℝ≥0∞, Measurable G → ∫⁻ z, G z ∂J = ∫⁻ z, RG Λ G z ∂J := fun G hG => by
    have e : ∀ G : Curve × Walks → ℝ≥0∞, Measurable G →
        ∫⁻ z, G z ∂J = c * ∫⁻ M, ∫⁻ W, G (M, W) ∂q.K k M ∂q.restricted k := fun G hG => by
      rw [← (joint_lint hJμ hJG hG.aemeasurable).2, hc, lintegral_smul_measure, smul_eq_mul]
    rw [e G hG, e _ (measurable_RG hR.fin hG), hBI G hG]
  have redeq : ∀ᵐ z ∂J, q.redraw k (shields z.2) = Λ (shields z.2) := hJD.mono fun z hz => hR.eq _ hz
  -- the law of the line given the walks
  have key : ∀ (A : Set Walks) (B : Set Curve), MeasurableSet A → MeasurableSet B →
      J {ω | ω.2 ∈ A ∧ ω.1 ∈ B} = ∫⁻ ω in Prod.snd ⁻¹' A, q.redraw k (shields ω.2) B ∂J := fun A B hA hB => by
    have hS : MeasurableSet {ω : Curve × Walks | ω.2 ∈ A ∧ ω.1 ∈ B} := (measurable_snd hA).inter (measurable_fst hB)
    have h1 := bal ({ω : Curve × Walks | ω.2 ∈ A ∧ ω.1 ∈ B}.indicator fun _ => 1) (measurable_const.indicator hS)
    rw [lintegral_indicator_const hS, one_mul] at h1
    rw [h1, ← lintegral_indicator (measurable_snd hA)]
    refine lintegral_congr_ae (redeq.mono fun z hz => ?_)
    show ∫⁻ c, _ ∂Λ (shields z.2) = _
    by_cases hzA : z.2 ∈ A
    · rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' A from hzA), hz]
      have h2 : ∀ c : Curve, ({ω : Curve × Walks | ω.2 ∈ A ∧ ω.1 ∈ B}.indicator (fun _ => (1 : ℝ≥0∞))) (c, z.2) =
          B.indicator (fun _ => 1) c := fun c => by
        by_cases hcB : c ∈ B
        · rw [indicator_of_mem (show (c, z.2) ∈ {ω : Curve × Walks | ω.2 ∈ A ∧ ω.1 ∈ B} from ⟨hzA, hcB⟩),
            indicator_of_mem hcB]
        · rw [indicator_of_notMem (fun h : (c, z.2) ∈ {ω : Curve × Walks | ω.2 ∈ A ∧ ω.1 ∈ B} => hcB h.2),
            indicator_of_notMem hcB]
      simp only [h2]
      rw [lintegral_indicator_const hB, one_mul]
    · rw [indicator_of_notMem (show z ∉ Prod.snd ⁻¹' A from hzA)]
      have h2 : ∀ c : Curve, ({ω : Curve × Walks | ω.2 ∈ A ∧ ω.1 ∈ B}.indicator (fun _ => (1 : ℝ≥0∞))) (c, z.2) = 0 :=
        fun c => indicator_of_notMem (fun h : (c, z.2) ∈ {ω : Curve × Walks | ω.2 ∈ A ∧ ω.1 ∈ B} => hzA h.1) _
      simp only [h2, lintegral_zero]
  have hp : ∀ S, IsProbabilityMeasure (q.redraw k S) := fun S => redraw_prob hk hq S
  have hΛ : ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {g : Ω → Shields}, Measurable g → (∀ᵐ x ∂ν, g x ∈ D) →
      AEMeasurable (fun x => q.redraw k (g x)) ν := fun {Ω} _ {ν} {g} hg h =>
    ⟨fun x => Λ (g x), Λ.measurable.comp hg, h.mono fun x hx => hR.eq _ hx⟩
  have hG2 : Given J Prod.snd Prod.fst (q.redraw k ∘ shields) := by
    refine ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hΛ measurable_shields ?_,
      Eventually.of_forall fun W => hp _, fun A B hA hB => key A B hA hB⟩
    exact (ae_map_iff (p := fun W => shields W ∈ D) measurable_snd.aemeasurable (measurable_shields hR.meas)).2 hJD
  have hG3 : Given J (shields ∘ Prod.snd) Prod.fst (q.redraw k) := by
    refine ⟨hsh.aemeasurable, measurable_fst.aemeasurable, hΛ measurable_id ?_,
      Eventually.of_forall fun S => hp _, fun A B hA hB => key _ B (measurable_shields hA) hB⟩
    exact (ae_map_iff (p := fun S => S ∈ D) hsh.aemeasurable hR.meas).2 hJD
  refine ⟨h0, ⟨J, hJ, hJμ, hJG, hG2, hG3⟩, ?_⟩
  -- the update
  obtain ⟨J', hJ', hJ1, hJ2⟩ := exists_joint (K := fun z : Curve × Walks => q.redraw k (shields z.2)) (hΛ hsh hJD)
    (Eventually.of_forall fun z => hp _)
  have h1 : (J'.map mkU).map Update.old = μ := by
    rw [Measure.map_map measurable_old measurable_mkU, ← hJμ, ← hJ1, Measure.map_map measurable_fst measurable_fst]
    rfl
  refine ⟨J'.map mkU, ⟨(Measure.isProbabilityMeasure_map_iff measurable_mkU.aemeasurable).2 hJ', h1, hmid, ?_, ?_⟩, ?_⟩
  · rw [given_map measurable_mkU measurable_old measurable_draws]
    rw [← hJ1] at hJG
    exact (given_map measurable_fst measurable_fst measurable_snd).1 hJG
  · rw [given_map measurable_mkU (measurable_old.prodMk measurable_draws) measurable_new]
    exact hJ2
  · refine Measure.ext fun B hB => ?_
    rw [Measure.map_map measurable_new measurable_mkU, Measure.map_apply (measurable_new.comp measurable_mkU) hB]
    have h2 := hJ2.2.2.2.2 univ B MeasurableSet.univ hB
    have h3 := key univ B MeasurableSet.univ hB
    have e1 : (Update.new ∘ mkU) ⁻¹' B = {ω | ω.1 ∈ univ ∧ ω.2 ∈ B} := by
      ext ω; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
    have e2 : {ω : Curve × Walks | ω.2 ∈ univ ∧ ω.1 ∈ B} = Prod.fst ⁻¹' B := by
      ext ω; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    rw [e1, h2, preimage_univ, Measure.restrict_univ]
    rw [e2, preimage_univ, Measure.restrict_univ] at h3
    rw [← hJμ, Measure.map_apply measurable_fst hB, h3]
    have h4 : AEMeasurable (fun z : Curve × Walks => q.redraw k (shields z.2) B) J :=
      (Measure.measurable_coe hB).comp_aemeasurable (hΛ hsh hJD)
    rw [← hJ1] at h4 ⊢
    rw [lintegral_map' h4 measurable_fst.aemeasurable]

/-- **Node 7.4 for walls without zero steps**, given the pair laws. -/
theorem nz_done (hk : ordinary k) (hPL : ∀ s, HasPair k s) (hq : q.valid) (he : q.endsOK)
    (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0) :
    0 < q.mass k ∧ q.balanced k (q.ordinaryLaw k) ∧ q.stationary k (q.ordinaryLaw k) :=
  fin_of hk hq he (core_nz hk hPL hq he hz)

end IGBlueprint.Lib.N7_4Fin
