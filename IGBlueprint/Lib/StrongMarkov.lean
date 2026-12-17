import IGBlueprint.Lib.StageMarkov

/-!
# The strong Markov property of an integrated evolution, for the killed history

The fixed-time `StageMarkov.hist_markov` at a stopping time.

* `shiftHistAt W VL VR ζ T`: the killed history of the evolution restarted at the random time
  `T`, recentred at the tip; `startAtT`: the positions of the marks at `T`, relative to the tip.
* `measurable_shiftHistAt`, `measurable_startAtT`: both are measurable when the processes are
  jointly measurable in time and sample and `T` is measurable.
* **`hist_strong_markov`**: for a finite stopping time `T` and an event `A ∈ 𝓕_T` inside
  `{0 < T < ζ}`, the history restarted at `T` has, given `𝓕_T`, the law `histLaw` at the
  positions at `T`. This is Leo's `Sec2.Restart.measure_restart_killedState` (stated for
  stopping times) on cylinder events, extended to all measurable events of the history space as
  in `hist_markov`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open InteractingSLE.LawUnique IGBlueprint.Lib.StageMarkov

variable {nL nR : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The killed history of the evolution restarted at the random time `T`, recentred at the tip. -/
def shiftHistAt (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (T : Ω → ℝ≥0) : Ω → HistorySpace nL nR :=
  killedHistory (fun s ω => W (T ω + s) ω - W (T ω) ω) (fun i s ω => VL i (T ω + s) ω - W (T ω) ω)
    (fun j s ω => VR j (T ω + s) ω - W (T ω) ω) (fun ω => ζ ω - T ω)

/-- The positions of the marks at the random time `T`, relative to the tip. -/
def startAtT (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0) (ω : Ω) : St nL nR :=
  startAt W VL VR (T ω) ω

theorem shiftHistAt_const (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (t : ℝ≥0) :
    shiftHistAt W VL VR ζ (fun _ => t) = shiftHist W VL VR ζ t := rfl

/-! ### Measurability -/

theorem measurable_at {X : ℝ≥0 → Ω → ℝ} (hX : Measurable (Function.uncurry X))
    {T : Ω → ℝ≥0} (hT : Measurable T) : Measurable fun ω => X (T ω) ω :=
  hX.comp (hT.prodMk measurable_id)

theorem measurable_shiftHistAt {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {T : Ω → ℝ≥0}
    (hW : Measurable (Function.uncurry W)) (hL : ∀ i, Measurable (Function.uncurry (VL i)))
    (hR : ∀ j, Measurable (Function.uncurry (VR j))) (hζ : Measurable ζ) (hT : Measurable T) :
    Measurable (shiftHistAt W VL VR ζ T) := by
  refine measurable_killedHistory ?_
  intro r K hK
  have hTr : Measurable fun ω => T ω + r := hT.add_const r
  have hgm := ((measurable_at hW hTr).sub (measurable_at hW hT)).prodMk
    ((measurable_pi_iff.2 fun i => (measurable_at (hL i) hTr).sub (measurable_at hW hT)).prodMk
      (measurable_pi_iff.2 fun j => (measurable_at (hR j) hTr).sub (measurable_at hW hT)))
  have hlt : MeasurableSet {ω | (((T ω + r : ℝ≥0)) : ℝ≥0∞) < ζ ω} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp hTr) hζ
  convert hlt.inter (hgm hK) using 1
  ext ω
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage]
  have hiff : (r : ℝ≥0∞) < ζ ω - T ω ↔ ((T ω + r : ℝ≥0) : ℝ≥0∞) < ζ ω := by
    rw [ENNReal.coe_add]
    exact lt_tsub_iff_left
  rw [hiff]
  rfl

theorem measurable_startAtT {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0}
    (hW : Measurable (Function.uncurry W)) (hL : ∀ i, Measurable (Function.uncurry (VL i)))
    (hR : ∀ j, Measurable (Function.uncurry (VR j))) (hT : Measurable T) :
    Measurable (startAtT W VL VR T) :=
  (measurable_pi_iff.2 fun i => (measurable_at (hL i) hT).sub (measurable_at hW hT)).prodMk
    (measurable_pi_iff.2 fun j => (measurable_at (hR j) hT).sub (measurable_at hW hT))

/-! ### The strong Markov property -/

variable {a : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}

/-- Ordered separated positions at a positive time before the lifetime, for every sample of an
almost sure set. -/
theorem ae_startAtT_good {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (T : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, 0 < T ω → (T ω : ℝ≥0∞) < ζ ω → startAtT W VL VR T ω ∈ GoodStart := by
  filter_upwards [hE.2.2.2.2] with ω hp ht htζ
  refine ⟨⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩, ?_⟩
  · have h := hp.2.2.2.2.2.2.1 (T ω) htζ hij
    simp only [startAtT, startAt]
    simp only at h
    linarith
  · have h := hp.2.2.2.2.2.2.2.1 (T ω) htζ i
    simp only [startAtT, startAt]
    linarith
  · have h := hp.2.2.2.2.2.2.2.2.2.1 (T ω) htζ hij
    simp only [startAtT, startAt]
    simp only at h
    linarith
  · have h := hp.2.2.2.2.2.2.2.2.1 (T ω) htζ j
    simp only [startAtT, startAt]
    linarith
  · exact InteractingSLE.Sec2.Restart.sepStart_restart hp ht htζ

/-- **The strong Markov property for the killed history.** For an integrated evolution, a finite
stopping time `T` and an event `A ∈ 𝓕_T` inside `{0 < T < ζ}`, the killed history restarted at
`T` has, given `𝓕_T`, the law `histLaw` at the positions at `T`. -/
theorem hist_strong_markov (ha : 0 < a) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A)
    (hAT : ∀ ω ∈ A, (T ω : ℝ≥0∞) < ζ ω ∧ 0 < T ω)
    (hsh : AEMeasurable (shiftHistAt W VL VR ζ T) (P.restrict A))
    (hst : AEMeasurable (startAtT W VL VR T) (P.restrict A))
    {S : Set (HistorySpace nL nR)} (hS : MeasurableSet S) :
    P (A ∩ shiftHistAt W VL VR ζ T ⁻¹' S) =
      ∫⁻ ω in A, histLaw a ρL ρR (startAtT W VL VR T ω) S ∂P := by
  have hAm : MeasurableSet A := hT.measurableSpace_le _ hA
  have hN := measurable_historyNormalize nL nR
  have hκ : AEMeasurable (fun ω => histLaw a ρL ρR (startAtT W VL VR T ω)) (P.restrict A) :=
    (measurable_histLaw ha).comp_aemeasurable hst
  have hgood : ∀ᵐ ω ∂P, ω ∈ A → startAtT W VL VR T ω ∈ GoodStart := by
    filter_upwards [ae_startAtT_good hE T] with ω h hω
    exact h (hAT ω hω).2 (hAT ω hω).1
  set μ₁ := (P.restrict A).map (shiftHistAt W VL VR ζ T) with hμ₁
  set μ₂ := (P.restrict A).bind fun ω => histLaw a ρL ρR (startAtT W VL VR T ω) with hμ₂
  have h₁ : ∀ U, MeasurableSet U → μ₁ U = P (A ∩ shiftHistAt W VL VR ζ T ⁻¹' U) := by
    intro U hU
    rw [hμ₁, Measure.map_apply_of_aemeasurable hsh hU, Measure.restrict_apply' hAm, inter_comm]
  haveI : IsFiniteMeasure μ₁ := by
    rw [hμ₁]
    exact Measure.isFiniteMeasure_map _ _
  have h₂ : ∀ U, MeasurableSet U →
      μ₂ U = ∫⁻ ω in A, histLaw a ρL ρR (startAtT W VL VR T ω) U ∂P :=
    fun U hU => Measure.bind_apply hU hκ
  haveI : IsFiniteMeasure μ₂ := ⟨by
    rw [h₂ univ MeasurableSet.univ]
    calc ∫⁻ ω in A, histLaw a ρL ρR (startAtT W VL VR T ω) univ ∂P ≤ ∫⁻ _ in A, 1 ∂P :=
          lintegral_mono fun ω => histLaw_univ_le _
      _ < ⊤ := by rw [lintegral_one]; exact measure_lt_top _ _⟩
  have hcyl : ∀ U ∈ historyCylinders nL nR, μ₁ U = μ₂ U := by
    rintro _ ⟨n, ts, A', hA', rfl⟩
    have hU := measurableSet_of_mem_historyCylinders ⟨n, ts, A', hA', rfl⟩
    rw [h₂ _ hU, h₁ _ hU]
    have hL := InteractingSLE.Sec2.Restart.measure_restart_killedState ha hE hT hA
      (fun ω hω => ⟨(hAT ω hω).1, Or.inl (hAT ω hω).2⟩) (fun j => dyadicTime (ts j))
      (K := fun j => dropB ⁻¹' A' j) (fun j => measurable_dropB (hA' j))
    rw [shiftHistAt, killedHistory_preimage_cylinder _ _ _
      (fun s ω => B (T ω + s) ω - B (T ω) ω) _ ts A']
    refine hL.trans (setLIntegral_congr_fun_ae hAm ?_)
    filter_upwards [hgood] with ω hω hωA
    exact ((histSpec_histLaw ha (hω hωA)).2.2 n ts A' hA').symm
  have heq : μ₁ = μ₂ := by
    refine measure_eq_of_historyCylinders ?_ ?_ hcyl
      (hcyl univ ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by ext x; simp⟩)
    · rw [hμ₁, AEMeasurable.map_map_of_aemeasurable hN.aemeasurable hsh]
      congr 1
      funext ω
      exact historyNormalize_killedHistory _ _ _ _ ω
    · ext U hU
      rw [Measure.map_apply hN hU, h₂ _ (hN hU), h₂ _ hU]
      refine lintegral_congr fun ω => ?_
      rw [← Measure.map_apply (μ := histLaw a ρL ρR (startAtT W VL VR T ω)) hN hU,
        map_histLaw ha]
  rw [← h₁ S hS, heq, h₂ S hS]

/-- **The strong Markov property for jointly measurable processes.** -/
theorem hist_strong_markov_of_joint (ha : 0 < a) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hW : Measurable (Function.uncurry W)) (hL : ∀ i, Measurable (Function.uncurry (VL i)))
    (hR : ∀ j, Measurable (Function.uncurry (VR j))) (hζ : Measurable ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) (hTm : Measurable T)
    {A : Set Ω} (hA : MeasurableSet[hT.measurableSpace] A)
    (hAT : ∀ ω ∈ A, (T ω : ℝ≥0∞) < ζ ω ∧ 0 < T ω)
    {S : Set (HistorySpace nL nR)} (hS : MeasurableSet S) :
    P (A ∩ shiftHistAt W VL VR ζ T ⁻¹' S) =
      ∫⁻ ω in A, histLaw a ρL ρR (startAtT W VL VR T ω) S ∂P :=
  hist_strong_markov ha hE hT hA hAT
    (measurable_shiftHistAt hW hL hR hζ hTm).aemeasurable
    (measurable_startAtT hW hL hR hTm).aemeasurable hS

end IGBlueprint.Lib.StrongMarkov
