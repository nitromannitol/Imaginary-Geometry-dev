import IGBlueprint.Lib.N10_7FinRst
import IGBlueprint.Lib.N10_7FinSmi
import IGBlueprint.Lib.N7_4FinMCB

/-!
# Node 77.3: the restart of a ready word at a stop

`ae_dead`: a stage of finite life ends at the threshold. `restart_zero`: for an event of the stage that is read off the
cut and the restarted path, the event is null exactly when its conditional probabilities are zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N10_6Fin

attribute [local instance] PathMeasurable.sph_borel

variable {k : ℝ} {w : Word} {S : PrefixStop}

/-- **A stage of finite life ends at the threshold.** -/
theorem ae_dead (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, 0 < a.life ∧ (a.life ≠ ⊤ → ¬ (a.reword w a.life.toNNReal).ready) := by
  set T : Stage → ℝ≥0 := fun a => a.life.toNNReal with hTd
  have hT : Measurable T := PathMeasurable.measurable_life.ennreal_toNNReal
  set E : Set Stage := {a | a.life ≠ ⊤} with hEd
  have hE : MeasurableSet E := (PathMeasurable.measurable_life (measurableSet_singleton ⊤)).compl
  set Q : Set ((Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)) :=
    {p | ¬ (InteractingSLE.IsOrderedForceWord p.1 p.2 ∧
      ¬ InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 p.1 p.2)} with hQ
  have hQm : MeasurableSet Q :=
    (N15_1M.measurableSet_ordered.inter (N15_1M.measurableSet_threshold w.ρL w.ρR).compl).compl
  have key : ∀ᵐ a ∂stageLaw k w, a ∈ ContStage ∧ 0 < a.life ∧ (a ∈ E → cSt w T a ∈ Q) := by
    obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, hfrz⟩, -, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
    have hGm : MeasurableSet {a : Stage | a ∈ ContStage ∧ 0 < a.life ∧ (a ∈ E → cSt w T a ∈ Q)} := by
      have e1 : {a : Stage | a ∈ ContStage ∧ 0 < a.life ∧ (a ∈ E → cSt w T a ∈ Q)} =
          ContStage ∩ ({a | 0 < a.life} ∩ (Eᶜ ∪ cSt w T ⁻¹' Q)) := by
        ext a
        simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage]
        tauto
      rw [e1]
      exact measurableSet_contStage.inter ((measurableSet_lt measurable_const PathMeasurable.measurable_life).inter
        (hE.compl.union (measurable_cSt w hT hQm)))
    rw [← hlaw, ae_map_iff hXm.aemeasurable hGm]
    filter_upwards [hfrz, hEv.2.2.2.2.2] with ω h1 hp
    have hc : X ω ∈ ContStage := ⟨h1.1.1, h1.1.2.1⟩
    have hfp := hp.isForcePath
    have hpos : 0 < (X ω).life := pos_iff_ne_zero.2 fun h0 => hw.2 (hfp.threshold_of_eq_zero h0)
    refine ⟨hc, hpos, fun ha => ?_⟩
    rw [cSt_eq w T hc]
    have hζ : (T (X ω) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal ha
    have hT0 : 0 < T (X ω) := by rw [← hζ] at hpos; exact ENNReal.coe_pos.1 hpos
    have hlim : Tendsto (fun s => ((X ω).W s, fun i : Fin w.left.length => (X ω).toDrive.left w i s,
        fun i : Fin w.right.length => (X ω).toDrive.right w i s)) (𝓝[<] T (X ω))
        (𝓝 ((X ω).W (T (X ω)), fun i => (X ω).toDrive.left w i (T (X ω)),
          fun i => (X ω).toDrive.right w i (T (X ω)))) := by
      have hc' : Continuous (fun s => ((X ω).W s, fun i : Fin w.left.length => (X ω).toDrive.left w i s,
          fun i : Fin w.right.length => (X ω).toDrive.right w i s)) :=
        h1.1.1.prodMk ((continuous_pi fun i : Fin w.left.length => h1.1.2.1 .left i).prodMk
          (continuous_pi fun i : Fin w.right.length => h1.1.2.1 .right i))
      exact hc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hthr := hfp.threshold_of_tendsto hT0 hζ hlim
    intro hr
    have hr' := N15_1M.ready_reword_iff.2 hr
    rw [N15_1M.ready_reword_iff] at hr'
    refine hr'.2 ?_
    rcases hthr with h | h
    · refine Or.inl (le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
    · refine Or.inr (le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
  filter_upwards [key] with a ha
  refine ⟨ha.2.1, fun haE => ?_⟩
  have h1 := ha.2.2 haE
  rw [cSt_eq w T ha.1] at h1
  exact fun h => h1 (N15_1M.ready_reword_iff.1 h)

/-- **An event read off the cut and the restarted path**: it is null exactly when it is conditionally null. -/
theorem restart_zero (hk : 0 < k) (hw : w.ordered) (hS : S.Valid) (hpos : ∀ a ∈ ES S, 0 < Tm S a)
    {A : Set Stage} (hA : MeasurableSet A) {P : Curve → Curve → Prop}
    (hAP : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → (a ∈ A ↔ P (cutM S a) (rpathAt w (Tm S) a))) :
    (∀ᵐ a ∂stageLaw k w, a ∈ ES S → a ∉ A) ↔
      ∀ᵐ a ∂stageLaw k w, a ∈ ES S → chordal k (a.reword w (Tm S a)) {c | P (cutM S a) c} = 0 := by
  have := isProbabilityMeasure_stageLaw' hk hw
  have := N2_3.standardBorelSpace_stageCode
  set μ := stageLaw k w with hμ
  have hE := measurableSet_ES hS
  have hTm := measurable_Tm hS
  constructor
  swap
  · intro h
    have h1 := N10_7Fin.restart_le hk hw hS hpos hA hAP (e := 0) (h.mono fun a ha haE => (ha haE).le)
    have h2 : μ (ES S ∩ A) = 0 := le_antisymm h1 zero_le
    exact (measure_eq_zero_iff_ae_notMem.1 h2).mono fun a ha haE haA => ha ⟨haE, haA⟩
  intro h0
  have h0' : μ (ES S ∩ A) = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (h0.mono fun a ha haA => ha haA.1 haA.2)
  have hBT : ∀ a ∈ ES S, 0 < Tm S a ∧ (Tm S a : ℝ≥0∞) < a.life := fun a ha =>
    ⟨hpos a ha, (ES_spec hS ha).1⟩
  set pr : Stage → Curve × Curve := fun a => (cutM S a, rpathAt w (Tm S) a) with hprd
  have hpr : Measurable pr := (measurable_cutM hS).prodMk (measurable_rpathAt w hTm)
  set φ : Stage → Bool := fun a => decide (a ∈ A) with hφd
  have hφ : Measurable φ := by
    have e : φ = fun a => if a ∈ A then true else false := by
      funext a
      simp only [hφd]
      split_ifs with h <;> simp [h]
    rw [e]
    exact Measurable.ite hA measurable_const measurable_const
  set ψ : Curve × Curve → Bool := fun x => decide (P x.1 x.2) with hψd
  have hfac : ∀ᵐ a ∂μ.restrict (ES S), φ a = ψ (pr a) := by
    rw [ae_restrict_iff' hE]
    filter_upwards [hAP] with a ha haE
    exact Bool.decide_congr (ha haE)
  have hdc : ∀ᵐ a ∂μ.restrict (ES S), N2_3.decode (N2_3.code a) = a :=
    ae_restrict_of_ae (ae_decode_stage hk hw)
  obtain ⟨g, hg, hψg, hφg'⟩ := AeFactor.ae_factor (P := (μ.restrict (ES S)).map N2_3.code)
    (hpr.comp N2_3.measurable_decode) (hφ.comp N2_3.measurable_decode)
    (ψ := ψ) (AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdc hfac)
  rw [AeFactor.map_code N2_3.measurable_code N2_3.measurable_decode hdc hpr] at hψg
  have hφg : ∀ᵐ a ∂μ, a ∈ ES S → φ a = g (pr a) := by
    rw [← ae_restrict_iff' hE]
    have h1 := ae_of_ae_map N2_3.measurable_code.aemeasurable hφg'
    filter_upwards [h1, hdc] with a h1 h2
    simp only [Function.comp_apply, h2] at h1
    exact h1
  set Nn := toMeasurable ((μ.restrict (ES S)).map pr) {x | ¬ ψ x = g x} with hNn_def
  have hNnm : MeasurableSet Nn := measurableSet_toMeasurable _ _
  have hNn0 : μ {a | a ∈ ES S ∧ pr a ∈ Nn} = 0 := by
    have h := ae_iff.1 hψg
    rw [← measure_toMeasurable, Measure.map_apply hpr hNnm, Measure.restrict_apply (hpr hNnm)] at h
    refine le_antisymm ((measure_mono ?_).trans h.le) zero_le
    exact fun a ha => ⟨ha.2, ha.1⟩
  set κ : Kernel Stage Curve := ⟨rker k w (Tm S), measurable_rker hk w hTm⟩ with hκ
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun a => rker_univ_le k w _ a⟩⟩
  have hsecm : ∀ {D : Set (Curve × Curve)}, MeasurableSet D →
      Measurable fun a => rker k w (Tm S) a (Prod.mk (cutM S a) ⁻¹' D) := fun {D} hD =>
    Kernel.measurable_kernel_prodMk_left (κ := κ) (t := (fun p : Stage × Curve => (cutM S p.1, p.2)) ⁻¹' D)
      (((measurable_cutM hS).comp measurable_fst).prodMk measurable_snd hD)
  have hsec : ∀ {D : Set (Curve × Curve)}, MeasurableSet D → μ {a | a ∈ ES S ∧ pr a ∈ D} = 0 →
      ∀ᵐ a ∂μ, a ∈ ES S → rker k w (Tm S) a (Prod.mk (cutM S a) ⁻¹' D) = 0 := by
    intro D hD h
    have hj := joint_ES hk hw hS hpos hD
    rw [h, eq_comm, lintegral_eq_zero_iff (hsecm hD)] at hj
    rw [← ae_restrict_iff' hE]
    filter_upwards [hj] with a h
    exact h
  have hD : MeasurableSet (g ⁻¹' {true}) := hg (measurableSet_singleton _)
  have h3 : μ {a | a ∈ ES S ∧ pr a ∈ g ⁻¹' {true}} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hφg, h0] with a h1 h2
    rintro ⟨h4, h5⟩
    refine h2 h4 (of_decide_eq_true (?_ : φ a = true))
    rw [h1 h4]; exact h5
  filter_upwards [hsec hNnm hNn0, hsec hD h3, ae_reword hk hw hTm hE hBT] with a h1 h2 h4 ha
  rw [h4 ha]
  refine measure_mono_null (t := Prod.mk (cutM S a) ⁻¹' (g ⁻¹' {true}) ∪ Prod.mk (cutM S a) ⁻¹' Nn) ?_
    (measure_union_null (h2 ha) (h1 ha))
  intro c hc
  by_cases h5 : ψ (cutM S a, c) = g (cutM S a, c)
  · left
    show g (cutM S a, c) = true
    rw [← h5]; exact decide_eq_true hc
  · exact Or.inr (subset_toMeasurable _ _ h5)

end IGBlueprint.Lib.N77_3Fin.Sup
