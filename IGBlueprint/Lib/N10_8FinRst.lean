import IGBlueprint.Lib.N10_7FinCap

/-!
# Node 10.8: a visit after a cut, jointly with the past

`restart_int`: the event version of the restart with a bound that depends on the cut. `restart_visit`: given
any event read off the cut, a visit of an open set after the cut has at most the conditional probability.
`chordal_le`: an outer bound for the chordal law from the stage law.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin IGBlueprint.Lib.N10_7Fin

attribute [local instance] PathMeasurable.sph_borel

variable {k : ℝ} {w : Word} {S : PrefixStop}

/-- **An event read off the cut and the restarted path**, with a bound that depends on the stage. -/
theorem restart_int (hk : 0 < k) (hw : w.ordered) (hS : S.Valid) (hpos : ∀ a ∈ ES S, 0 < Tm S a)
    {A : Set Stage} (hA : MeasurableSet A) {P : Curve → Curve → Prop}
    (hAP : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → (a ∈ A ↔ P (cutM S a) (rpathAt w (Tm S) a))) {e : Stage → ℝ≥0∞}
    (he : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → chordal k (a.reword w (Tm S a)) {c | P (cutM S a) c} ≤ e a) :
    stageLaw k w (ES S ∩ A) ≤ ∫⁻ a in ES S, e a ∂stageLaw k w := by
  have := isProbabilityMeasure_stageLaw' hk hw
  have := N2_3.standardBorelSpace_stageCode
  set μ := stageLaw k w with hμ
  have hE := measurableSet_ES hS
  have hTm := measurable_Tm hS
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
  have hsec : ∀ᵐ a ∂μ, a ∈ ES S → rker k w (Tm S) a (Prod.mk (cutM S a) ⁻¹' Nn) = 0 := by
    have hj := joint_ES hk hw hS hpos hNnm
    rw [hNn0, eq_comm, lintegral_eq_zero_iff (hsecm hNnm)] at hj
    rw [← ae_restrict_iff' hE]
    filter_upwards [hj] with a h
    exact h
  have hD : MeasurableSet (g ⁻¹' {true}) := hg (measurableSet_singleton _)
  calc μ (ES S ∩ A) ≤ μ {a | a ∈ ES S ∧ pr a ∈ g ⁻¹' {true}} := by
        refine measure_mono_ae ?_
        filter_upwards [hφg] with a ha
        rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        show g (pr a) = true
        rw [← ha h1]
        exact decide_eq_true h2
    _ = ∫⁻ a in ES S, rker k w (Tm S) a (Prod.mk (cutM S a) ⁻¹' (g ⁻¹' {true})) ∂μ :=
        joint_ES hk hw hS hpos hD
    _ ≤ ∫⁻ a in ES S, e a ∂μ := by
        refine lintegral_mono_ae ?_
        refine (ae_restrict_iff' hE).2 ?_
        filter_upwards [hsec, he, ae_reword hk hw hTm hE hBT] with a h1 h2 h3 ha
        have h4 : Prod.mk (cutM S a) ⁻¹' (g ⁻¹' {true}) ⊆
            {c | P (cutM S a) c} ∪ Prod.mk (cutM S a) ⁻¹' Nn := by
          intro c hc
          by_cases h5 : ψ (cutM S a, c) = g (cutM S a, c)
          · left
            have h6 : ψ (cutM S a, c) = true := h5.trans hc
            exact of_decide_eq_true h6
          · exact Or.inr (subset_toMeasurable _ _ h5)
        refine (measure_mono h4).trans ((measure_union_le _ _).trans ?_)
        rw [h1 ha, add_zero, ← h3 ha]
        exact h2 ha

/-- The stages that visit an open set after the cut. -/
theorem measurableSet_visit (hS : S.Valid) {O : Set Sph} (hO : IsOpen O) :
    MeasurableSet {a : Stage | a ∈ Gd ∧ ∃ t : ℝ≥0, Tm S a < t ∧ (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ O} := by
  have hAe : {a : Stage | a ∈ Gd ∧ ∃ t : ℝ≥0, Tm S a < t ∧ (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ O} =
      Gd ∩ ⋃ q : ℚ, {a | Tm S a < (q : ℝ).toNNReal ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life ∧
      pt (a.η (q : ℝ).toNNReal) ∈ O} := by
    ext a
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    refine and_congr_right fun hG => ⟨?_, fun ⟨q, h⟩ => ⟨_, h⟩⟩
    rintro ⟨t, h1, h2, h3⟩
    have hη : Continuous a.η := N2_5.continuous_eta_of_generated (Gd.gst hG).1
    have h4 : ∀ᶠ u : ℝ≥0 in 𝓝 t, Tm S a < u ∧ (u : ℝ≥0∞) < a.life ∧ pt (a.η u) ∈ O :=
      (lt_mem_nhds h1).and ((ENNReal.continuous_coe.continuousAt.eventually_lt continuousAt_const h2).and
        ((OnePoint.continuous_coe.comp hη).continuousAt.eventually (hO.mem_nhds h3)))
    have h5 : ∀ᶠ x : ℝ in 𝓝 (t : ℝ), Tm S a < x.toNNReal ∧ ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life ∧
        pt (a.η x.toNNReal) ∈ O := by
      have := (continuous_real_toNNReal.tendsto (t : ℝ))
      rw [Real.toNNReal_coe] at this
      exact this.eventually h4
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 h5
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < t + ε by linarith)
    exact ⟨q, h6 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
  rw [hAe]
  refine measurableSet_Gd.inter (MeasurableSet.iUnion fun q => ?_)
  refine (measurableSet_lt (measurable_Tm hS) measurable_const).inter
    ((measurableSet_lt measurable_const PathMeasurable.measurable_life).inter ?_)
  exact (PathMeasurable.measurable_pt.comp (PathMeasurable.measurable_eta_at _)) hO.measurableSet

/-- **A visit of an open set after a cut**, jointly with an event read off the cut. -/
theorem restart_visit (hk : ordinary k) (hw : w.ready) (hS : S.Valid) (hpos : ∀ a ∈ ES S, 0 < Tm S a)
    {O : Set Sph} (hO : IsOpen O) {E : Set Stage} (hE : MeasurableSet E) {Q : Curve → Prop}
    (hEQ : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → (a ∈ E ↔ Q (cutM S a))) {e : ℝ≥0∞}
    (he : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → chordal k (a.reword w (Tm S a))
      {c | ∃ p ∈ c.trace, p ∈ closure half ∧ a.zipChart (Tm S a) p ∈ O} ≤ e) :
    stageLaw k w {a | a ∈ ES S ∧ a ∈ E ∧ ∃ t : ℝ≥0, Tm S a < t ∧ (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ O} ≤
      e * stageLaw k w (ES S ∩ E) := by
  have h := restart_int hk.1 hw.1 hS hpos (hE.inter (measurableSet_visit hS hO))
    (P := fun (x c : Curve) => Q x ∧ ∃ p ∈ c.trace, p ∈ closure half ∧ cz x p ∈ O)
    (e := E.indicator fun _ => e) ?_ ?_
  · refine (measure_mono fun a ha => ?_).trans (h.trans (le_of_eq ?_))
    · exact ⟨ha.1, ha.2.1, ha.1.1, ha.2.2⟩
    · rw [lintegral_indicator hE, Measure.restrict_restrict hE, setLIntegral_const, inter_comm]
  · filter_upwards [N8_2Fin.ae_stage hk hw, hEQ] with a hFa hQ haE
    have h1 := ES_spec hS haE
    have hc : cutM S a = a.segment (Tm S a) := by rw [cutM_eq haE.1, h1.2.2.1]
    have h2 := visit_iff hFa haE.1 (hpos a haE) h1.1 hO
    rw [rpathAt_congr w (T := fun _ => Tm S a) (T' := Tm S) rfl] at h2
    show (a ∈ E ∧ a ∈ Gd ∧ _) ↔ _
    refine and_congr (hQ haE) ?_
    rw [h2, hc]
    refine ⟨fun h => ?_, fun h => ⟨haE.1, ?_⟩⟩
    · obtain ⟨-, p, hp, hpc, hpO⟩ := h
      exact ⟨p, hp, hpc, by rw [cz_eq (Gd.gst haE.1) (hpos a haE) h1.1 hpc]; exact hpO⟩
    · obtain ⟨p, hp, hpc, hpO⟩ := h
      exact ⟨p, hp, hpc, by rw [cz_eq (Gd.gst haE.1) (hpos a haE) h1.1 hpc] at hpO; exact hpO⟩
  · filter_upwards [he, hEQ] with a ha hQ haE
    have h1 := ES_spec hS haE
    have hc : cutM S a = a.segment (Tm S a) := by rw [cutM_eq haE.1, h1.2.2.1]
    by_cases hq : Q (cutM S a)
    · rw [indicator_of_mem ((hQ haE).2 hq)]
      refine le_trans (measure_mono ?_) (ha haE)
      rintro c ⟨-, p, hp, hpc, hpO⟩
      refine ⟨p, hp, hpc, ?_⟩
      rw [hc, cz_eq (Gd.gst haE.1) (hpos a haE) h1.1 hpc] at hpO
      exact hpO
    · have : {c : Curve | Q (cutM S a) ∧ ∃ p ∈ c.trace, p ∈ closure half ∧ cz (cutM S a) p ∈ O} = ∅ :=
        eq_empty_of_forall_notMem fun c hc => hq hc.1
      rw [this, measure_empty]
      exact zero_le

/-- **An outer bound for the chordal law**: no measurability is asked of the set. -/
theorem chordal_le (hk : 0 < k) (hw : w.ordered) (B : Set Curve) :
    chordal k w B ≤ stageLaw k w {a | a.path ∈ B} := by
  have := isProbabilityMeasure_stageLaw' hk hw
  have := N2_3.standardBorelSpace_stageCode
  set μ := stageLaw k w with hμ
  set f : Stage → Curve := fun a => Curve.ofRaw (PathMeasurable.raw a) with hf
  have hfm : Measurable f := PathMeasurable.measurable_path'
  have hfe : ∀ᵐ a ∂μ, a.path = f a := by
    filter_upwards [ae_Gd hk hw] with a ha using Gd.path ha
  set M := toMeasurable μ {a | f a ∈ B} with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hdc : ∀ᵐ a ∂μ, N2_3.decode (N2_3.code a) = a := ae_decode_stage hk hw
  set ν := μ.map N2_3.code with hν
  have hνp : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff N2_3.measurable_code.aemeasurable).2 inferInstance
  have hDm := N2_3.measurable_decode hMm
  have e1 : chordal k w = ν.map (f ∘ N2_3.decode) := by
    rw [hν, Measure.map_map (hfm.comp N2_3.measurable_decode) N2_3.measurable_code]
    exact Measure.map_congr (by filter_upwards [hfe, hdc] with a h1 h2; rw [h1]; simp [h2])
  have e2 : (ν.restrict (N2_3.decode ⁻¹' M)ᶜ).map (f ∘ N2_3.decode) B = 0 := by
    have h := AeFactor.ae_map_of_ae (P := ν.restrict (N2_3.decode ⁻¹' M)ᶜ)
      (hfm.comp N2_3.measurable_decode) (p := fun c => c ∉ B) (by
        rw [ae_restrict_iff' hDm.compl]
        exact .of_forall fun x hx hxB => hx (subset_toMeasurable _ _ hxB))
    simpa using ae_iff.1 h
  calc chordal k w B = (ν.restrict (N2_3.decode ⁻¹' M)).map (f ∘ N2_3.decode) B +
        (ν.restrict (N2_3.decode ⁻¹' M)ᶜ).map (f ∘ N2_3.decode) B := by
        rw [e1, ← Measure.add_apply, ← Measure.map_add _ _ (hfm.comp N2_3.measurable_decode),
          Measure.restrict_add_restrict_compl hDm]
    _ ≤ (ν.restrict (N2_3.decode ⁻¹' M)).map (f ∘ N2_3.decode) univ := by
        rw [e2, add_zero]; exact measure_mono (subset_univ _)
    _ = μ M := by
        rw [Measure.map_apply (hfm.comp N2_3.measurable_decode) MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply MeasurableSet.univ, univ_inter, hν,
          Measure.map_apply N2_3.measurable_code hDm]
        refine measure_congr ?_
        filter_upwards [hdc] with a ha
        exact propext (by show N2_3.decode (N2_3.code a) ∈ M ↔ a ∈ M; rw [ha])
    _ = μ {a | f a ∈ B} := measure_toMeasurable _
    _ = μ {a | a.path ∈ B} := by
        refine measure_congr ?_
        filter_upwards [hfe] with a ha
        exact propext (by show f a ∈ B ↔ a.path ∈ B; rw [ha])

/-- Almost sure properties of the path, without measurability. -/
theorem ae_chordal' (hk : 0 < k) (hw : w.ordered) {Q : Curve → Prop} :
    (∀ᵐ c ∂chordal k w, Q c) ↔ ∀ᵐ a ∂stageLaw k w, Q a.path :=
  ⟨fun h => ae_of_ae_map (PathMeasurable.aemeasurable_path hk hw) h, fun h =>
    le_antisymm ((chordal_le hk hw _).trans h.le) zero_le⟩

end IGBlueprint.Lib.N10_8Fin
