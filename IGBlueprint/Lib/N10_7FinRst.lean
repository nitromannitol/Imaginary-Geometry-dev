import IGBlueprint.Lib.N10_7FinZip
import IGBlueprint.Lib.N10_6FinRst
import IGBlueprint.Lib.N8_2FinCutL
import IGBlueprint.Lib.N8_1FinHit

/-!
# Node 10.7: events after a cut

`restart_le`: an event of the stage that is almost surely read off the cut and the restarted path is at
most as likely as the largest of its conditional probabilities. `restart_open`: the case of a visit of an
open set after the cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open InteractingSLE (IsGeneratingTrace)
open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N8_2Fin (Pre Cuts rpath_cuts)

attribute [local instance] PathMeasurable.sph_borel

variable {k : ℝ} {w : Word} {S : PrefixStop}

/-- **An event read off the cut and the restarted path.** -/
theorem restart_le (hk : 0 < k) (hw : w.ordered) (hS : S.Valid) (hpos : ∀ a ∈ ES S, 0 < Tm S a)
    {A : Set Stage} (hA : MeasurableSet A) {P : Curve → Curve → Prop}
    (hAP : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → (a ∈ A ↔ P (cutM S a) (rpathAt w (Tm S) a))) {e : ℝ≥0∞}
    (he : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → chordal k (a.reword w (Tm S a)) {c | P (cutM S a) c} ≤ e) :
    stageLaw k w (ES S ∩ A) ≤ e := by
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
    _ ≤ ∫⁻ _ in ES S, e ∂μ := by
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
    _ ≤ e := by
        rw [setLIntegral_const]
        exact mul_le_of_le_one_right' prob_le_one

/-! ### The chart of a cut -/

/-- The chart read off an initial part. -/
def cz (x : Curve) : SphereMap :=
  if h : ∃ p : Stage × ℝ≥0, p.1 ∈ GSt ∧ 0 < p.2 ∧ (p.2 : ℝ≥0∞) < p.1.life ∧ p.1.segment p.2 = x then
    h.choose.1.zipChart h.choose.2 else id

theorem zip_eq_uz {a : Stage} (ha : a ∈ GSt) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) :
    EqOn (a.zipChart t) (N6_3Inv.uzChart a.toDrive.realDriver t) (closure half) := by
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, -⟩ := N4_6Zip.exists_global_prefix ha.1 ha.2.1 ha.2.2 ht
  have hZ := N4_6Zip.zipChart_of_global ht0 hγ hV hV0 hr hVE
  rw [uzChart_congr (W' := V) (fun z _ => (congrFun (InteractingSLE.fwdMapInv_eq_of_eqOn t.coe_nonneg hr hVE) z).symm)]
  exact hZ.2

theorem cz_eq {a : Stage} (ha : a ∈ GSt) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) :
    EqOn (cz (a.segment t)) (a.zipChart t) (closure half) := by
  have h : ∃ p : Stage × ℝ≥0, p.1 ∈ GSt ∧ 0 < p.2 ∧ (p.2 : ℝ≥0∞) < p.1.life ∧
    p.1.segment p.2 = a.segment t := ⟨(a, t), ha, ht0, ht, rfl⟩
  unfold cz
  rw [dite_eq_left h]
  obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
  set b := h.choose.1
  set u := h.choose.2
  obtain ⟨hut, hW⟩ := seg_det h1 ha h3 ht h4
  intro p hp
  rw [zip_eq_uz h1 h2 h3 hp, zip_eq_uz ha ht0 ht hp, hut]
  rw [hut] at hW
  exact congrFun (uzChart_congr (QuantumZipper.RegCont.fwdMapInv_congr (contRD h1) (zeroRD h1) (contRD ha)
    (zeroRD ha) hW ⟨t.2, le_rfl⟩)) p

/-- The points of the path near its end are values before the lifetime. -/
theorem near_end {a : Stage} (hg : a.generated) (hl : 0 < a.life) {O : Set Sph} (hO : IsOpen O)
    (h : a.path.finish ∈ O) : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ O := by
  rw [N6_3Fin.path_finish_eq hg] at h
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
  by_cases hlt : a.life = ⊤
  · have h1 : a.endPoint = pole := by unfold Stage.endPoint; rw [ite_eq_left hlt]
    rw [h1] at h
    obtain ⟨t, ht⟩ := ((hg.2.2.2 hlt).eventually (hO.mem_nhds h)).exists
    exact ⟨t, by rw [hlt]; exact ENNReal.coe_lt_top, ht⟩
  · have h1 : a.endPoint = pt (a.η a.life.toNNReal) := by unfold Stage.endPoint; rw [ite_eq_right hlt]
    rw [h1] at h
    have h2 : 0 < a.life.toNNReal := ENNReal.toNNReal_pos hl.ne' hlt
    have h3 : Tendsto (fun t => pt (a.η t)) (𝓝[<] a.life.toNNReal) (𝓝 (pt (a.η a.life.toNNReal))) :=
      ((OnePoint.continuous_coe.comp hη).tendsto _).mono_left nhdsWithin_le_nhds
    have hne : (𝓝[<] a.life.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h2⟩
    obtain ⟨t, h4, h5⟩ := ((h3.eventually (hO.mem_nhds h)).and self_mem_nhdsWithin).exists
    exact ⟨t, by rw [← ENNReal.coe_toNNReal hlt]; exact_mod_cast h5, h4⟩

/-- **A visit of an open set after a time**, seen in the chart at that time. -/
theorem visit_iff {a : Stage} (hF : Facts w a) (hG : a ∈ Gd) {T : ℝ≥0} (hT0 : 0 < T)
    (hT : (T : ℝ≥0∞) < a.life) {O : Set Sph} (hO : IsOpen O) :
    (∃ t : ℝ≥0, T < t ∧ (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ O) ↔
      ∃ p ∈ (rpathAt w (fun _ => T) a).trace, p ∈ closure half ∧ a.zipChart T p ∈ O := by
  have hP := Pre.of_facts hF
  obtain ⟨d, hd⟩ := hP.exists_cuts hT0 hT
  have e1 : rpathAt w (fun _ => T) a = d.path := by
    rw [rpathAt_eq_rpath w T (Gd.cont hG)]; exact rpath_cuts hF hd
  rw [e1]
  have hdl : 0 < d.life := by rw [hd.life]; exact tsub_pos_of_lt hT
  obtain ⟨c, hc, hcW, hcη⟩ := hP.exists_full
  obtain ⟨c', hc', hcW', hcη'⟩ := hd.pre.exists_full
  obtain ⟨e, he, heW, heη⟩ := N8_2Fin.exists_rest hc hT0
  have hce : c'.η = e.η := by
    have hW : c'.W = e.W := by rw [hcW', hd.drv, heW, hcW]
    have h1 : IsGeneratingTrace c'.W ⊤ c'.η := hc'.2.1 ▸ hc'.1.1
    have h2 : IsGeneratingTrace e.W ⊤ e.η := he.2.1 ▸ he.1.1
    rw [← ctrace_eq (b := ⟨e.W, fun _ _ _ => 0, ⊤⟩) he.2.2.1.1 he.2.2.2 h2 rfl rfl,
      ← ctrace_eq (b := ⟨e.W, fun _ _ _ => 0, ⊤⟩) hc'.2.2.1.1 hc'.2.2.2 h1 hW.symm rfl]
  have hadd : ∀ v : ℝ≥0, (v : ℝ≥0∞) < d.life ↔ ((T + v : ℝ≥0) : ℝ≥0∞) < a.life := by
    intro v
    rw [hd.life, ENNReal.coe_add, add_comm]
    exact lt_tsub_iff_right
  have hkey : ∀ v : ℝ≥0, (v : ℝ≥0∞) < d.life → pt (a.η (T + v)) = a.zipChart T (pt (d.η v)) := by
    intro v hv
    rw [← hcη _ ((hadd v).1 hv).le, heη, ← hcη' v hv.le, hce, N8_2Fin.zip_W hcW]
  have hmem : ∀ v : ℝ≥0, (v : ℝ≥0∞) < d.life → pt (d.η v) ∈ d.path.trace := fun v _ =>
    N4_5Q.mem_finiteTrace hd.pre.gen v
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    have e2 : T + (t - T) = t := add_tsub_cancel_of_le h1.le
    have h4 : ((t - T : ℝ≥0) : ℝ≥0∞) < d.life := (hadd _).2 (by rw [e2]; exact h2)
    refine ⟨pt (d.η (t - T)), hmem _ h4, hd.tail.1 (hmem _ h4), ?_⟩
    rw [← hkey _ h4, e2]
    exact h3
  · rintro ⟨p, hp, hpc, hpO⟩
    obtain ⟨O', hO', hOO⟩ := _root_.continuousOn_iff'.1 hd.cont O hO
    have h5 : p ∈ O' := by
      have : p ∈ a.zipChart T ⁻¹' O ∩ closure half := ⟨hpO, hpc⟩
      rw [hOO] at this; exact this.1
    have h6 : ∃ v : ℝ≥0, (v : ℝ≥0∞) < d.life ∧ pt (d.η v) ∈ O' := by
      by_cases hf : d.path.finish = p
      · exact near_end hd.pre.gen hdl hO' (hf ▸ h5)
      · obtain ⟨v, hv, e⟩ := N8_1Fin.mem_trace_path hd.pre.gen hp hf
        exact ⟨v, hv, e ▸ h5⟩
    obtain ⟨v, hv, hvO⟩ := h6
    have h7 : a.zipChart T (pt (d.η v)) ∈ O := by
      have : pt (d.η v) ∈ O' ∩ closure half := ⟨hvO, hd.tail.1 (hmem v hv)⟩
      rw [← hOO] at this
      exact this.1
    rw [← hkey v hv] at h7
    -- the time `T` itself is approximated from above
    have hη : Continuous a.η := N2_5.continuous_eta_of_generated hF.gen
    have h8 : Tendsto (fun t => pt (a.η t)) (𝓝[>] (T + v)) (𝓝 (pt (a.η (T + v)))) :=
      ((OnePoint.continuous_coe.comp hη).tendsto _).mono_left nhdsWithin_le_nhds
    have h9 : ∀ᶠ t : ℝ≥0 in 𝓝[>] (T + v), (t : ℝ≥0∞) < a.life :=
      nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually_lt continuousAt_const ((hadd v).1 hv))
    obtain ⟨t, ⟨h10, h11⟩, h12⟩ :=
      (((h8.eventually (hO.mem_nhds h7)).and h9).and self_mem_nhdsWithin).exists
    exact ⟨t, lt_of_le_of_lt (le_add_of_nonneg_right zero_le) h12, h11, h10⟩

/-- **A visit of an open set after a cut.** -/
theorem restart_open (hk : ordinary k) (hw : w.ready) (hS : S.Valid) (hpos : ∀ a ∈ ES S, 0 < Tm S a)
    {O : Set Sph} (hO : IsOpen O) {e : ℝ≥0∞}
    (he : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → chordal k (a.reword w (Tm S a))
      {c | ∃ p ∈ c.trace, p ∈ closure half ∧ a.zipChart (Tm S a) p ∈ O} ≤ e) :
    stageLaw k w {a | a ∈ ES S ∧ ∃ t : ℝ≥0, Tm S a < t ∧ (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ O} ≤ e := by
  set A : Set Stage := {a | a ∈ Gd ∧ ∃ t : ℝ≥0, Tm S a < t ∧ (t : ℝ≥0∞) < a.life ∧ pt (a.η t) ∈ O} with hA
  have hAe : A = Gd ∩ ⋃ q : ℚ, {a | Tm S a < (q : ℝ).toNNReal ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life ∧
      pt (a.η (q : ℝ).toNNReal) ∈ O} := by
    ext a
    simp only [hA, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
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
  have hAm : MeasurableSet A := by
    rw [hAe]
    refine measurableSet_Gd.inter (MeasurableSet.iUnion fun q => ?_)
    refine (measurableSet_lt (measurable_Tm hS) measurable_const).inter
      ((measurableSet_lt measurable_const PathMeasurable.measurable_life).inter ?_)
    exact (PathMeasurable.measurable_pt.comp (PathMeasurable.measurable_eta_at _)) hO.measurableSet
  have hw' := hw.1
  have hF := N8_2Fin.ae_stage hk hw
  have h := restart_le hk.1 hw' hS hpos hAm
    (P := fun x c => ∃ p ∈ c.trace, p ∈ closure half ∧ cz x p ∈ O) (e := e) ?_ ?_
  · refine le_trans (measure_mono fun a ha => ?_) h
    exact ⟨ha.1, ha.1.1, ha.2⟩
  · filter_upwards [hF] with a hFa haE
    have h1 := (ES_spec hS haE)
    have hc : cutM S a = a.segment (Tm S a) := by rw [cutM_eq haE.1, h1.2.2.1]
    have h2 := visit_iff hFa haE.1 (hpos a haE) h1.1 hO
    rw [rpathAt_congr w (T := fun _ => Tm S a) (T' := Tm S) rfl] at h2
    show (a ∈ Gd ∧ _) ↔ _
    rw [h2, hc]
    refine ⟨fun h => ?_, fun h => ⟨haE.1, ?_⟩⟩
    · obtain ⟨-, p, hp, hpc, hpO⟩ := h
      exact ⟨p, hp, hpc, by rw [cz_eq (Gd.gst haE.1) (hpos a haE) h1.1 hpc]; exact hpO⟩
    · obtain ⟨p, hp, hpc, hpO⟩ := h
      exact ⟨p, hp, hpc, by rw [cz_eq (Gd.gst haE.1) (hpos a haE) h1.1 hpc] at hpO; exact hpO⟩
  · filter_upwards [he] with a ha haE
    have h1 := (ES_spec hS haE)
    have hc : cutM S a = a.segment (Tm S a) := by rw [cutM_eq haE.1, h1.2.2.1]
    refine le_trans (measure_mono ?_) (ha haE)
    rintro c ⟨p, hp, hpc, hpO⟩
    refine ⟨p, hp, hpc, ?_⟩
    rw [hc, cz_eq (Gd.gst haE.1) (hpos a haE) h1.1 hpc] at hpO
    exact hpO

/-! ### The first exit of a ball -/

theorem mem_seg {a : Stage} (hg : a.generated) {t : ℝ≥0} {p : Sph} :
    p ∈ (a.segment t).trace ↔ ∃ s ≤ t, pt (a.η s) = p := by
  rw [N8_2Fin.segment_raw (N2_5.continuous_eta_of_generated hg), N4_1.trace_ofRaw]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨((t : ℝ) * u).toNNReal, ?_, rfl⟩
    exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.2 u.2.2)
  · rintro ⟨s, hs, rfl⟩
    rcases eq_or_ne t 0 with h | h
    · refine ⟨0, ?_⟩
      show pt (a.η ((t : ℝ) * ((0 : unitInterval) : ℝ)).toNNReal) = _
      rw [h] at hs
      rw [Icc.coe_zero, mul_zero, Real.toNNReal_zero, le_antisymm hs zero_le]
    · have ht : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 h
      refine ⟨⟨(s : ℝ) / t, by positivity, (div_le_one ht).2 (by exact_mod_cast hs)⟩, ?_⟩
      show pt (a.η ((t : ℝ) * ((s : ℝ) / t)).toNNReal) = _
      rw [mul_div_cancel₀ _ ht.ne', Real.toNNReal_coe]

/-- The cut at the first exit of the ball of radius `ρ`. -/
abbrev exitS (ρ : ℝ) : PrefixStop := N4_6ClosedHit.closedHit (N8_3Fin.farSet ρ)

theorem exitS_valid (ρ : ℝ) : (exitS ρ).Valid := N4_6ClosedHit.closedHit_valid (N8_3Fin.isClosed_farSet ρ)

/-- **The first exit.** -/
theorem exit_spec {ρ : ℝ} (hρ : 0 < ρ) {a : Stage} (ha : a ∈ ES (exitS ρ)) :
    0 < Tm (exitS ρ) a ∧ (∀ s < Tm (exitS ρ) a, ‖a.η s‖ < ρ) ∧ ‖a.η (Tm (exitS ρ) a)‖ = ρ := by
  have hS := exitS_valid ρ
  obtain ⟨h1, h2, h3, h4⟩ := ES_spec hS ha
  have hg := (Gd.gst ha.1).1
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
  set T := Tm (exitS ρ) a with hT
  have hlt : ∀ s < T, ‖a.η s‖ < ρ := by
    intro s hs
    by_contra hn
    have h5 := (of_hit hS ha.1 (u := s) ((ENNReal.coe_lt_coe.2 hs).trans h1) (not_disjoint_iff.2
      ⟨pt (a.η s), (mem_seg hg).2 ⟨s, le_rfl, rfl⟩, N8_3Fin.pt_mem_farSet.2 (not_lt.1 hn)⟩)).2.2
    rw [h4] at h5
    exact absurd (ENNReal.coe_le_coe.1 h5) (not_le.2 hs)
  have hge : ρ ≤ ‖a.η T‖ := by
    have h5 := (later_hit hS ha (u := T) le_rfl).1
    obtain ⟨p, hp, hpf⟩ := not_disjoint_iff.1 h5
    obtain ⟨s, hs, rfl⟩ := (mem_seg hg).1 hp
    have h6 := N8_3Fin.pt_mem_farSet.1 hpf
    rcases hs.lt_or_eq with h | h
    · exact absurd (hlt s h) (not_lt.2 h6)
    · rwa [← h]
  have hT0 : 0 < T := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hg.1.1, norm_zero] at hge
    linarith
  refine ⟨hT0, hlt, le_antisymm ?_ hge⟩
  have hne : (𝓝[Iio T] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
  exact le_of_tendsto (x := 𝓝[Iio T] T) (((continuous_norm.comp hη).tendsto T).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Iio T) fun s hs => (hlt s hs).le)

end IGBlueprint.Lib.N10_7Fin
