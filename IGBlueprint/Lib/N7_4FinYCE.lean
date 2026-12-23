import IGBlueprint.Lib.N10_7FinRst

/-!
# Node 7.4: the restart at an alive cut, for properties and for means

`restart_ae`: a property of the cut and of the restarted path which holds almost surely holds, for almost
every stage, for almost every path of the restarted word. `restart_lint`: the same for means. No measurability
in the pair (cut, path) is assumed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N10_6Fin IGBlueprint.Lib.N10_7Fin

attribute [local instance] PathMeasurable.sph_borel

variable {k : ℝ} {w : Word} {S : PrefixStop}

/-- The cut and the restarted path. -/
def cpr (w : Word) (S : PrefixStop) (a : Stage) : Curve × Curve := (cutM S a, rpathAt w (Tm S) a)

theorem measurable_cpr (hS : S.Valid) : Measurable (cpr w S) :=
  (measurable_cutM hS).prodMk (measurable_rpathAt w (measurable_Tm hS))

/-- Almost sure properties of the cut and the restarted path hold for the image law. -/
theorem ae_cpr (hk : 0 < k) (hw : w.ordered) (hS : S.Valid) {P : Curve × Curve → Prop}
    (h : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → P (cpr w S a)) :
    ∀ᵐ x ∂((stageLaw k w).restrict (ES S)).map (cpr w S), P x := by
  have := isProbabilityMeasure_stageLaw' hk hw
  have := N2_3.standardBorelSpace_stageCode
  have hE := measurableSet_ES hS
  have hdc : ∀ᵐ a ∂(stageLaw k w).restrict (ES S), N2_3.decode (N2_3.code a) = a :=
    ae_restrict_of_ae (ae_decode_stage hk hw)
  have hN := AeFactor.ae_map_code (P := (stageLaw k w).restrict (ES S)) N2_3.measurable_code
    N2_3.measurable_decode hdc ((ae_restrict_iff' hE).2 h)
  have h1 := AeFactor.ae_map_of_ae ((measurable_cpr (w := w) hS).comp N2_3.measurable_decode) (p := P) hN
  rwa [AeFactor.map_code N2_3.measurable_code N2_3.measurable_decode hdc (measurable_cpr hS)] at h1

/-- **An almost sure property of the cut and the restarted path.** -/
theorem restart_ae (hk : 0 < k) (hw : w.ordered) (hS : S.Valid) (hpos : ∀ a ∈ ES S, 0 < Tm S a)
    {P : Curve × Curve → Prop} (h : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → P (cpr w S a)) :
    ∀ᵐ a ∂stageLaw k w, a ∈ ES S → ∀ᵐ c ∂chordal k (a.reword w (Tm S a)), P (cutM S a, c) := by
  have := isProbabilityMeasure_stageLaw' hk hw
  have hE := measurableSet_ES hS
  have hTm := measurable_Tm hS
  have h1 := ae_cpr hk hw hS h
  set N := toMeasurable (((stageLaw k w).restrict (ES S)).map (cpr w S)) {x | ¬ P x} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : stageLaw k w {a | a ∈ ES S ∧ cpr w S a ∈ N} = 0 := by
    have h2 := ae_iff.1 h1
    rw [← measure_toMeasurable, Measure.map_apply (measurable_cpr hS) hNm,
      Measure.restrict_apply (measurable_cpr hS hNm)] at h2
    refine le_antisymm ((measure_mono ?_).trans h2.le) zero_le
    exact fun a ha => ⟨ha.2, ha.1⟩
  set κ : Kernel Stage Curve := ⟨rker k w (Tm S), measurable_rker hk w hTm⟩ with hκ
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun a => rker_univ_le k w _ a⟩⟩
  have hsecm : Measurable fun a => rker k w (Tm S) a (Prod.mk (cutM S a) ⁻¹' N) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ) (t := (fun p : Stage × Curve => (cutM S p.1, p.2)) ⁻¹' N)
      (((measurable_cutM hS).comp measurable_fst).prodMk measurable_snd hNm)
  have hj := joint_ES hk hw hS hpos hNm
  rw [show stageLaw k w {a | a ∈ ES S ∧ (cutM S a, rpathAt w (Tm S) a) ∈ N} = 0 from hN0, eq_comm,
    lintegral_eq_zero_iff hsecm] at hj
  have hj' := (ae_restrict_iff' hE).1 hj
  filter_upwards [hj', ae_reword hk hw hTm hE fun a ha => ⟨hpos a ha, (ES_spec hS ha).1⟩] with a h2 h3 ha
  rw [h3 ha, ae_iff]
  refine measure_mono_null (fun c hc => ?_) (h2 ha)
  exact subset_toMeasurable _ _ hc

/-- **Means over the restart.** -/
theorem restart_lint (hk : 0 < k) (hw : w.ordered) (hS : S.Valid) (hpos : ∀ a ∈ ES S, 0 < Tm S a)
    {Φ : Stage → ℝ≥0∞} (hΦ : AEMeasurable Φ (stageLaw k w)) {ψ : Curve × Curve → ℝ≥0∞}
    (h : ∀ᵐ a ∂stageLaw k w, a ∈ ES S → Φ a = ψ (cpr w S a)) :
    ∫⁻ a in ES S, Φ a ∂stageLaw k w =
      ∫⁻ a in ES S, ∫⁻ c, ψ (cutM S a, c) ∂chordal k (a.reword w (Tm S a)) ∂stageLaw k w := by
  have := isProbabilityMeasure_stageLaw' hk hw
  have := N2_3.standardBorelSpace_stageCode
  have hE := measurableSet_ES hS
  have hTm := measurable_Tm hS
  have hm := measurable_cpr (w := w) hS
  set μ := stageLaw k w with hμ
  have hdc : ∀ᵐ a ∂μ.restrict (ES S), N2_3.decode (N2_3.code a) = a :=
    ae_restrict_of_ae (ae_decode_stage hk hw)
  have hfac : ∀ᵐ a ∂μ.restrict (ES S), hΦ.mk Φ a = ψ (cpr w S a) := by
    rw [ae_restrict_iff' hE]
    filter_upwards [h, hΦ.ae_eq_mk] with a h1 h2 ha
    rw [← h2]; exact h1 ha
  have hψ : AEMeasurable ψ ((μ.restrict (ES S)).map (cpr w S)) := by
    have h1 := AeFactor.aemeasurable_of_factor (P := (μ.restrict (ES S)).map N2_3.code)
      (hm.comp N2_3.measurable_decode) (hΦ.measurable_mk.comp N2_3.measurable_decode) (ψ := ψ)
      (AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdc hfac)
    rwa [AeFactor.map_code N2_3.measurable_code N2_3.measurable_decode hdc hm] at h1
  set g := hψ.mk ψ with hg
  have hgm : Measurable g := hψ.measurable_mk
  have hge : ∀ᵐ a ∂μ, a ∈ ES S → ψ (cpr w S a) = g (cpr w S a) := by
    rw [← ae_restrict_iff' hE]
    exact ae_of_ae_map hm.aemeasurable hψ.ae_eq_mk
  set κ : Kernel Stage Curve := ⟨rker k w (Tm S), measurable_rker hk w hTm⟩ with hκ
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun a => rker_univ_le k w _ a⟩⟩
  have hcm : Measurable fun p : Stage × Curve => (cutM S p.1, p.2) :=
    ((measurable_cutM hS).comp measurable_fst).prodMk measurable_snd
  have hlaw : (μ.restrict (ES S)).map (cpr w S) =
      ((μ.restrict (ES S)) ⊗ₘ κ).map fun p : Stage × Curve => (cutM S p.1, p.2) := by
    ext D hD
    rw [Measure.map_apply hm hD, Measure.restrict_apply (hm hD), Measure.map_apply hcm hD,
      Measure.compProd_apply (hcm hD)]
    refine Eq.trans ?_ (joint_ES hk hw hS hpos hD)
    congr 1
    ext a
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  calc ∫⁻ a in ES S, Φ a ∂μ = ∫⁻ a in ES S, g (cpr w S a) ∂μ := by
        refine lintegral_congr_ae ((ae_restrict_iff' hE).2 ?_)
        filter_upwards [h, hge] with a h1 h2 ha
        rw [h1 ha, h2 ha]
    _ = ∫⁻ x, g x ∂(μ.restrict (ES S)).map (cpr w S) := (lintegral_map hgm hm).symm
    _ = ∫⁻ a in ES S, ∫⁻ c, g (cutM S a, c) ∂κ a ∂μ := by
        rw [hlaw, lintegral_map hgm hcm]
        exact Measure.lintegral_compProd (hgm.comp hcm)
    _ = _ := by
        refine lintegral_congr_ae ((ae_restrict_iff' hE).2 ?_)
        filter_upwards [restart_ae hk hw hS hpos (P := fun x => ψ x = g x) hge,
          ae_reword hk hw hTm hE fun a ha => ⟨hpos a ha, (ES_spec hS ha).1⟩] with a h1 h2 ha
        show ∫⁻ c, g (cutM S a, c) ∂rker k w (Tm S) a = _
        rw [← h2 ha]
        exact lintegral_congr_ae ((h1 ha).mono fun c hc => hc.symm)

end IGBlueprint.Lib.N7_4Fin
