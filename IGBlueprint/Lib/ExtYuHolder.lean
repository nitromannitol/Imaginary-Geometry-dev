import IGBlueprint.Lib.ExtYuAcross
import IGBlueprint.Lib.CondKernelAe
import IGBlueprint.Lib.N5_3FinHold

/-!
# The right line resamples the left one

`Arms.joint`: for two coupled lines, the joint law of the chords is the law of the left chord followed by
a draw of the right chord in the pockets.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region
open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C

theorem setLIntegral_condExpKernel {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {S A : Set Ω}
    (hS : MeasurableSet[m] S) (hA : MeasurableSet A) :
    ∫⁻ ω in S, condExpKernel P m ω A ∂P = P (S ∩ A) := by
  have hmeas : Measurable[m] fun ω => condExpKernel P m ω A := measurable_condExpKernel hA
  have h1 := congrArg (fun μ => μ (S ×ˢ A)) (compProd_trim_condExpKernel (μ := P) hm)
  have h2 : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) (Function.diag) := (measurable_id'' hm).prodMk measurable_id
  rw [@Measure.compProd_apply_prod Ω Ω m mΩ _ _ _ _ _ _ hS hA, setLIntegral_trim hm hmeas hS,
    Measure.map_apply h2 (hS.prod hA)] at h1
  exact h1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {κ ρ : ℝ} {w : Word} {h : Ω → HField} {u : ℂ → ℝ}
  {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {Bm : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {L R : Ω → ℝ≥0 → ℂ} {M : Curve → ℂ → ℝ}

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
/-- The code of the right line is measurable. -/
theorem Arms.exists_code (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) :
    AEMeasurable (fun ω => codeCurve (R ω)) P := by
  set Z := toMeasurable P {ω | ¬ Continuous (R ω)}
  have hZ : P Z = 0 := by
    show P (toMeasurable P {ω | ¬ Continuous (R ω)}) = 0
    rw [measure_toMeasurable]
    exact ae_iff.1 (A.pair.mono fun ω S => S.hR.1)
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  refine ⟨fun ω => codeCurve (if ω ∈ Z then fun _ => 0 else R ω), measurable_codeCurve (fun ω => ?_) fun t => ?_, ?_⟩
  · split_ifs with h1
    · exact continuous_const
    · by_contra h2
      exact h1 (subset_toMeasurable _ _ h2)
  · have : (fun ω => (if ω ∈ Z then fun _ => 0 else R ω) t) = fun ω => if ω ∈ Z then (0:ℂ) else R ω t := by
      funext ω; split_ifs <;> rfl
    rw [this]
    exact Measurable.ite hZm measurable_const (A.Rm t)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ] with ω h1
    rw [ite_eq_right h1]

/-- **The conditional law of the right chord.** -/
theorem Arms.holder (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) (hκ : 0 < κ) (hw : w.legal)
    (ht : (YuWays.tildeWord w ρ).legal) (hρ : -2 < ρ) (hxL : ∀ i, xL i ≤ 0) (hxR : ∀ j, 0 ≤ xR j)
    {Y : Ω → Curve} (hY : Measurable Y) (hYe : ∀ᵐ ω ∂P, Y ω = codeCurve (R ω)) :
    ∀ᵐ ω₀ ∂P, Good (codeCurve (L ω₀)) ∧ HolderLaw κ (YuWays.tildeWord w ρ) .right ρ (codeCurve (L ω₀))
      ((condExpKernel P (lineSigma L) ω₀).map Y) := by
  filter_upwards [A.pocket_law hκ hw ht hρ hxL hxR, CondKernelAe.ae_ae_condExpKernel (m := lineSigma L) hYe,
    A.pair] with ω₀ ⟨G, hG, hQ, hT, hlaw⟩ hYω hpair
  set Q := condExpKernel P (lineSigma L) ω₀ with hQd
  set c := codeCurve (L ω₀)
  obtain ⟨h1, h2⟩ := branches (L := L) hG hQ (fun ω hω => (hT ω hω).pair) A.Rm fun p hp hs => by
    obtain ⟨v, g1, g2, g3⟩ := hlaw p hp hs
    exact ⟨v, g1, g2, fun D hD hdep hD0 => ⟨(g3 D hD hdep hD0).1, (g3 D hD hdep hD0).2.2⟩⟩
  have hae : ∀ᵐ ω ∂Q, ω ∈ G := hQ
  have hb : ∀ p : Pocket, (fun ω => p.branch (codeCurve (R ω))) =ᵐ[Q] p.branch ∘ Y := fun p => by
    filter_upwards [hYω] with ω h3
    rw [Function.comp_apply, h3]
  refine ⟨hpair.good, (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance, ?_, fun p hp hs => ?_,
    fun n p hp hinj => ?_⟩
  · refine AeFactor.ae_map_of_ae hY ?_
    filter_upwards [hYω, hae] with ω h3 h4
    have S := (hT ω h4).pair
    rw [h3, codeCurve_proper S.hR]
    exact S.pasted
  · obtain ⟨v, h3, h4⟩ := h1 p hp hs
    exact ⟨v, h3, N3_2.law_factor hY h4 (hb p)⟩
  · refine N3_2.across_factor hY (fun i => ?_) (h2 n p hp hinj) fun i => hb (p i)
    obtain ⟨v, h3, h4⟩ := h1 (p i) (hp i).1 (hp i).2
    exact (N3_2.law_factor hY h4 (hb (p i))).1

/-- **The joint law of the two chords.** -/
theorem Arms.joint (A : Arms P κ ρ w h u xL ρL xR ρR 𝓕 W VL VR Bm ζ L R M) (hκ : ordinary κ) (hw : w.legal)
    (ht : (YuWays.tildeWord w ρ).legal) (hρ : -2 < ρ) (hxL : ∀ i, xL i ≤ 0) (hxR : ∀ j, 0 ≤ xR j)
    {B : Set Curve} (hB : MeasurableSet B) :
    AEMeasurable (fun c => holderDraw κ (YuWays.tildeWord w ρ) .right ρ c B) (chordal κ w) ∧
    ∀ S : Set Curve, MeasurableSet S →
      P {ω | codeCurve (L ω) ∈ S ∧ codeCurve (R ω) ∈ B} =
        ∫⁻ c in S, holderDraw κ (YuWays.tildeWord w ρ) .right ρ c B ∂chordal κ w := by
  have hYm := A.exists_code
  set Y := hYm.mk _
  have hY : Measurable Y := hYm.measurable_mk
  have hYe : ∀ᵐ ω ∂P, Y ω = codeCurve (R ω) := by filter_upwards [hYm.ae_eq_mk] with ω h1 using h1.symm
  have hC : Measurable fun ω => codeCurve (L ω) := measurable_codeCurve A.Lc A.Lm
  have hσ : lineSigma L ≤ mΩ := hC.comap_le
  have hdraw : ∀ᵐ ω ∂P, condExpKernel P (lineSigma L) ω (Y ⁻¹' B) =
      holderDraw κ (YuWays.tildeWord w ρ) .right ρ (codeCurve (L ω)) B := by
    filter_upwards [A.holder hκ.1 hw ht hρ hxL hxR hY hYe] with ω₀ ⟨h1, h2⟩
    have h3 : HolderLaw κ (YuWays.tildeWord w ρ) .right ρ (codeCurve (L ω₀))
        (holderDraw κ (YuWays.tildeWord w ρ) .right ρ (codeCurve (L ω₀))) := Classical.epsilon_spec ⟨_, h2⟩
    rw [holder_unique hκ h1 ht hρ h3, ← holder_unique hκ h1 ht hρ h2, Measure.map_apply hY hB]
  have hm : Measurable fun ω => condExpKernel P (lineSigma L) ω (Y ⁻¹' B) :=
    (measurable_condExpKernel (hY hB)).mono hσ le_rfl
  have hlaw := A.lawL.2
  have hae : AEMeasurable (fun c => holderDraw κ (YuWays.tildeWord w ρ) .right ρ c B) (chordal κ w) := by
    rw [← hlaw]
    exact AeFactor.aemeasurable_of_factor hC hm hdraw
  refine ⟨hae, fun S hS => ?_⟩
  have h1 : P {ω | codeCurve (L ω) ∈ S ∧ codeCurve (R ω) ∈ B} = P ((fun ω => codeCurve (L ω)) ⁻¹' S ∩ Y ⁻¹' B) := by
    refine measure_congr ?_
    filter_upwards [hYe] with ω h2
    refine propext ?_
    show _ ↔ codeCurve (L ω) ∈ S ∧ Y ω ∈ B
    rw [h2]
  have hae' : AEMeasurable (fun c => holderDraw κ (YuWays.tildeWord w ρ) .right ρ c B)
      ((P.restrict ((fun ω => codeCurve (L ω)) ⁻¹' S)).map fun ω => codeCurve (L ω)) := by
    rw [← Measure.restrict_map hC hS, hlaw]; exact hae.restrict
  rw [h1, ← setLIntegral_condExpKernel hσ ⟨S, hS, rfl⟩ (hY hB), ← hlaw, Measure.restrict_map hC hS,
    lintegral_map' hae' hC.aemeasurable]
  exact lintegral_congr_ae (ae_restrict_of_ae hdraw)

end IGBlueprint.Lib.ExtYu
