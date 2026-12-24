import IGBlueprint.Lib.N78_MzpWld
import IGBlueprint.Lib.N78_MzsCov

/-!
# Node 78.1, `cx_cond`: the covering, end

**`pointStep : PointStep`**, from the lemmas (`N78_Mzp.rect_meanL`, `link_geL`, `fibre_ge`); the second half is the proof of `N78_Mzp.lawGe`.
**`coverStepT : CoverStepT`**.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzs
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Mzp

attribute [-instance] IGBlueprint.curveTopology

/-- **The law of the fields, pair by pair, is at most a kernel whose mean is at most the law of the trials.** -/
theorem pointStep : PointStep := by
  intro F L₁ L₂ hL₁ hL₂ hF p P hp hP e κ _ hκ j sm sh hs hz h1 h2
  have := hP.1
  have := N56_3Fin.borel_curve
  have hS : NullMeasurableSet {x : DirectedPair | Same (pr x j) sm sh} P := null_same hP j sm sh
  have hM := trisL_null hL₁ hL₂ hp hP κ e j sm sh
  have mV := (piece_law (j := j) hp hP hκ hs hz h1 h2).1.mono_measure (Measure.restrict_mono (fun z (hz : z ∈ TrisL e j sm sh L₁ L₂) => hz.1) le_rfl)
  obtain ⟨Λ, i1, hΛ⟩ := expL_kernel hp hP j (near e j (!j)) sm sh (hL₁ (near e j (!j))) (hL₂ (near e j (!j)))
  obtain ⟨Θ, i2, b2, b3⟩ := rect_meanL hF hp hP j (near e j (!j)) (hL₁ _) (hL₂ _) sm sh hΛ
  refine ⟨hM, Θ, i2, b2, fun Φ hΦ => ?_⟩
  refine (rect_lintegral (κ := Λ) (η := Θ) ((rec_aem hP j sm).mono_measure Measure.restrict_le_self) b3 hΦ).symm.le.trans ?_
  obtain ⟨T, -, hT, hTe⟩ := hM.exists_measurable_superset_ae_eq
  set V := mV.mk _ with hVd
  have hV : Measurable V := mV.measurable_mk
  have f1 := (ae_restrict_iff'₀ hM).1 mV.ae_eq_mk
  have f2 : ∀ᵐ x ∂P, ∀ᵐ γ ∂κ x, ((x, γ) ∈ TrisL e j sm sh L₁ L₂ → val e j sm sh x γ = V (x, γ)) ∧ ((x, γ) ∈ T ↔ (x, γ) ∈ TrisL e j sm sh L₁ L₂) :=
    Measure.ae_ae_of_ae_compProd (f1.and (hTe.mono fun z hz => hz.to_iff))
  have e3 : ∫⁻ z in TrisL e j sm sh L₁ L₂, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) = ∫⁻ x, ∫⁻ γ in Prod.mk x ⁻¹' T, Φ (V (x, γ)) ∂κ x ∂P := by
    rw [lintegral_congr_ae (g := fun z => Φ (V z)) (mV.ae_eq_mk.mono fun z hz => congrArg Φ hz), ← Measure.restrict_congr_set hTe,
      ← lintegral_indicator hT, Measure.lintegral_compProd (f := T.indicator fun a => Φ (V a)) ((hΦ.comp hV).indicator hT)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator (measurable_prodMk_left hT)]
    rfl
  rw [e3]
  refine le_trans ?_ (setLIntegral_le_lintegral {x : DirectedPair | Same (pr x j) sm sh} _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem₀ hS, ae_restrict_of_ae f2, hΛ, ae_restrict_of_ae hκ, ae_restrict_of_ae (SeedM.ae_good p P hP),
    ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x hx a1 a2 a4 a5 a6
  refine fibre_ge (hV.comp measurable_prodMk_left) (measurable_prodMk_left hT) (a1.mono fun γ h h' => ?_) (fun B hB => ?_) hΦ
  · show (V (x, γ)).1 = _
    rw [← h.1 (h.2.1 h')]; rfl
  · rw [← a2 B hB]
    refine (link_geL (L₁ := L₁) (L₂ := L₂) hp a5 a6 hs hz ⟨h1, h2, hx⟩ B).trans ?_
    rw [← a4]
    refine measure_mono_ae (a1.mono fun γ h hγ => ?_)
    refine ⟨h.2.2 hγ.1, ?_⟩
    show (V (x, γ)).2 ∈ B
    rw [← h.1 hγ.1]; exact hγ.2

/-- **The covering** (`N78_Mzf.CoverStepS` for two different sides). -/
theorem coverStepT : CoverStepT := coverStepT_of pointStep

end IGBlueprint.Lib.N78_Mzs
