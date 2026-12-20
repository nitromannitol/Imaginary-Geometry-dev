import IGBlueprint.Lib.N21_1DiskIlimBound

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open InteractingSLE.Sec2.Assembly (enc)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The remaining covariance at a deterministic time is measurable in
the augmented filtration at that time, including terminal killed paths. -/
theorem adapted_diskVCov (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W) (t : ℝ≥0) (φ ψ : DiskTest) :
    Measurable[filt F P t] (diskVCov a.data.length X (fun ω => min (t:ℝ≥0∞) (X ω).life) φ ψ) := by
  have hGm : MeasurableSet {ω | radialValidityEvent a.data.length (X ω)} :=
    measurableSet_setOfPred.2 ((measurable_radialValidityEvent a.data.length).comp hs.2.1)
  have hGnull : P {ω | radialValidityEvent a.data.length (X ω)}ᶜ=0 := by
    exact ae_iff.1 (ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha))
  have hG : MeasurableSet[filt F P t] {ω | radialValidityEvent a.data.length (X ω)} := by
    have hh := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGm.compl hGnull t
    simpa using hh.compl
  have hP : Measurable[filt F P t] (fun ω => (X ω).past t) := (hs.2.2.2.1 t).mono (Ito.le_usualAugmentation F P t) le_rfl
  letI mT : MeasurableSpace Ω := filt F P t
  let Y (ω : Ω) := (X ω).past t
  have hY : Measurable Y := hP
  let K (φ : DiskTest) (p : Ω × ℝ) : ℝ := if radialValidityEvent a.data.length (X p.1) ∧ ENNReal.ofReal p.2<(Y p.1).2.2 then
      diskTestPoissonRead φ (enc (Y p.1).1,p.2.toNNReal) else 0
  have hKm (φ : DiskTest) : Measurable (K φ) := by
    unfold K
    exact Measurable.ite ((measurable_fst hG).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hY.snd.snd.comp measurable_fst)))
      ((measurable_diskTestPoissonRead φ).comp (((IGBlueprint.Lib.OneStrong.measurable_enc.comp hY.fst).comp measurable_fst).prodMk
        (continuous_real_toNNReal.measurable.comp measurable_snd))) measurable_const
  let I := Ioo (0:ℝ) (t:ℝ)
  have he (ω : Ω) (u : ℝ) (hu : u∈I) (φ : DiskTest) : diskIntegrand a.data.length X φ ω u=K φ (ω,u) := by
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2.le
    have hiff := radial_past_life_lt (r := X ω) hut
    have hcoe : ENNReal.ofReal u=(u.toNNReal:ℝ≥0∞) := rfl
    unfold diskIntegrand K Y
    simp only [Prod.fst,Prod.snd,hcoe,hiff,diskTestPoissonRead_past (hc ω) hut φ,diskTestPoissonRead_eq (hc ω)]
  have hI (ω : Ω) : below (fun _ : Ω => (t:ℝ≥0∞)) ω ∩ Ioi 0=I := by
    ext u
    simp only [below,mem_inter_iff,mem_ofPred_eq,mem_Ioi,mem_Ioo]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h2,(ENNReal.ofReal_lt_iff_lt_toReal h2.le ENNReal.coe_ne_top).1 h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ENNReal.coe_ne_top).2 h2,h1⟩
  have hEq : diskVCov a.data.length X (fun ω => min (t:ℝ≥0∞) (X ω).life) φ ψ=
      fun ω => greenCov D φ ψ-∫ u in I,K φ (ω,u)*K ψ (ω,u) := by
    funext ω
    rw [← diskVCov_clip (fun _ : Ω => (t:ℝ≥0∞)) φ ψ]
    unfold diskVCov
    rw [hI]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu => by rw [he ω u hu φ,he ω u hu ψ]
  have hM : Measurable (fun ω => ∫ u in I,K φ (ω,u)*K ψ (ω,u)) := by
    let L (p : Ω × ℝ) := K φ p*K ψ p
    have hL : Measurable L := (hKm φ).mul (hKm ψ)
    have h : (fun ω => ∫ u in I,L (ω,u))=fun ω => ∫ u,(univ ×ˢ I).indicator L (ω,u) := by
      funext ω
      rw [← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae (ae_of_all _ fun u => by simp [Set.indicator_apply,I])
    change Measurable (fun ω => ∫ u in I,L (ω,u))
    rw [h]
    exact ((hL.indicator (MeasurableSet.univ.prod measurableSet_Ioo)).stronglyMeasurable.integral_prod_right').measurable
  rw [hEq]
  exact measurable_const.sub hM

end IGBlueprint.Lib.N21_1Pair
