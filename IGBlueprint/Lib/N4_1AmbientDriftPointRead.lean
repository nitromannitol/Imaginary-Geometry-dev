import IGBlueprint.Lib.N4_1AmbientActualDrift

/-! Joint measurability and spatial integrability of the accumulated
point tilt correction. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {W C : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

def ambientPointDrift (W C : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (p : Ω × ℂ) : ℝ :=
  ∫ u in below (fun ω => (σ ω:ℝ≥0∞)) p.1∩Ioi 0,ambientActualDrift W C σ p.1 p.2 u

theorem ambient_point_drift_measurable
    (hW : ∀ t, Measurable[F t] (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (hC : ∀ t, Measurable (C t)) (hCc : ∀ ω, Continuous (C · ω))
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0))) (hσm : Measurable σ) :
    Measurable (ambientPointDrift W C σ) := by
  have h := ambient_actual_drift_joint hW hWc hC hCc hσ
  let S : Set ((Ω × ℂ) × ℝ) := {p | p.2∈below (fun ω => (σ ω:ℝ≥0∞)) p.1.1∩Ioi 0}
  have hS : MeasurableSet S :=
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      (measurable_coe_nnreal_ennreal.comp (hσm.comp measurable_fst.fst))).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hm : Measurable (fun p : (Ω × ℂ) × ℝ => ambientActualDrift W C σ p.1.1 p.1.2 p.2) :=
    h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have he : ambientPointDrift W C σ = fun p => ∫ u,S.indicator
      (fun p => ambientActualDrift W C σ p.1.1 p.1.2 p.2) (p,u) := by
    funext p
    unfold ambientPointDrift
    rw [← integral_indicator ((measurableSet_below _ _).inter measurableSet_Ioi)]
    rfl
  rw [he]
  exact ((hm.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem ambient_point_drift_bound (ω : Ω) (hW : Continuous (W · ω))
    {K : ℝ} (hK : 0≤K) (hC : Continuous (C · ω)) (hCK : ∀ t, |C t ω|≤K)
    {z : ℂ} (hz : z∈H) : |ambientPointDrift W C σ (ω,z)|≤K*z.im := by
  obtain ⟨hi,hb⟩ := ambient_actual_drift_L1 ω hW hK hC hCK hz
  unfold ambientPointDrift
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((?_ : _ ≤ _).trans hb)
  simp only [Real.norm_eq_abs]
  exact setIntegral_mono_set hi.abs (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ h => h.2)

end IGBlueprint.Lib.N4_1
