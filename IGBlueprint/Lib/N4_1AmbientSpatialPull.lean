import IGBlueprint.Lib.N4_1AmbientPastImage
import IGBlueprint.Lib.N4_1AmbientSpatialCoeff
import IGBlueprint.Lib.N4_1AmbientSampledPrefix

/-! The actual sampled point Poisson factor pulled back to the old
capacity is jointly adapted also in the spatial variable. The frozen
image prefix suffices at the closed read time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE QuantumZipper InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt Classical

theorem ambient_continuous_pk_joint {Ω : Type} {mΩ : MeasurableSpace Ω}
    {V : ℝ≥0 → Ω → ℝ} (hVm : ∀ t, Measurable (V t)) (hVc : ∀ ω, Continuous (V · ω)) :
    Measurable (fun p : ℝ × (ℂ × Ω) => pkW V (fun _ => ⊤) univ p.1 p.2) := by
  let F := Filtration.const ℝ≥0 mΩ le_rfl
  have hV : AdaptedBefore F (fun _ => ⊤) V := by
    intro t S hS
    have h : MeasurableSet {ω : Ω | (t:ℝ≥0∞)<⊤} := by simp
    exact h.inter (hVm t hS)
  have hc : ∀ ω∈(univ:Set Ω), ContinuousOn (V · ω) {t | (t:ℝ≥0∞)<⊤} :=
    fun ω _ => (hVc ω).continuousOn
  exact measurable_uncurry_of_rightCont
    (fun u => measurable_pkW_le (𝓖:=F) hc hV MeasurableSet.univ (Real.le_coe_toNNReal u))
    (fun p u => rightCont_pkW hc p u)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
    {s a : ℝ≥0 → Ω → ℝ≥0} {V : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

theorem ambient_spatial_pull_fixed
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u) (hsm : ∀ t, Measurable[F t] (s t))
    (hV : ∀ t, Measurable[samplingFiltration ha ham t] (V t))
    (hVc : ∀ ω, Continuous (V · ω))
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0))) (t : ℝ≥0) :
    @Measurable (ℂ × Ω) ℝ ((borel ℂ).prod (F t)) _
      (fun p => ambientProtectedCoeff V (fun _ => ⊤) (fun ω => s (σ ω) ω) univ p.1 p.2 (s t p.2)) := by
  classical
  let V' (u : ℝ≥0) (ω : Ω) := V (min u (s t ω)) ω
  letI : MeasurableSpace Ω := F t
  have hV' := ambient_sampled_prefix_adapted ha ham hs hInv hV hVc t
  have hc' (ω : Ω) : Continuous (V' · ω) := (hVc ω).comp (continuous_id.min continuous_const)
  have hpk := (ambient_continuous_pk_joint hV' hc').comp
    (((NNReal.continuous_coe.measurable.comp (hsm t)).comp measurable_snd).prodMk measurable_id)
  have hcut : MeasurableSet {p : ℂ × Ω | (t:WithTop ℝ≥0)<(σ p.2:WithTop ℝ≥0)} :=
    (hσ.measurableSet_gt t).preimage measurable_snd
  have h : @Measurable (ℂ × Ω) ℝ ((borel ℂ).prod (F t)) _ (fun p : ℂ × Ω => if (t:WithTop ℝ≥0)<(σ p.2:WithTop ℝ≥0) then
      pkW V' (fun _ => ⊤) univ (s t p.2) p else 0) :=
    Measurable.ite hcut hpk measurable_const
  convert h using 1
  funext p
  have he : ENNReal.ofReal (s t p.2:ℝ)<(s (σ p.2) p.2:ℝ≥0∞) ↔ t<σ p.2 := by
    rw [ENNReal.ofReal_coe_nnreal,ENNReal.coe_lt_coe,(hs p.2).lt_iff_lt]
  simp only [ambientProtectedCoeff,mem_univ,true_and,he,WithTop.coe_lt_coe]
  by_cases ht : t<σ p.2
  · simp only [ht,ite_true,pkW,mem_univ,ENNReal.ofReal_coe_nnreal,ENNReal.coe_lt_top,true_and,
      max_eq_left (s t p.2).coe_nonneg]
    by_cases hz : p.1∈H
    · simp only [hz,ite_true]
      apply ambient_pk_closed_congr ((hVc p.2).comp continuous_real_toNNReal)
        ((hc' p.2).comp continuous_real_toNNReal) hz (s t p.2).coe_nonneg le_rfl
      intro u hu
      change V u.toNNReal p.2=V (min u.toNNReal (s t p.2)) p.2
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu.2)]
    · simp [hz]
  · simp [ht]

theorem ambient_spatial_pull_slab
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u) (hs0 : ∀ ω, s 0 ω=0)
    (hsm : ∀ t, Measurable[F t] (s t)) (hsc : ∀ ω, Continuous (s · ω))
    (hV : ∀ t, Measurable[samplingFiltration ha ham t] (V t))
    (hVc : ∀ ω, Continuous (V · ω))
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0))) (t : ℝ≥0) :
    @Measurable (ℝ × (ℂ × Ω)) ℝ ((borel ℝ).prod ((borel ℂ).prod (F t))) _
      (fun p => ambientProtectedCoeff V (fun _ => ⊤) (fun ω => s (σ ω) ω) univ p.2.1 p.2.2
        (s (min p.1 (t:ℝ)).toNNReal p.2.2)) := by
  let p (z : ℂ) (ω : Ω) := ambientProtectedCoeff V (fun _ => ⊤) (fun ω => s (σ ω) ω) univ z ω
  refine @measurable_uncurry_of_rightCont (ℂ × Ω) ((borel ℂ).prod (F t))
    (fun u q => p q.1 q.2 (s (min u (t:ℝ)).toNNReal q.2)) (fun u => ?_) (fun q u => ?_)
  · let r := (min u (t:ℝ)).toNNReal
    have hr : r≤t := Real.toNNReal_le_iff_le_coe.2 (min_le_right _ _)
    exact (ambient_spatial_pull_fixed ha ham hs hInv hsm hV hVc hσ r).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (F.mono hr))) le_rfl
  · have hrc := ambient_protected_coeff_rightCont
      (σ:=fun ω => s (σ ω) ω) (ζ:=fun _ => (⊤:ℝ≥0∞)) (G:=univ)
      (fun ω _ => (hVc ω).continuousOn) q.1 q.2
    let f (v : ℝ) := (s (min v (t:ℝ)).toNNReal q.2:ℝ)
    have hfc : Continuous f := NNReal.continuous_coe.comp ((hsc q.2).comp
      (continuous_real_toNNReal.comp (continuous_id.min continuous_const)))
    have hfm : Monotone f := fun v w hvw => NNReal.coe_le_coe.2
      ((hs q.2).monotone (Real.toNNReal_le_toNNReal (min_le_min_right _ hvw)))
    exact (hrc (f u)).comp hfc.continuousWithinAt (fun v hv => hfm hv)

end IGBlueprint.Lib.N4_1
