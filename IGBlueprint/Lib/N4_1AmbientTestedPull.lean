import IGBlueprint.Lib.N4_1AmbientTestedPoisson
import IGBlueprint.Lib.N4_1AmbientSpatialPull
import IGBlueprint.Lib.N4_1AmbientRealClock
import IGBlueprint.Lib.N4_1AmbientClockJoint
import IGBlueprint.Lib.N4_1AmbientSamplingUsual

/-! The tested image Poisson coefficient is read on every original
past slab using the deterministic conformal push of the test. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Adapt N2_2Ito Classical
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
    {s a : ℝ≥0 → Ω → ℝ≥0} {V D : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

theorem ambient_tested_poisson_nonpos {W : ℝ≥0 → Ω → ℝ} (σ : Ω → ℝ≥0) (φ : HTest)
    (ω : Ω) {u : ℝ} (hu : u≤0) :
    ambientTestedPoisson W σ φ ω u=ambientTestedPoisson W σ φ ω 0 := by
  unfold ambientTestedPoisson
  exact integral_congr_ae (ae_of_all _ fun z => by
    change -ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u*φ z = _
    rw [ambient_protected_coeff_nonpos z ω u hu])

theorem ambient_tested_poisson_cut {W : ℝ≥0 → Ω → ℝ} (σ : Ω → ℝ≥0) (φ : HTest)
    (ω : Ω) {u : ℝ} (hu : (σ ω:ℝ)<u) :
    ambientTestedPoisson W σ φ ω u=0 := by
  have h : ¬ ENNReal.ofReal u<(σ ω:ℝ≥0∞) := by
    rw [ENNReal.ofReal,ENNReal.coe_lt_coe]
    exact not_lt_of_ge (NNReal.le_toNNReal_of_coe_le hu.le)
  simp [ambientTestedPoisson,ambientProtectedCoeff,h]

theorem ambient_tested_poisson_joint {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable[F t] (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0))) (φ : HTest) :
    Measurable (fun p : Ω × ℝ => ambientTestedPoisson W σ φ p.1 p.2) := by
  have hWa : AdaptedBefore F (fun _ => ⊤) W := by
    intro u A hA
    have h : MeasurableSet[F u] {ω : Ω | (u:ℝ≥0∞)<⊤} := by
      convert (MeasurableSet.univ : MeasurableSet[F u] (univ:Set Ω)) using 1
      ext ω
      simp
    exact h.inter (hW u hA)
  have hp := ambient_protected_coeff_joint (G:=univ) hWa (fun ω _ => (hWc ω).continuousOn) MeasurableSet.univ hσ
  have h : Measurable (fun p : (Ω × ℝ) × ℂ =>
    (-ambientProtectedCoeff W (fun _ => ⊤) σ univ p.2 p.1.1 p.1.2)*φ p.2) :=
    (hp.comp (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))).neg.mul
      (φ.continuous.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem ambient_tested_pull_data
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u) (hs0 : ∀ ω, s 0 ω=0)
    (hsm : ∀ t, Measurable[F t] (s t)) (hsc : ∀ ω, Continuous (s · ω))
    (hV : ∀ t, Measurable[samplingFiltration ha ham t] (V t)) (hVc : ∀ ω, Continuous (V · ω))
    (hDm : ∀ t, Measurable[F t] (D t)) (hDc : ∀ ω, Continuous (D · ω))
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (φ φ' : HTest) {ψ : ℂ → ℂ} (hψ : Measurable ψ)
    (hpush : ∀ f, against f φ'=against (f ∘ ψ) φ) :
    let p := ambientTestedPoisson V (fun ω => s (σ ω) ω) φ'
    let b := fun ω u => p ω (ambientRealClock (s · ω) u)*D u.toNNReal ω
    Measurable (fun q : Ω × ℝ => b q.1 q.2) ∧
    ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun q => b q.2 (min q.1 (t:ℝ))) := by
  intro p b
  have hη := ambient_clock_stop_image ha ham hs hInv hσ
  haveI := ambient_sampling_right_continuous ha ham hs hInv
  have hp := ambient_tested_poisson_joint hV hVc hη φ'
  have hclock := ambient_clock_joint_measurable (fun t => (hsm t).mono (F.le t) le_rfl) hsc
  have hd := ambient_slope_joint_measurable (fun t => (hDm t).mono (F.le t) le_rfl) hDc
  refine ⟨(hp.comp (measurable_fst.prodMk hclock)).mul hd,fun t => ?_⟩
  letI : MeasurableSpace Ω := F t
  have hpull := ambient_spatial_pull_slab ha ham hs hInv hs0 hsm hsc hV hVc hσ t
  have hread (ω : Ω) (u : ℝ) : p ω (ambientRealClock (s · ω) u)=p ω (s u.toNNReal ω) := by
    by_cases hu : 0≤u
    · rw [ambientRealClock_nonneg _ hu]
    · rw [show ambientRealClock (s · ω) u=u from if_pos (lt_of_not_ge hu)]
      rw [show u.toNNReal=0 from Real.toNNReal_of_nonpos (le_of_not_ge hu),hs0,NNReal.coe_zero]
      exact ambient_tested_poisson_nonpos _ _ ω (le_of_not_ge hu)
  have hi : Measurable (fun p : (ℝ × Ω) × ℂ =>
      (-ambientProtectedCoeff V (fun _ => ⊤) (fun ω => s (σ ω) ω) univ (ψ p.2) p.1.2
        (s (min p.1.1 (t:ℝ)).toNNReal p.1.2))*φ p.2) :=
    (hpull.comp (measurable_fst.fst.prodMk ((hψ.comp measurable_snd).prodMk measurable_fst.snd))).neg.mul
      (φ.continuous.measurable.comp measurable_snd)
  have hi' := (hi.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hD' : Measurable (fun q : ℝ × Ω => D (min q.1 (t:ℝ)).toNNReal q.2) := by
    refine @N2_2Green.measurable_uncurry_of_rightCont Ω (F t)
      (fun u ω => D (min u (t:ℝ)).toNNReal ω) (fun u => ?_) (fun ω u => ?_)
    · exact (hDm _).mono (F.mono (Real.toNNReal_le_iff_le_coe.2 (min_le_right _ _))) le_rfl
    · exact ((hDc ω).comp (continuous_real_toNNReal.comp (continuous_id.min continuous_const))).continuousWithinAt
  have he : (fun q : ℝ × Ω => b q.2 (min q.1 (t:ℝ))) =
      (fun q : ℝ × Ω => (∫ z,(-ambientProtectedCoeff V (fun _ => ⊤) (fun ω => s (σ ω) ω) univ (ψ z) q.2
        (s (min q.1 (t:ℝ)).toNNReal q.2))*φ z)*D (min q.1 (t:ℝ)).toNNReal q.2) := by
    funext r
    change p r.2 (ambientRealClock (s · r.2) (min r.1 (t:ℝ)))*_ = _
    rw [hread]
    congr 1
    exact hpush (fun z => -ambientProtectedCoeff V (fun _ => ⊤) (fun ω => s (σ ω) ω) univ z r.2
      (s (min r.1 (t:ℝ)).toNNReal r.2))
  rw [he]
  exact hi'.mul hD'

end IGBlueprint.Lib.N4_1
