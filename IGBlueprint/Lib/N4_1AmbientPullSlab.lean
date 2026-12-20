import IGBlueprint.Lib.N4_1AmbientClockSigma
import IGBlueprint.Lib.N4_1AmbientClockJoint
import IGBlueprint.Lib.N4_1AmbientBoundedIntegrand
import IGBlueprint.Lib.N2_2Green3

/-! A right-continuous sampled coefficient has a jointly adapted pullback
through the genuine inverse-capacity sampling filtration. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE.Ito.GenCont
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
  {a s : ℝ≥0 → Ω → ℝ≥0} {D : ℝ≥0 → Ω → ℝ}

theorem ambient_pull_coeff_slab
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω))
    (hs : ∀ ω, StrictMono (s · ω)) (hInv : ∀ u ω, s (a u ω) ω=u)
    (hs0 : ∀ ω, s 0 ω=0) (hsc : ∀ ω, Continuous (s · ω))
    (hDm : ∀ t, Measurable[F t] (D t)) (hDc : ∀ ω, Continuous (D · ω))
    {p : Ω → ℝ → ℝ}
    (hp : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (samplingFiltration ha ham t)) _
      (fun q => p q.2 (min q.1 (t:ℝ))))
    (hpr : ∀ ω u, ContinuousWithinAt (p ω) (Ici u) u)
    (hp0 : ∀ ω u, u≤0 → p ω u=p ω 0) :
    ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun q => p q.2 (ambientRealClock (s · q.2) (min q.1 (t:ℝ)))*
        D (min q.1 (t:ℝ)).toNNReal q.2) := by
  let G := samplingFiltration ha ham
  have hprog : IsStronglyProgressive G (fun t : ℝ≥0 => fun ω => p ω t) := by
    intro t
    letI : MeasurableSpace Ω := G t
    have harg : @Measurable (Iic t × Ω) (ℝ × Ω) (Subtype.instMeasurableSpace.prod (G t)) ((borel ℝ).prod (G t))
        (fun q => ((q.1.val:ℝ),q.2)) :=
      (NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
    have h := (hp t).comp harg
    apply Measurable.stronglyMeasurable
    have he : (fun q : Iic t × Ω => p q.2 (q.1.val:ℝ)) =
        (fun q : Iic t × Ω => p q.2 (min (q.1.val:ℝ) (t:ℝ))) := by
      funext q
      rw [min_eq_left (NNReal.coe_le_coe.2 q.1.2)]
    rw [he]
    exact h
  have hfix (t : ℝ≥0) : Measurable[F t] fun ω => p ω (s t ω)*D t ω := by
    have hτ := isStoppingTime_const F t
    have hζ := ambient_clock_stop_image ha ham hs hInv hτ
    have hm := measurable_stoppedValue hprog hζ
    have he := ambient_clock_stop_sigma ha ham hs hInv hτ
    rw [IsStoppingTime.measurableSpace_const] at he
    rw [he] at hm
    exact hm.mul (hDm t)
  have hread (ω : Ω) (u : ℝ) : p ω (ambientRealClock (s · ω) u)=p ω (s u.toNNReal ω) := by
    by_cases hu : 0≤u
    · rw [ambientRealClock_nonneg _ hu]
    · rw [show ambientRealClock (s · ω) u=u from if_pos (lt_of_not_ge hu),
        hp0 ω u (le_of_not_ge hu),Real.toNNReal_of_nonpos (le_of_not_ge hu),hs0,NNReal.coe_zero]
  let g (u : ℝ) (ω : Ω) := p ω (s u.toNNReal ω)*D u.toNNReal ω
  have hrc (ω : Ω) (u : ℝ) : ContinuousWithinAt (g · ω) (Ici u) u := by
    have hc : Continuous (fun v : ℝ => (s v.toNNReal ω:ℝ)) :=
      NNReal.continuous_coe.comp ((hsc ω).comp continuous_real_toNNReal)
    have hm : Monotone (fun v : ℝ => (s v.toNNReal ω:ℝ)) := fun x y hxy =>
      NNReal.coe_le_coe.2 ((hs ω).monotone (Real.toNNReal_le_toNNReal hxy))
    exact ((hpr ω _).comp hc.continuousWithinAt (fun v hv => hm hv)).mul
      ((hDc ω).comp continuous_real_toNNReal).continuousWithinAt
  intro t
  have hmeas : @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun q => g (min q.1 (t:ℝ)) q.2) := by
    refine @measurable_uncurry_of_rightCont Ω (F t) (fun u ω => g (min u (t:ℝ)) ω)
      (fun u => ?_) (fun ω u => ?_)
    · exact (hfix (min u (t:ℝ)).toNNReal).mono
        (F.mono (Real.toNNReal_le_iff_le_coe.2 (min_le_right _ _))) le_rfl
    · exact (hrc ω _).comp (continuous_id.min continuous_const).continuousWithinAt
        (fun v hv => show min u (t:ℝ) ≤ min v (t:ℝ) from min_le_min_right _ hv)
  convert hmeas using 1
  funext q
  rw [hread]

end IGBlueprint.Lib.N4_1
