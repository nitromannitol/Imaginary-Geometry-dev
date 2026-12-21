import IGBlueprint.Lib.N4_1SlabClockRead

/-! An adapted continuous slope frozen at the record time determines
its adapted, continuous stopped image-capacity clock. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE Zhan.Retarget
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {σ : Ω → ℝ≥0} {D : ℝ≥0 → Ω → ℝ}

def stoppedSquareClock (D : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ), D u.toNNReal ω^2

theorem stoppedSquareClock_read (hc : ∀ ω, Continuous (D · ω))
    (hf : ∀ t ω, D t ω=D (min t (σ ω)) ω) (t : ℝ≥0) (ω : Ω) :
    stoppedSquareClock D σ t ω =
      (∫ u in (0:ℝ)..t,D u.toNNReal ω^2)-((t:ℝ)-↑(min t (σ ω)))*D t ω^2 := by
  by_cases ht : t≤σ ω
  · simp [stoppedSquareClock,min_eq_left ht]
  · have hst := le_of_not_ge ht
    have hi : Continuous (fun u : ℝ => D u.toNNReal ω^2) := ((hc ω).comp continuous_real_toNNReal).pow 2
    have hs : (∫ u in (σ ω:ℝ)..(t:ℝ),D u.toNNReal ω^2)=((t:ℝ)-(σ ω:ℝ))*D t ω^2 := by
      calc
        _ = ∫ _u in (σ ω:ℝ)..(t:ℝ),D t ω^2 := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hu
          have hσu : σ ω≤u.toNNReal :=
            (Real.le_toNNReal_iff_coe_le ((σ ω).coe_nonneg.trans hu.1)).2 hu.1
          change D u.toNNReal ω^2=D t ω^2
          rw [hf u.toNNReal ω,hf t ω,min_eq_right hσu,min_eq_right hst]
        _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hi.intervalIntegrable 0 (σ ω:ℝ)) (hi.intervalIntegrable (σ ω:ℝ) t)
    rw [stoppedSquareClock,min_eq_right hst,←hsplit,hs]
    ring

theorem adapted_stoppedSquareClock (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω:WithTop ℝ≥0)))
    (hD : StronglyAdapted 𝓕 D) (hc : ∀ ω, Continuous (D · ω))
    (hf : ∀ t ω, D t ω=D (min t (σ ω)) ω) :
    StronglyAdapted 𝓕 (stoppedSquareClock D σ) ∧
    (∀ ω, Continuous (fun t => stoppedSquareClock D σ t ω)) ∧
    ∀ t ω, stoppedSquareClock D σ t ω=stoppedSquareClock D σ (min t (σ ω)) ω := by
  refine ⟨?_,?_,fun t ω => by simp [stoppedSquareClock,min_assoc]⟩
  · have hp : IsStronglyProgressive 𝓕 D := hD.isStronglyProgressive_of_continuous hc
    intro t
    have hI := stronglyMeasurable_integral_comp₂ hp hp (g := fun x : ℝ × ℝ => x.1^2) (by fun_prop) t
    have hcut : Measurable[𝓕 t] fun ω => ((min t (σ ω):ℝ≥0):ℝ) := by
      have h := ((isStoppingTime_const 𝓕 t).min hσ).measurable_of_le (i:=t) (fun ω => min_le_left _ _)
      have h' := NNReal.continuous_coe.measurable.comp h.untopA
      convert h' using 1
      funext ω
      change ((min t (σ ω):ℝ≥0):ℝ)=((min (t:WithTop ℝ≥0) (σ ω:WithTop ℝ≥0)).untopA:ℝ)
      rw [←WithTop.coe_min]
      rfl
    have he : Measurable[𝓕 t] (fun ω => (∫ u in (0:ℝ)..t,D u.toNNReal ω^2) -
        ((t:ℝ)-↑(min t (σ ω)))*D t ω^2) :=
      hI.measurable.sub ((measurable_const.sub hcut).mul ((hD t).measurable.pow_const 2))
    convert he.stronglyMeasurable using 1
    funext ω
    exact stoppedSquareClock_read hc hf t ω
  · intro ω
    have hi : Continuous (fun u : ℝ => D u.toNNReal ω^2) := ((hc ω).comp continuous_real_toNNReal).pow 2
    have hi' : Continuous (fun t : ℝ => ∫ u in (0:ℝ)..t,D u.toNNReal ω^2) :=
      intervalIntegral.continuous_primitive (μ := volume) (fun a b => hi.intervalIntegrable a b) 0
    exact hi'.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.adapted_stoppedSquareClock
