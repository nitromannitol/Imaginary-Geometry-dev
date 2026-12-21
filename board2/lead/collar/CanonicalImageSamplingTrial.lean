import IGBlueprint.Lib.N4_1ProtectedStoppedControls
import IGBlueprint.Lib.N4_1LocalChartRepresentation
import IGBlueprint.Lib.N4_1ImageRecord

/-! The finite stopped image horizon is a stopping time in the
inverse-capacity filtration. Every continuous old-clock scalar read
can be sampled there without using a measurable choice of geometry. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open InteractingSLE Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {σ : Ω → ℝ≥0} {D I : ℝ≥0 → Ω → ℝ}

def extendedRecordClock (I : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (ω : Ω) (t : ℝ≥0) : ℝ :=
  I t ω+((t:ℝ)-↑(min t (σ ω)))

set_option maxHeartbeats 500000 in
theorem canonical_image_sampling
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω:WithTop ℝ≥0)))
    (hD : ∀ ω, Continuous (D · ω)) (hI : StoppedScalarRead 𝓕 σ I)
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    {c K : ℝ} (hc : 0<c) (hc1 : c≤1) (hK : 0≤K)
    (hs : ∀ ω t, t≤σ ω → c≤D t ω^2 ∧ D t ω^2≤K)
    (hτ : ∀ u, IsStoppingTime 𝓕 (invClock (extendedRecordClock I σ) u))
    (hm : ∀ u v, u≤v → ∀ ω, invClock (extendedRecordClock I σ) u ω ≤ invClock (extendedRecordClock I σ) v ω) :
    let J := extendedRecordClock I σ
    IsStoppingTime (Zhan.Retarget.timeChangeFilt 𝓕 hτ hm)
      (fun ω => ((I (σ ω) ω).toNNReal:WithTop ℝ≥0)) ∧
    (∀ ω, 0<σ ω → 0<I (σ ω) ω) ∧
    (∀ ω u, I (invClockT J u ω) ω=min (u:ℝ) (I (σ ω) ω)) ∧
    ∀ Y : ℝ≥0 → Ω → ℝ, StoppedScalarRead 𝓕 σ Y →
      Adapted (Zhan.Retarget.timeChangeFilt 𝓕 hτ hm) (fun u ω => Y (invClockT J u ω) ω) ∧
      ∀ ω, Continuous (fun u => Y (invClockT J u ω) ω) := by
  intro J
  have hcJ (ω : Ω) : Continuous (J ω) :=
    (hI.continuous ω).add (NNReal.continuous_coe.sub (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  have hJ0 (ω : Ω) : J ω 0=0 := by simp [J,extendedRecordClock,hIe ω 0 bot_le]
  have hspeed (ω : Ω) := live_clock_speeds (hD ω) (hIe ω) (hs ω)
  have hb := stopped_clock_bounds hc hc1 hK (fun t ω => (hI.frozen t ω).symm)
    (fun ω p q hpq hq => (hspeed ω p q hpq hq).1)
    (fun ω p q hpq hq => (hspeed ω p q hpq hq).2)
  have hmJ (ω : Ω) : StrictMono (J ω) := by
    intro u v huv
    have he := (hb u v huv.le ω).2
    exact sub_pos.mp ((mul_pos hc (sub_pos.2 (NNReal.coe_lt_coe.2 huv))).trans_le he)
  have hlb (ω : Ω) (t : ℝ≥0) : c*(t:ℝ)≤J ω t := by
    have he := (hb 0 t bot_le ω).2
    change c*((t:ℝ)-↑(0:ℝ≥0))≤J ω t-J ω 0 at he
    simpa only [hJ0,NNReal.coe_zero,sub_zero] using he
  have hInv (ω : Ω) (u : ℝ≥0) := invClock_eq_coe hcJ hJ0 hc hlb u ω
  have hJs (ω : Ω) : J ω (σ ω)=I (σ ω) ω := by simp [J,extendedRecordClock]
  have hIs (ω : Ω) : 0≤I (σ ω) ω := (mul_nonneg hc.le (σ ω).coe_nonneg).trans ((hlb ω (σ ω)).trans_eq (hJs ω))
  refine ⟨?_,fun ω h => (mul_pos hc (NNReal.coe_pos.2 h)).trans_le ((hlb ω (σ ω)).trans_eq (hJs ω)),?_,?_⟩
  · intro u
    change MeasurableSet[(hτ u).measurableSpace] {ω | ((I (σ ω) ω).toNNReal:WithTop ℝ≥0)≤u}
    have he : {ω | ((I (σ ω) ω).toNNReal:WithTop ℝ≥0)≤u} =
        {ω | (σ ω:WithTop ℝ≥0) ≤ invClock J u ω} := by
      ext ω
      rw [mem_setOf_eq,mem_setOf_eq,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe,
        (hInv ω u).1,WithTop.coe_le_coe,←(hInv ω u).2.1,←hJs ω]
      exact (hmJ ω).le_iff_le
    rw [he]
    exact IsStoppingTime.measurableSet_stopping_time_le hσ (hτ u)
  · intro ω u
    let θ := invClockT J u ω
    have hθ : J ω θ=u := (hInv ω u).2.1
    rcases le_total θ (σ ω) with h|h
    · have he : (u:ℝ)≤I (σ ω) ω := by rw [←hθ,←hJs ω];exact (hmJ ω).monotone h
      rw [min_eq_left he,←hθ]
      simp only [J,extendedRecordClock,min_eq_left h,sub_self,add_zero]; rfl
    · have he : I (σ ω) ω≤u := by rw [←hθ,←hJs ω];exact (hmJ ω).monotone h
      rw [min_eq_right he,hI.frozen θ ω,min_eq_right h]
  · intro Y hY
    refine ⟨?_,fun ω => (hY.continuous ω).comp (continuous_invClockT hcJ hmJ hJ0 hc hlb ω)⟩
    have hProg := hY.adapted.isStronglyProgressive_of_continuous hY.continuous
    intro u
    change Measurable[(hτ u).measurableSpace] (fun ω => Y (invClockT J u ω) ω)
    exact measurable_stoppedValue hProg (hτ u)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.canonical_image_sampling
