import IGBlueprint.Lib.N4_1SlabLaw
import InteractingSLE.Spec.ZhanGT4.DualTimeChangeBM

/-! The full image capacity is a stopping time in the inverse-clock
filtration. The stopped image coordinates are adapted continuous
processes there, read by composing old stopped observations with
the inverse clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
open InteractingSLE InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

def imageClock (p : ∀ ω, SharedSlab ι (σ ω)) (ω : Ω) (t : ℝ≥0) : ℝ :=
  (p ω).s (cut (σ ω) t) + ((t : ℝ)-cut (σ ω) t)

theorem imageClock_cont (ω : Ω) : Continuous (imageClock p ω) :=
  ((p ω).clock.comp_continuous (cut_cont _) (cut_mem _)).add
    (NNReal.continuous_coe.sub (cut_cont _))

theorem imageClock_strictMono (ω : Ω) : StrictMono (imageClock p ω) := by
  have hs : StrictMonoOn (p ω).s (Icc 0 (σ ω : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (p ω).clock
    intro t ht
    rw [interior_Icc] at ht
    rw [((p ω).speed t ht).deriv]
    exact sq_pos_of_pos ((p ω).positive t (Ioo_subset_Icc_self ht))
  intro u v huv
  have hu : (u : ℝ) < v := huv
  by_cases hv : v ≤ σ ω
  · have hu' := huv.le.trans hv
    have he := hs ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu'⟩ ⟨v.coe_nonneg,NNReal.coe_le_coe.2 hv⟩ hu
    simpa only [imageClock,cut_eq hu',cut_eq hv,sub_self,add_zero] using he
  · have hv' : σ ω < v := lt_of_not_ge hv
    by_cases hu' : u ≤ σ ω
    · have he := hs.monotoneOn ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu'⟩
        ⟨(σ ω).coe_nonneg,le_rfl⟩ (NNReal.coe_le_coe.2 hu')
      have hvr : (σ ω : ℝ) < v := hv'
      simp only [imageClock,cut,min_eq_left hu',min_eq_right hv'.le,sub_self,add_zero]
      linarith
    · have h : σ ω ≤ u := (lt_of_not_ge hu').le
      simp only [imageClock,cut,min_eq_right h,min_eq_right hv'.le]
      linarith

theorem imageClock_inverse_eq (u : ℝ≥0) (ω : Ω) :
    invClock (imageClock p) u ω = (invClockT (imageClock p) u ω : WithTop ℝ≥0) ∧
    imageClock p ω (invClockT (imageClock p) u ω) = u := by
  have hs : 0 ≤ (p ω).s (σ ω) := ((p ω).clock_mem (right_mem_Icc.2 (σ ω).coe_nonneg)).1
  have hreach : (u : ℝ) ≤ imageClock p ω (σ ω+u) := by
    simp only [imageClock,cut,min_eq_right (le_self_add),NNReal.coe_add]
    linarith
  obtain ⟨θ,hθ,hJ,-⟩ := exists_invClock_eq (C := imageClock p) (imageClock_cont (p := p))
    (show imageClock p ω 0 ≤ u by simp [imageClock,cut,(p ω).start]) hreach
  have he : invClockT (imageClock p) u ω = θ := by
    simp only [invClockT,hθ,WithTop.untopA,WithTop.untopD_coe]
  rw [he]
  exact ⟨hθ,hJ⟩

theorem imageClock_cut_eq (u : ℝ≥0) (ω : Ω) :
    (p ω).s (cut (σ ω) (invClockT (imageClock p) u ω)) = min (u : ℝ) ((p ω).s (σ ω)) := by
  let θ := invClockT (imageClock p) u ω
  have hθ : imageClock p ω θ = u := (imageClock_inverse_eq (p := p) u ω).2
  have hσ : imageClock p ω (σ ω) = (p ω).s (σ ω) := by simp [imageClock,cut]
  have hm := imageClock_strictMono (p := p) ω
  rcases le_total θ (σ ω) with h|h
  · have hu : (u : ℝ) ≤ (p ω).s (σ ω) := by rw [← hθ,← hσ]; exact hm.monotone h
    rw [min_eq_left hu,← hθ,imageClock,cut_eq h,sub_self,add_zero]
  · have hu : (p ω).s (σ ω) ≤ u := by rw [← hθ,← hσ]; exact hm.monotone h
    rw [min_eq_right hu]
    simp [cut,min_eq_right h,θ]

theorem image_lifetime_stopping (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hτ : ∀ u, IsStoppingTime 𝓕 (invClock (imageClock p) u))
    (hm : ∀ u v, u ≤ v → ∀ ω, invClock (imageClock p) u ω ≤ invClock (imageClock p) v ω) :
    IsStoppingTime (Zhan.Retarget.timeChangeFilt 𝓕 hτ hm)
      (fun ω => ((p ω).s (σ ω)).toNNReal : Ω → WithTop ℝ≥0) := by
  intro u
  change MeasurableSet[(hτ u).measurableSpace] {ω | (((p ω).s (σ ω)).toNNReal : WithTop ℝ≥0) ≤ u}
  have he : {ω | (((p ω).s (σ ω)).toNNReal : WithTop ℝ≥0) ≤ u} =
      {ω | (σ ω : WithTop ℝ≥0) ≤ invClock (imageClock p) u ω} := by
    ext ω
    have hs : 0 ≤ (p ω).s (σ ω) := ((p ω).clock_mem (right_mem_Icc.2 (σ ω).coe_nonneg)).1
    rw [mem_setOf_eq,mem_setOf_eq,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe,
      (imageClock_inverse_eq (p := p) u ω).1,WithTop.coe_le_coe,
      ← (imageClock_inverse_eq (p := p) u ω).2]
    have h : imageClock p ω (σ ω) = (p ω).s (σ ω) := by simp [imageClock,cut]
    rw [← h]
    exact (imageClock_strictMono (p := p) ω).le_iff_le
  rw [he]
  exact IsStoppingTime.measurableSet_stopping_time_le hσ (hτ u)

theorem adapted_image_read {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : Ω → ℝ → E}
    (hτ : ∀ u, IsStoppingTime 𝓕 (invClock (imageClock p) u))
    (hm : ∀ u v, u ≤ v → ∀ ω, invClock (imageClock p) u ω ≤ invClock (imageClock p) v ω)
    (hY : StronglyAdapted 𝓕 fun t ω => Y ω ((p ω).s (cut (σ ω) t)))
    (hYc : ∀ ω, ContinuousOn (Y ω) (Icc 0 ((p ω).s (σ ω)))) :
    Adapted (Zhan.Retarget.timeChangeFilt 𝓕 hτ hm)
      (fun u ω => Y ω (min (u : ℝ) ((p ω).s (σ ω)))) := by
  have hc (ω : Ω) : Continuous (fun t : ℝ≥0 => Y ω ((p ω).s (cut (σ ω) t))) :=
    (hYc ω).comp_continuous ((p ω).clock.comp_continuous (cut_cont _) (cut_mem _))
      (fun t => (p ω).clock_mem (cut_mem _ t))
  have hProg := hY.isStronglyProgressive_of_continuous hc
  intro u
  change Measurable[(hτ u).measurableSpace] (fun ω => Y ω (min (u : ℝ) ((p ω).s (σ ω))))
  have h := measurable_stoppedValue hProg (hτ u)
  convert h using 1
  funext ω
  change Y ω (min (u : ℝ) ((p ω).s (σ ω))) =
      Y ω ((p ω).s (cut (σ ω) (invClockT (imageClock p) u ω)))
  rw [imageClock_cut_eq (p := p) u ω]

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.imageClock_strictMono
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_lifetime_stopping
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.adapted_image_read
