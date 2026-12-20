import IGBlueprint.Lib.N4_1ImageRecord
import IGBlueprint.Lib.N4_1AmbientRealClock

/-! The actual reflected-slab clock is the same finite sampling clock
used by the stochastic-integral transport lemmas. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Ito.GenCont
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {F : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

theorem ambient_slab_clock_data
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hτ : ∀ u, IsStoppingTime F (invClock (imageClock p) u))
    (hmono : ∀ u v, u ≤ v → ∀ ω, invClock (imageClock p) u ω ≤ invClock (imageClock p) v ω)
    (ha : StronglyAdapted F fun t ω => (p ω).s (cut (σ ω) t))
    {T U : ℝ≥0} (hT : ∀ ω, σ ω ≤ T) (hU : ∀ ω, (p ω).s (σ ω) ≤ U) :
    ∃ (s a : ℝ≥0 → Ω → ℝ≥0)
      (hS : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
      (hSm : ∀ ω, Monotone (a · ω)),
      (∀ ω, StrictMono (s · ω)) ∧ (∀ ω, Continuous (s · ω)) ∧
      (∀ u ω, s (a u ω) ω = u) ∧ (∀ t ω, a (s t ω) ω = t) ∧
      (∀ ω, s 0 ω = 0) ∧ (∀ ω t, t ≤ σ ω → (s t ω:ℝ) = (p ω).s t) ∧
      (∀ t, Measurable[F t] (s t)) ∧ (∀ u, ∀ ω, a u ω ≤ T+u) ∧
      (∀ ω, T ≤ a (U+T) ω) ∧
      samplingFiltration hS hSm = Zhan.Retarget.timeChangeFilt F hτ hmono := by
  let s (t : ℝ≥0) (ω : Ω) := (imageClock p ω t).toNNReal
  let a (u : ℝ≥0) (ω : Ω) := invClockT (imageClock p) u ω
  have hcoe (u : ℝ≥0) : (fun ω => (a u ω:WithTop ℝ≥0)) = invClock (imageClock p) u :=
    funext fun ω => (imageClock_inverse_eq (p := p) u ω).1.symm
  have hS (u : ℝ≥0) : IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)) := by
    rw [hcoe u]
    exact hτ u
  have hSm (ω : Ω) : Monotone (a · ω) := fun u v huv => by
    have h := hmono u v huv ω
    rw [← congrFun (hcoe u) ω,← congrFun (hcoe v) ω,WithTop.coe_le_coe] at h
    exact h
  have h0 (ω : Ω) : imageClock p ω 0 = 0 := by simp [imageClock,cut,(p ω).start]
  have hn (t : ℝ≥0) (ω : Ω) : 0 ≤ imageClock p ω t := by
    rw [← h0 ω]
    exact (imageClock_strictMono (p := p) ω).monotone bot_le
  have hsc (t : ℝ≥0) (ω : Ω) : (s t ω:ℝ) = imageClock p ω t := Real.coe_toNNReal _ (hn t ω)
  have hsm (ω : Ω) : StrictMono (s · ω) := by
    intro t u htu
    apply NNReal.coe_lt_coe.1
    rw [hsc,hsc]
    exact imageClock_strictMono (p := p) ω htu
  have hinv (u : ℝ≥0) (ω : Ω) : s (a u ω) ω = u := by
    apply NNReal.eq
    rw [hsc]
    exact (imageClock_inverse_eq (p := p) u ω).2
  refine ⟨s,a,hS,hSm,hsm,fun ω => continuous_real_toNNReal.comp (imageClock_cont (p := p) ω),
    hinv,fun t ω => (hsm ω).injective (hinv (s t ω) ω),?_,?_,?_,?_,?_,?_⟩
  · intro ω
    simp [s,h0]
  · intro ω t ht
    rw [hsc,imageClock,cut_eq ht,sub_self,add_zero]
  · intro t
    have hstop := (isStoppingTime_const F t).min hσ
    -- The clock is read directly from its stopped capacity and time.
    have hs : Measurable[F t] (fun ω => ((min t (σ ω):ℝ≥0):ℝ)) := by
      have h := hstop.measurable_of_le (i := t) (fun ω => min_le_left _ _)
      have hh := NNReal.continuous_coe.measurable.comp h.untopA
      convert hh using 1
      funext ω
      change ((min t (σ ω):ℝ≥0):ℝ) = ((min (t:WithTop ℝ≥0) (σ ω:WithTop ℝ≥0)).untopA:ℝ)
      rw [← WithTop.coe_min]
      rfl
    exact continuous_real_toNNReal.measurable.comp ((ha t).measurable.add (measurable_const.sub hs))
  · intro u ω
    apply (hsm ω).le_iff_le.1
    rw [hinv]
    apply NNReal.coe_le_coe.1
    rw [hsc,imageClock,cut,min_eq_right ((hT ω).trans le_self_add)]
    have h := ((p ω).clock_mem (right_mem_Icc.2 (σ ω).coe_nonneg)).1
    simp only [NNReal.coe_add]
    linarith [show (σ ω:ℝ) ≤ T from hT ω]
  · intro ω
    apply (hsm ω).le_iff_le.1
    rw [hinv]
    apply NNReal.coe_le_coe.1
    rw [hsc,imageClock,cut,min_eq_right (hT ω)]
    simp only [NNReal.coe_add]
    linarith [hU ω, (σ ω).coe_nonneg]
  · apply Filtration.ext
    funext u
    change (hS u).measurableSpace = (hτ u).measurableSpace
    exact le_antisymm
      ((hS u).measurableSpace_mono (hτ u) (fun ω => le_of_eq (congrFun (hcoe u) ω)))
      ((hτ u).measurableSpace_mono (hS u) (fun ω => ge_of_eq (congrFun (hcoe u) ω)))

end IGBlueprint.Lib.N4_1.SharedSlab
