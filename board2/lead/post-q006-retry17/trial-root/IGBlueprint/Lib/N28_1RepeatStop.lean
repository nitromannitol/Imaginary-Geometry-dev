import IGBlueprint.Lib.N28_1FirstRepeat
import IGBlueprint.Lib.N28_1StopKnown
import IGBlueprint.Lib.N23_1StationaryLawLift

/-! The attained first repeat after a random cut, capped at a finite
deterministic horizon, is a record stop. The cap keeps the stop finite
even on the event that the new trace is simple forever. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N28_1RepeatStop

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N20_0
open IGBlueprint.Lib.N28_1CollisionGap IGBlueprint.Lib.N28_1FirstRepeat
open IGBlueprint.Lib.N28_1StopKnown

def FirstRepeatBy (a : PlaneRay) (s T t : ℝ) : Prop :=
  t∈Icc s T ∧ InjOn a.η (Ico s t) ∧ ∃ u∈Ico s t,a.η u=a.η t

def repeatStop (a : PlaneRay) (s T : ℝ) : ℝ :=
  if h : ∃ t,FirstRepeatBy a s T t then h.choose else max s T

theorem repeatStop_bounds (a : PlaneRay) (s T : ℝ) :
    s≤repeatStop a s T ∧ repeatStop a s T ≤ max s T := by
  unfold repeatStop
  split_ifs with h
  · exact ⟨h.choose_spec.1.1,h.choose_spec.1.2.trans (le_max_right _ _)⟩
  · exact ⟨le_max_left _ _,le_rfl⟩

theorem exists_firstRepeatBy_of_noninjective {a : PlaneRay} {s T : ℝ} {l : ℝ→ℂ}
    (hc : Continuous a.η) (hl : Continuous l) (hi : Function.Injective l)
    (he : ∀ u,Complex.exp (l u)=a.η u) (hbad : ¬InjOn a.η (Icc s T)) :
    ∃ t,FirstRepeatBy a s T t := by
  obtain ⟨δ,hδ,hgap⟩ := exists_collision_gap (s:=s) (T:=T)
    hl.continuousOn hi.injOn (fun u _=>he u)
  obtain ⟨t,ht,_,hI,hrep⟩ := exists_first_repeat hδ hc.continuousOn hgap hbad
  exact ⟨t,ht,hI,hrep⟩

theorem repeatStop_of_noninjective {a : PlaneRay} {s T : ℝ} {l : ℝ→ℂ}
    (hc : Continuous a.η) (hl : Continuous l) (hi : Function.Injective l)
    (he : ∀ u,Complex.exp (l u)=a.η u) (hbad : ¬InjOn a.η (Icc s T)) :
    FirstRepeatBy a s T (repeatStop a s T) := by
  have h := exists_firstRepeatBy_of_noninjective hc hl hi he hbad
  rw [repeatStop,dif_pos h]
  exact h.choose_spec

theorem firstRepeatBy_unique {a : PlaneRay} {s T t v : ℝ}
    (ht : FirstRepeatBy a s T t) (hv : FirstRepeatBy a s T v) : t=v := by
  rcases lt_trichotomy t v with h|h|h
  · obtain ⟨u,hu,he⟩ := ht.2.2
    exact (hu.2.ne (hv.2.1 ⟨hu.1,hu.2.trans h⟩ ⟨ht.1.1,h⟩ he)).elim
  · exact h
  · obtain ⟨u,hu,he⟩ := hv.2.2
    exact (hu.2.ne (ht.2.1 ⟨hu.1,hu.2.trans h⟩ ⟨hv.1.1,h⟩ he)).elim

theorem repeatStop_eq_of_first {a : PlaneRay} {s T t : ℝ}
    (ht : FirstRepeatBy a s T t) : repeatStop a s T=t := by
  have h : ∃ v,FirstRepeatBy a s T v := ⟨t,ht⟩
  rw [repeatStop,dif_pos h]
  exact firstRepeatBy_unique h.choose_spec ht

theorem repeatStop_le_iff {a : PlaneRay} {s T t : ℝ} (ht : t<T)
    {l : ℝ→ℂ} (hc : Continuous a.η) (hl : Continuous l) (hi : Function.Injective l)
    (he : ∀ u,Complex.exp (l u)=a.η u) :
    repeatStop a s T≤t ↔ s≤t ∧ ¬InjOn a.η (Icc s t) := by
  constructor
  · intro h
    have hst := (repeatStop_bounds a s T).1.trans h
    refine ⟨hst,fun hI=>?_⟩
    by_cases hEx : ∃ v,FirstRepeatBy a s T v
    · rw [repeatStop,dif_pos hEx] at h
      obtain ⟨hv,_,u,hu,hEq⟩ := hEx.choose_spec
      exact hu.2.ne (hI ⟨hu.1,hu.2.le.trans h⟩ ⟨hv.1,h⟩ hEq)
    · rw [repeatStop,dif_neg hEx] at h
      exact ht.not_ge ((le_max_right s T).trans h)
  · rintro ⟨hst,hbad⟩
    obtain ⟨v,hv,hI,u,hu,hEq⟩ := exists_firstRepeatBy_of_noninjective hc hl hi he hbad
    have hEx : ∃ v,FirstRepeatBy a s T v := ⟨v,⟨hv.1,hv.2.trans ht.le⟩,hI,u,hu,hEq⟩
    rw [repeatStop,dif_pos hEx]
    by_contra hn
    have hvt : v<hEx.choose := hv.2.trans_lt (lt_of_not_ge hn)
    have hEq' := hEx.choose_spec.2.1 ⟨hu.1,hu.2.trans hvt⟩ ⟨hv.1,hvt⟩ hEq
    exact hu.2.ne hEq'

theorem recordStop_repeatStop {p : Seed} (hp : p.good) (hq : p.q<4)
    {τ : PlaneRay→ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) (T : ℝ) :
    RecordStop p.rayLaw PlaneRay.past (fun a=>repeatStop a (τ a) T) := by
  let P := p.rayLaw
  have hPL := rayLaw_planeLaw p hp
  have hP : ∀ᵐ a∂P,a∈planeCont := by
    filter_upwards [hPL.2.1] with a ha
    exact ⟨⟨continuous_of_generated ha.1,N24_5.continuous_η_of_generated ha.1⟩,ha.2.1⟩
  have hlift := N23_1.ae_simple_logLift_rayLaw hp hq
  have hknown (t : ℝ) : Known P (observed (fun a : PlaneRay=>a.past t))
      {a | repeatStop a (τ a) T≤t} := by
    by_cases ht : t<T
    · apply known_congr (known_noninjective_since_stop hP hτ t)
      filter_upwards [hP,hlift] with a ha ⟨l,hl,hi,he⟩
      exact repeatStop_le_iff ht ha.1.2 hl hi he
    · apply known_congr (hτ.2 t)
      exact Eventually.of_forall fun a=>⟨
        fun h=>(repeatStop_bounds a (τ a) T).1.trans h,
        fun h=>(repeatStop_bounds a (τ a) T).2.trans (max_le h (le_of_not_gt ht))⟩
  have hnull (t : ℝ) : NullMeasurableSet {a | repeatStop a (τ a) T≤t} P :=
    nullMeasurableSet_of_known (measurable_past t) (hknown t)
  have hm := measurable_of_Iic (δ:=NullMeasurableSpace PlaneRay P)
    (f:=fun a=>repeatStop a (τ a) T) hnull
  exact ⟨(show NullMeasurable (fun a=>repeatStop a (τ a) T) P from fun B hB=>hm hB).aemeasurable,hknown⟩

end IGBlueprint.Lib.N28_1RepeatStop

#print axioms IGBlueprint.Lib.N28_1RepeatStop.repeatStop_bounds
#print axioms IGBlueprint.Lib.N28_1RepeatStop.exists_firstRepeatBy_of_noninjective
#print axioms IGBlueprint.Lib.N28_1RepeatStop.repeatStop_of_noninjective
#print axioms IGBlueprint.Lib.N28_1RepeatStop.firstRepeatBy_unique
#print axioms IGBlueprint.Lib.N28_1RepeatStop.repeatStop_eq_of_first
#print axioms IGBlueprint.Lib.N28_1RepeatStop.repeatStop_le_iff
#print axioms IGBlueprint.Lib.N28_1RepeatStop.recordStop_repeatStop
