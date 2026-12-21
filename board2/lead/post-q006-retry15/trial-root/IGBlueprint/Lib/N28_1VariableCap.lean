import IGBlueprint.Lib.N28_1RepeatStop

/-! A first repeat capped at a later actual finite record stop is
again a record stop. This is used for the fixed duration trial
launched at the random antipodal visit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N28_1VariableCap

open N28_1StopKnown N28_1RepeatStop N21_3 N20_0

theorem recordStop_repeatStop_variable {p : Seed} (hp : p.good) (hq : p.q<4)
    {S C : PlaneRay→ℝ} (hS : RecordStop p.rayLaw PlaneRay.past S)
    (hC : RecordStop p.rayLaw PlaneRay.past C) (hSC : ∀ᵐ a∂p.rayLaw,S a≤C a) :
    RecordStop p.rayLaw PlaneRay.past (fun a=>repeatStop a (S a) (C a)) := by
  let P := p.rayLaw
  have hPL := rayLaw_planeLaw p hp
  have hP : ∀ᵐ a∂P,a∈planeCont := by
    filter_upwards [hPL.2.1] with a ha
    exact ⟨⟨continuous_of_generated ha.1,N24_5.continuous_η_of_generated ha.1⟩,ha.2.1⟩
  have hlift := N23_1.ae_simple_logLift_rayLaw hp hq
  have hknown (t : ℝ) : Known P (observed (fun a : PlaneRay=>a.past t))
      {a | repeatStop a (S a) (C a)≤t} := by
    obtain ⟨B,hB,hBe⟩ := hC.2 t
    obtain ⟨D,hD,hDe⟩ := known_noninjective_since_stop hP hS t
    refine ⟨B∪D,hB.union hD,?_⟩
    filter_upwards [hBe,hDe,hP,hlift,hSC] with a hB hD ha ⟨l,hl,hi,he⟩ hSCa
    change repeatStop a (S a) (C a)≤t ↔ a∈B∪D
    rw [mem_union,←hB,←hD]
    by_cases ht : t<C a
    · rw [repeatStop_le_iff ht ha.1.2 hl hi he]
      simp [ht.not_ge]
    · have hct : C a≤t := le_of_not_gt ht
      have hrt : repeatStop a (S a) (C a)≤t := (repeatStop_bounds a (S a) (C a)).2.trans (max_le (hSCa.trans hct) hct)
      simp [hct,hrt]
  have hnull (t : ℝ) : NullMeasurableSet {a | repeatStop a (S a) (C a)≤t} P :=
    nullMeasurableSet_of_known (measurable_past t) (hknown t)
  have hm := measurable_of_Iic (δ:=NullMeasurableSpace PlaneRay P)
    (f:=fun a=>repeatStop a (S a) (C a)) hnull
  exact ⟨(show NullMeasurable (fun a=>repeatStop a (S a) (C a)) P from fun B hB=>hm hB).aemeasurable,hknown⟩

end IGBlueprint.Lib.N28_1VariableCap

#print axioms IGBlueprint.Lib.N28_1VariableCap.recordStop_repeatStop_variable
