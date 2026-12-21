import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Map

/-! A countable family of successful local comparisons of the
observed prefix gives equivalence of its entire law. The tilted
experiments have the same reference marginal; each success set
is readable from the prefix in either experiment. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem equivalent_map_of_localized_readings {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {ν : Measure X} {f : Ω → X} (hf : Measurable f)
    {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n))
    (hcover : ∀ᵐ ω ∂P, ∃ n, f ω∈E n)
    (hνcover : ∀ᵐ x ∂ν, ∃ n, x∈E n)
    (hlocal : ∀ n, ∃ Q : Measure Ω, P≪Q ∧ Q≪P ∧ ∃ F : Ω → X, Measurable F ∧
      Q.map F=ν ∧ (∀ᵐ ω ∂P, (f ω∈E n ↔ F ω∈E n) ∧ (f ω∈E n → f ω=F ω))) :
    P.map f ≪ ν ∧ ν ≪ P.map f := by
  have hrel (n : ℕ) (S : Set X) (hS : MeasurableSet S) :
      P.map f (S∩E n)=0 ↔ ν (S∩E n)=0 := by
    obtain ⟨Q,hPQ,hQP,F,hF,hmap,hagree⟩ := hlocal n
    have heq : (f ⁻¹' (S∩E n)) =ᵐ[Q] F ⁻¹' (S∩E n) := by
      filter_upwards [hQP.ae_le hagree] with ω hw
      apply propext
      change (f ω∈S ∧ f ω∈E n) ↔ (F ω∈S ∧ F ω∈E n)
      constructor
      · rintro ⟨hs,he⟩
        exact ⟨(hw.2 he) ▸ hs,hw.1.1 he⟩
      · rintro ⟨hs,he⟩
        have h := hw.1.2 he
        exact ⟨(hw.2 h).symm ▸ hs,h⟩
    rw [Measure.map_apply hf (hS.inter (hE n)),← hmap,Measure.map_apply hF (hS.inter (hE n)),
      ← measure_congr heq]
    exact ⟨fun h => hQP h,fun h => hPQ h⟩
  constructor
  · apply Measure.AbsolutelyContinuous.mk
    intro S hS hnull
    have hzero (n : ℕ) : P.map f (S∩E n)=0 :=
      (hrel n S hS).2 (measure_mono_null inter_subset_left hnull)
    have hc : ∀ᵐ x ∂P.map f, ∃ n, x∈E n := by
      apply (ae_map_iff hf.aemeasurable (by
        rw [show {x | ∃ n, x∈E n} = ⋃ n, E n by ext x; simp]
        exact MeasurableSet.iUnion hE)).2
      exact hcover
    have hn : ∀ᵐ x ∂P.map f, ∀ n, x∉S∩E n :=
      ae_all_iff.2 fun n => ae_iff.2 (by simpa using hzero n)
    have hnot : ∀ᵐ x ∂P.map f, x∉S := by
      filter_upwards [hc,hn] with x hx hxn hxs
      obtain ⟨n,hn'⟩ := hx
      exact hxn n ⟨hxs,hn'⟩
    simpa using (ae_iff.1 hnot)
  · apply Measure.AbsolutelyContinuous.mk
    intro S hS hnull
    have hzero (n : ℕ) : ν (S∩E n)=0 :=
      (hrel n S hS).1 (measure_mono_null inter_subset_left hnull)
    have hn : ∀ᵐ x ∂ν, ∀ n, x∉S∩E n :=
      ae_all_iff.2 fun n => ae_iff.2 (by simpa using hzero n)
    have hnot : ∀ᵐ x ∂ν, x∉S := by
      filter_upwards [hνcover,hn] with x hx hxn hxs
      obtain ⟨n,hn'⟩ := hx
      exact hxn n ⟨hxs,hn'⟩
    simpa using (ae_iff.1 hnot)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.equivalent_map_of_localized_readings
