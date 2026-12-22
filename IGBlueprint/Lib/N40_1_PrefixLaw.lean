import IGBlueprint.Switches
import IGBlueprint.Lib.N40_1_KeepMix
import IGBlueprint.Lib.N40_1_PrefixSnoc
import IGBlueprint.Lib.N40_1_StartGiven

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem PrefixLaw (k x α : ℝ) (b : Steps) (A : Set ℝ) (D : ChordDictionary)
    (hk : flowing k) (hb : b.valid) (ha : A.Countable) (hw : A ⊆ Ioo α (α+π))
    (hd : D.valid A) (p : List Switch)
    (hp : (∀ j ∈ p, j.1 ∈ A ∧ OwnTest.valid j.2)) :
    let d := fun h => (SwitchState.start k b x h).run k p
    let E := {h | ∀ a j b', p = a ++ j::b' → ((SwitchState.start k b x h).run k a).available k j}
    NullMeasurableSet E b.law ∧
    Given (b.law.restrict E) (fun h => ((d h).record,(d h).w,(d h).last))
      (fun h => shift (d h).h ((d h).last * chi k)) (fun y => y.2.1.field k) := by
  have : IsProbabilityMeasure b.law := N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
    (ContinuousOn.locallyIntegrableOn (N42_1WordField.steps_mean_spec hb).1.continuousOn
      QuantumZipper.isOpen_H.measurableSet)
  suffices H : ∀ q : List Switch, (∀ j ∈ q, OwnTest.valid j.2) →
      NullMeasurableSet {h | Prefix40 k (SwitchState.start k b x h) q} b.law ∧
      (∀ᵐ h ∂b.law.restrict {h | Prefix40 k (SwitchState.start k b x h) q},
        ((SwitchState.start k b x h).run k q).done = false) ∧
      Given (b.law.restrict {h | Prefix40 k (SwitchState.start k b x h) q})
        (fun h => obs40 ((SwitchState.start k b x h).run k q))
        (fun h => (input40 k ((SwitchState.start k b x h).run k q)).2)
        (fun r => r.2.1.field k) by
    obtain ⟨h1,-,h3⟩ := H p (fun j hj => (hp j hj).2)
    exact ⟨h1,h3⟩
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro _
    have hu : {h | Prefix40 k (SwitchState.start k b x h) []} = univ := by
      ext h
      simp [Prefix40]
    rw [hu, Measure.restrict_univ]
    exact ⟨MeasurableSet.univ.nullMeasurableSet, ae_of_all _ (fun h => rfl),
      StartGiven hk x hb⟩
  | append_singleton q i ih =>
    intro hv
    obtain ⟨hE,hlive,hG⟩ := ih (fun j hj => hv j (List.mem_append_left _ hj))
    have hi : OwnTest.valid i.2 := hv i (by simp)
    obtain ⟨hA,hG'⟩ := KeepMix hk i hi
      (Q := b.law.restrict {h | Prefix40 k (SwitchState.start k b x h) q})
      (fun h => (SwitchState.start k b x h).run k q) hlive hG
    set E := {h | Prefix40 k (SwitchState.start k b x h) q} with hEdef
    set Av := {h | ((SwitchState.start k b x h).run k q).available k i} with hAvdef
    have hE' : {h | Prefix40 k (SwitchState.start k b x h) (q ++ [i])} = E ∩ Av := by
      ext h
      exact (PrefixSnoc k _ q i).1
    obtain ⟨A₀,hA₀,hAA⟩ : ∃ A₀, MeasurableSet A₀ ∧ Av =ᵐ[b.law.restrict E] A₀ :=
      ⟨toMeasurable (b.law.restrict E) Av, measurableSet_toMeasurable _ _,
        hA.toMeasurable_ae_eq.symm⟩
    have hae : (E ∩ Av : Set HField) =ᵐ[b.law] (A₀ ∩ E : Set HField) := by
      have hh := (ae_restrict_iff'₀ hE).1 hAA
      filter_upwards [hh] with h hh
      apply propext
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨(iff_of_eq (hh h1)).1 h2,h1⟩
      · rintro ⟨h2,h1⟩
        exact ⟨h1,(iff_of_eq (hh h1)).2 h2⟩
    have hnull : NullMeasurableSet (E ∩ Av) b.law :=
      (hA₀.nullMeasurableSet.inter hE).congr hae.symm
    have hres : (b.law.restrict E).restrict Av = b.law.restrict (E ∩ Av) := by
      rw [Measure.restrict_congr_set hAA, Measure.restrict_restrict hA₀,
        Measure.restrict_congr_set hae]
    have hrun : ∀ h, (SwitchState.start k b x h).run k (q ++ [i]) =
        SwitchState.step k ((SwitchState.start k b x h).run k q) i := by
      intro h
      simp [SwitchState.run, List.foldl_append]
    rw [hE']
    refine ⟨hnull,?_,?_⟩
    · filter_upwards [ae_restrict_mem₀ hnull] with h hh
      exact (PrefixSnoc k _ q i).2 ((PrefixSnoc k _ q i).1.2 hh)
    · rw [← hres]
      simp only [hrun]
      exact hG'

#print axioms PrefixLaw
end IGBlueprint.Lib.N40_1
