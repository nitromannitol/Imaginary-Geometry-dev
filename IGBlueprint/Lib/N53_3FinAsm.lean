import IGBlueprint.Lib.N53_3FinDefs

/-!
# Node 53.3: the assembly

`of_steps`: the corrected statement from 53.1 (corrected), 53.2 (shared wording), what is used of the filling, and the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList}

/-- The event of a visit is measurable up to a null set. -/
theorem visited_null (E : Env K G p z) (i : ℕ) : NullMeasurableSet ((lowVisits K G p z).visited i) (wpField p.r) := by
  obtain ⟨hit, _, _, h1, _, _, h2, h3⟩ := E.tst
  have h4 : NullMeasurableSet (⋃ j : ℤ, {x | hit i j ((lowVisits K G p z).test x i 0 j) = true}) (wpField p.r) := by
    refine NullMeasurableSet.iUnion fun j => ?_
    exact ((h1 i j).comp_aemeasurable (h2 i 0 j)).nullMeasurableSet_preimage (measurableSet_singleton true)
  refine h4.congr (h3.mono fun x hx => propext ?_)
  show x ∈ ⋃ j : ℤ, {x | hit i j ((lowVisits K G p z).test x i 0 j) = true} ↔ _
  rw [mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ => (((hx i 0).1 j).1 hj).1, fun h => ⟨_, ((hx i 0).1 _).2 ⟨h, rfl⟩⟩⟩

/-- If the mean is read from the record, it is a mean given the record alone. -/
theorem green_down {i : ℕ} {M : WPField p.r → PlaneField} (hM : IsMean K G p z (record' (lowVisits K G p z) i) i M)
    (h : Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) M) :
    GreenGiven ((lowVisits K G p z).event (wpField p.r) i)
      (readSigma ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i))
      ((lowVisits K G p z).realField i) M (fun h => points ((lowVisits K G p z).target h i)) := by
  obtain ⟨-, f, hf, hfe⟩ := h
  have e : readSigma ((lowVisits K G p z).event (wpField p.r) i) (fun h => (record' (lowVisits K G p z) i h, M h)) =
      readSigma ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) := by
    refine le_antisymm (N42_1Fin.readSigma_mono_of (measurable_id.prodMk hf) (hfe.mono fun x hx => ?_))
      (N42_1Fin.readSigma_mono_of measurable_fst (ae_of_all _ fun _ => rfl))
    exact congrArg (Prod.mk _) hx.symm
  have h1 := hM.green
  rw [e] at h1
  exact h1

/-- The hypotheses of the steps from the repaired 53.1, in either form, and 53.2. -/
theorem env_of (hI : Inp K G) (hp : p.sector K) (hz : Labels z) (h1 : filledFix K G p z ∨ filledVer K G p z) (h2 : views K G p z) :
    Env K G p z ∧ ∀ i, ∃ M, IsMean K G p z (record' (lowVisits K G p z) i) i M := by
  rcases h1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
  · refine ⟨⟨hI, hp, hz, a1, a2, a4, h2⟩, fun i => ?_⟩
    obtain ⟨b1, b2, -, M, b3, b4⟩ := a3 i
    exact ⟨M, b2, b1, b3, b4⟩

/-- **The statement for one filling from the steps.** -/
theorem readings_of (s1 : HeightStep) (s2 : LocStep) (s3 : MeasStep) (s4 : ReadStep) (s5 : KnownStep) (s6 : LawStep)
    (E : Env K G p z) {i : ℕ} {M : WPField p.r → PlaneField} (hM : IsMean K G p z (record' (lowVisits K G p z) i) i M) :
    readingsFor K G p z (fun d => record' d) i := by
  have hv : ∃ o : WPField p.r → OuterView, IsView K G p z i o := by
    have h1 : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, ∃ o, valid G o (cutAt K G p z i h) := by
      refine (ae_restrict_iff'₀ ?_).2 (E.view.mono fun h h2 hi => h2 i hi _)
      exact visited_null E i
    exact ⟨fun h => Classical.epsilon fun o => valid G o (cutAt K G p z i h), h1.mono fun h h2 => Classical.epsilon_spec h2⟩
  obtain ⟨o, ho⟩ := hv
  have m1 := s3 K G p z E i o ho
  have m2 := s4 K G p z E i o M ho hM
  have m3 := s5 K G p z E i o M ho hM m1 m2
  refine ⟨o, M, m1, green_down hM m3, ?_, s6 K G p z E i o M ho hM m1 m2⟩
  filter_upwards [ho, s2 K G p z E i, m2] with h a1 a2 a3
  exact ⟨a1, a2 _ a1, s1 K p E.inp.narrow E.sector _ a1.2.2.2.2.2.1, a3⟩

end IGBlueprint.Lib.N53_3Fin
