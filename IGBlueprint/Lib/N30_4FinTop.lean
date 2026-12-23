import IGBlueprint.Lib.N30_4FinRel

/-!
# Node 30.4 from its steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin N25_1Fin N30_2Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

/-- The law of the integers on the null event. -/
theorem compactLaw_null (h : P.restrict r.positive = 0) (hr : r.relativeKnown P) (M : Ω → Fld d.b.U) :
    r.compactLaw P M := by
  refine ⟨hr, fun _ => 0, ?_, ?_⟩
  · rw [h]
    refine ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, aemeasurable_const, ?_, fun A B _ _ => ?_⟩
    · rw [Measure.map_zero]; exact ae_zero.le trivial
    · simp
  · rw [h]; exact ae_zero.le trivial

/-- **A marked mean for all clauses about the marked kernel.** -/
theorem marked_part (h3 : Input30_3) (hMix : MixtureOf d m) (hEn : EnergyOf d m) (hBk : BanksOf d m)
    (hJ : OneMoreJoin d) (hCo : ConicalLaw d m) (hr : r.legal P) (hc : r.compact P) :
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧ (r.geometric P → r.compactLaw P M) := by
  have hfit := fit_of_legal hr hc
  have key : ∀ M, r.marked P M → r.prescriptions P M ∧ r.mixture P M := fun M hM => by
    refine ⟨?_, hMix P r M hfit hM⟩
    by_cases hU : d.b.U = ⊤
    · filter_upwards [hBk P r M hfit hM] with x hx
      exact ⟨fun h => absurd hU h, hx⟩
    · filter_upwards [hBk P r M hfit hM, hEn P r M hfit hM hU] with x hx hx'
      exact ⟨fun _ => hx', hx⟩
  suffices h : ∃ M, r.marked P M ∧ (r.geometric P → r.compactLaw P M) by
    obtain ⟨M, h1, h2⟩ := h
    exact ⟨M, h1, (key M h1).1, (key M h1).2, h2⟩
  obtain ⟨⟨M, hM⟩, -⟩ := n30_2_of P r hr hc
  by_cases hg : r.geometric P
  swap
  · exact ⟨M, hM, fun h => absurd h hg⟩
  have hP : IsProbabilityMeasure P := hr.1.2.2.2.2.1
  have hgeo : Geo P r := ⟨hr.1, hg, hc⟩
  have hrel : r.relativeKnown P := hr.1.2.2.1.elim (fun ho => rel_ordinary h3 hJ ho m r hgeo) fun ho => rel_conical ho hgeo
  rcases seeds_or_positive hfit.2.1 with ⟨s₀, h1, h2⟩ | hpos
  · refine ⟨M, hM, fun _ => compactLaw_null ?_ hrel M⟩
    refine Measure.restrict_eq_zero.2 (measure_mono_null (fun x hx => ?_) (ae_iff.1 h2))
    obtain ⟨i, hi⟩ := hx
    exact fun h => hi (by rw [h]; exact h1 i)
  · have h : ∃ M, r.marked P M ∧ r.compactLaw P M := hr.1.2.2.1.elim
      (fun ho => (h3 P r hr.1 ho hg hc hpos hrel).1) fun ho => hCo ho P r hgeo hpos hrel
    obtain ⟨M', h4, h5⟩ := h
    exact ⟨M', h4, fun _ => h5⟩

/-- **The continuation clauses.** -/
theorem resumes_part (hCap : CapExists) (hT : StartsTurn d.p) (hS : ∀ m, CurrentStarts d m) (hI : InitialReads d)
    (hF : FieldRead d m) (hR : CodeRead d m) (hr : r.legal P) (hc : r.compact P) (ho : d.ordinary) : r.resumes P := by
  have hfit := fit_of_legal hr hc
  have hC : CapVersion d.p.q (capGraph d.p.q) := Classical.epsilon_spec (hCap d.p.q ⟨hr.1.1.1, hr.1.2.1⟩)
  have h1 := hF ho P r hfit
  refine ⟨hC, Recovers.trans (Recovers.pair ⟨h1.1, Prod.fst, measurable_fst, ae_of_all _ fun _ => rfl⟩ h1)
    (hR ho P r hfit), ?_⟩
  filter_upwards [ae_reg hfit, hS m hC ho P r hfit, time_starts hC (hS 1) ho hr.1, hI ho P r.h r.γ hr.1] with x hx h2 h3 h4 i
  refine ⟨fun h5 h6 => initial_of hx h5 h6 ho (h4 i), fun s hs h5 => outgoing_of hT hr.1.1 hx hs ?_⟩
  rcases h5 with h5 | ⟨q, rfl⟩
  · exact h2 i s hs h5
  · exact h3 i q hs.1

/-- **Node 30.4 from its steps and 30.3.** -/
theorem n30_4_of_steps (h3 : Input30_3) (hMix : MixtureOf d m) (hEn : EnergyOf d m) (hBk : BanksOf d m)
    (hJ : OneMoreJoin d) (hCo : ConicalLaw d m) (hCap : CapExists) (hT : StartsTurn d.p) (hS : ∀ m, CurrentStarts d m)
    (hI : InitialReads d) (hF : FieldRead d m) (hR : CodeRead d m)
    (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧
      (r.geometric P → r.compactLaw P M)) ∧
    (d.ordinary → r.resumes P) :=
  ⟨marked_part h3 hMix hEn hBk hJ hCo hr hc, resumes_part hCap hT hS hI hF hR hr hc⟩

end IGBlueprint.Lib.N30_4Fin
