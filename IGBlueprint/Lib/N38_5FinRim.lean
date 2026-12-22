import IGBlueprint.Lib.N38_5FinDefs

/-!
# Node 38.5: repeated boundary points of a critical chord

`fixedStep`: a fixed boundary point is visited once. `rimStep`: the repeated boundary points are countable (38.4).
`fixed_chart`, `rim_chart`: the same in a strip chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Rep (ccl)
open IGBlueprint.Lib.N38_1Fin (Vis Many visits_of_many single_ends frontier_strip front_of vis_trace chartStep)

attribute [-instance] curveTopology

variable {K : ℝ} {c : Curve} {z ζ x y : Sph} {f : SphereMap} {U : Region}

local notation "cl" => closure (half : Set Sph)

theorem one_lt_visits (h : Many c 2 z) : 1 < c.visits z :=
  lt_of_lt_of_le (by norm_num) (visits_of_many h)

/-- **A fixed boundary point is visited once.** -/
theorem fixedStep : FixedStep := by
  intro K hK z hz
  have h0 := single_ends hK.1 (N38_4Fin.critical_filling hK)
  rcases N17_2Far.frontier_half_cases hz with rfl | ⟨r, rfl⟩
  · exact h0.mono fun c hc => hc.2
  · by_cases hr : r = 0
    · subst hr
      exact h0.mono fun c hc => hc.1
    · obtain ⟨s, hs⟩ := N5_3Fin.ray_cases hr
      exact (N38_4Fin.visits_one hK s hs).mono fun c hc hm => absurd (one_lt_visits hm) (by
        rw [show c.visits (pt (r : ℂ)) = 1 from hc]; exact lt_irrefl _)

/-- **The repeated boundary points are countable.** -/
theorem rimStep : RimStep := by
  intro K hK
  filter_upwards [N38_4Fin.n38_4 K hK] with c hc
  refine ((((toFinite {pole, pt 0} : Set.Finite _).countable).union (hc .left).2).union (hc .right).2).mono ?_
  rintro z ⟨hz, hm⟩
  have h1 := one_lt_visits hm
  rcases N17_2Far.frontier_half_cases hz with rfl | ⟨r, rfl⟩
  · exact Or.inl (Or.inl (Or.inl rfl))
  · by_cases hr : r = 0
    · subst hr
      exact Or.inl (Or.inl (Or.inr rfl))
    · obtain ⟨s, hs⟩ := N5_3Fin.ray_cases hr
      cases s
      · exact Or.inl (Or.inr ⟨⟨r, hs, rfl⟩, h1⟩)
      · exact Or.inr ⟨⟨r, hs, rfl⟩, h1⟩

theorem crit_map (hK : narrow K) (hf : ContinuousOn f cl) : AEMeasurable (fun c : Curve => c.map f) (critical K) :=
  (N17_3Fin.scaled_crit hK).measurable_map hf

theorem crit_prob (hK : narrow K) : IsProbabilityMeasure (critical K) :=
  N3_2.prob_adj (by linarith [hK.1]) _ _

/-- **A fixed point off the domain is visited once**, in a strip chart. -/
theorem fixed_chart (h1 : FixedStep) (hK : narrow K) (hf : StripChart f U x y) (hz : ζ ∉ U) :
    ∀ᵐ c ∂inChart f (critical K), ¬ Many c 2 ζ := by
  have := crit_prob hK
  refine N19_1Cor.frame_ae (crit_map hK hf.1.1.2) ?_
  have ht := (N17_3Fin.scaled_crit hK).trace
  by_cases h2 : ζ ∈ closure U
  · obtain ⟨ξ, h3, rfl⟩ := front_of hf h2 hz
    filter_upwards [h1 K hK ξ h3, ht] with c h4 h5 h6
    exact h4 ((chartStep f c hf.1.1.2 hf.2 h5 ξ (frontier_subset_closure h3) 2).1 h6)
  · filter_upwards [ht] with c h5 ⟨δ, _, hv⟩
    refine h2 ?_
    have h6 := vis_trace hv (by omega)
    rw [N6_4Fin.trace_map_on ccl h5 hf.1.1.2] at h6
    obtain ⟨ξ, h7, rfl⟩ := h6
    exact N19_2.image_closure_subset hf ⟨ξ, h5 h7, rfl⟩

/-- **The repeated boundary points are countable**, in a strip chart. -/
theorem rim_chart (h1 : RimStep) (hK : narrow K) (hf : StripChart f U x y) :
    ∀ᵐ c ∂inChart f (critical K), {ζ | ζ ∈ frontier U ∧ Many c 2 ζ}.Countable := by
  have := crit_prob hK
  refine N19_1Cor.frame_ae (crit_map hK hf.1.1.2) ?_
  filter_upwards [h1 K hK, (N17_3Fin.scaled_crit hK).trace] with c h2 h3
  refine (h2.image f).mono ?_
  rintro ζ ⟨h4, h5⟩
  rw [(frontier_strip hf).1] at h4
  obtain ⟨ξ, h6, rfl⟩ := h4
  exact ⟨ξ, ⟨h6, (chartStep f c hf.1.1.2 hf.2 h3 ξ (frontier_subset_closure h6) 2).1 h5⟩, rfl⟩

end IGBlueprint.Lib.N38_5Fin
