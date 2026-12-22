import IGBlueprint.Windows

/-!
A measurable inverse of a measurable family of univalent maps of a convex region.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem univalent_inverse_on {X : Type} [MeasurableSpace X] (f : X → ℂ → ℂ)
    (hf : ∀ w, Measurable fun r => f r w) {Ω : Set ℂ} (hHo : IsOpen Ω) (hHc : Convex ℝ Ω)
    (hΩ : Ω.Nonempty) :
    ∃ g : X → ℂ → ℂ, (∀ z, Measurable fun r => g r z) ∧
      ∀ r, DifferentiableOn ℂ (f r) Ω → InjOn (f r) Ω → ∀ w ∈ Ω, g r (f r w) = w := by
  haveI : Nonempty Ω := hΩ.to_subtype
  set p : ℕ → ℂ := fun n => (TopologicalSpace.denseSeq Ω n : ℂ) with hp
  have hpH : ∀ n, p n ∈ Ω := fun n => (TopologicalSpace.denseSeq Ω n).2
  set P : ℂ → ℕ → ℕ → X → Prop := fun z n k r => ‖f r (p k) - z‖ < 1 / ((n : ℝ) + 1) with hP
  set Q : ℂ → ℕ → X → ℕ → Prop := fun z n r k => P z n k r ∨ ((¬∃ j, P z n j r) ∧ k = 0)
    with hQ
  have hex : ∀ z n r, ∃ k, Q z n r k := fun z n r => by
    by_cases h : ∃ j, P z n j r
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  have hPm : ∀ z n k, MeasurableSet {r | P z n k r} := fun z n k =>
    measurableSet_lt ((hf (p k)).sub_const z).norm measurable_const
  have hQm : ∀ z n k, MeasurableSet {r | Q z n r k} := by
    intro z n k
    have h1 : MeasurableSet {r | ∃ j, P z n j r} := by
      rw [setOf_exists]
      exact MeasurableSet.iUnion fun j => hPm z n j
    exact (hPm z n k).union (h1.compl.inter (MeasurableSet.const _))
  set q : ℂ → ℕ → X → ℂ := fun z n r => p (Nat.find (hex z n r)) with hq
  have hqm : ∀ z n, Measurable (q z n) := fun z n =>
    (measurable_from_nat (f := p)).comp (measurable_find (hex z n) (hQm z n))
  refine ⟨fun r z => limUnder atTop fun n => q z n r, fun z => ?_, ?_⟩
  · exact (StronglyMeasurable.limUnder fun n => (hqm z n).stronglyMeasurable).measurable
  intro r hd hi w hw
  have hne : ∀ n, ∃ j, P (f r w) n j r := by
    intro n
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hcont : Continuous fun u : Ω => f r u := hd.continuousOn.restrict
    have hopen : IsOpen {u : Ω | ‖f r u - f r w‖ < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt (hcont.sub continuous_const).norm continuous_const
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq Ω).exists_mem_open hopen
      ⟨⟨w, hw⟩, by simpa using h0⟩
    exact ⟨j, hj⟩
  have hqP : ∀ n, ‖f r (q (f r w) n r) - f r w‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    rcases Nat.find_spec (hex (f r w) n r) with h | h
    · exact h
    · exact absurd (hne n) h.1
  have hlim : Tendsto (fun n => f r (q (f r w) n r)) atTop (𝓝 (f r w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hqP n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have han : AnalyticOnNhd ℂ (f r) Ω := hd.analyticOnNhd hHo
  have hopenmap : ∀ s ⊆ Ω, IsOpen s → IsOpen (f r '' s) := by
    rcases han.is_constant_or_isOpen hHc.isPreconnected with ⟨v, hv⟩ | h
    · obtain ⟨c, hc⟩ := hΩ
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hHo c hc
      have h2 : c + ((ε / 2 : ℝ) : ℂ) ∈ Ω := by
        refine hb ?_
        rw [mem_ball_iff_norm]
        simp [abs_of_pos hε]
        linarith
      have h3 := hi hc h2 ((hv _ hc).trans (hv _ h2).symm)
      have h4 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination -h3
      rw [Complex.ofReal_eq_zero] at h4
      linarith
    · exact h
  have hconv : Tendsto (fun n => q (f r w) n r) atTop (𝓝 w) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ho := hopenmap (ball w ε ∩ Ω) inter_subset_right (isOpen_ball.inter hHo)
    have hmem : f r w ∈ f r '' (ball w ε ∩ Ω) := ⟨w, ⟨mem_ball_self hε, hw⟩, rfl⟩
    filter_upwards [hlim.eventually (ho.mem_nhds hmem)] with n hn
    obtain ⟨u, hu, he⟩ := hn
    have : u = q (f r w) n r := hi hu.2 (hpH _) he
    rw [← this]
    exact hu.1
  exact hconv.limUnder_eq

end IGBlueprint.Lib.N27_3
