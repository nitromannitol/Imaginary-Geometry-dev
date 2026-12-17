import IGBlueprint.Lib.N29_1StationarySwitch

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N29_1

/-- A directed switch of a continuous path occurs on the line separating its open sides. -/
theorem mem_range_of_switch {f b : ℝ → ℂ} (hf : ProperLine f) (hb : Continuous b)
    {S U : Set ℂ} (hSU : SidePair f S U) {t : ℝ} (ht : Switches b S U t) : b t ∈ range f := by
  obtain ⟨hS, hU, hdis, hcov⟩ := hSU.props hf
  by_contra hn
  have hor : b t ∈ S ∪ U := hcov ▸ (show b t ∈ (range f)ᶜ from hn)
  rcases hor with hs | hu
  · have hnear : ∀ᶠ s in 𝓝[>] t, b s ∈ S := nhdsWithin_le_nhds ((hS.preimage hb).mem_nhds hs)
    obtain ⟨u, hUu, hSu⟩ := (ht.2.and_eventually hnear).exists
    exact Set.disjoint_left.1 hdis hSu hUu
  · have hnear : ∀ᶠ s in 𝓝[<] t, b s ∈ U := nhdsWithin_le_nhds ((hU.preimage hb).mem_nhds hu)
    obtain ⟨u, hSu, hUu⟩ := (ht.1.and_eventually hnear).exists
    exact Set.disjoint_left.1 hdis hSu hUu

/-- If both directed switches are absent and the path never runs along the line, it stays on
one closed side. -/
theorem oneSided_of_no_switch {f b : ℝ → ℂ} (hf : ProperLine f) (hb : Continuous b)
    (harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f)
    (hfor : ∀ t, ¬ Switches b (upSet f) (downSet f) t)
    (hrev : ∀ t, ¬ Switches b (downSet f) (upSet f) t) :
    range b ⊆ closure (upSet f) ∨ range b ⊆ closure (downSet f) := by
  obtain ⟨-, -, hdis, hcov, -, -, -, -⟩ := hf.sides
  have hborder := hf.subset_closure_sides
  have hsame : ∀ u v, b u ∈ upSet f → b v ∈ downSet f → False := by
    intro u v hu hv
    rcases lt_trichotomy u v with h | rfl | h
    · obtain ⟨t, -, -, ht⟩ := exists_switch hf hb harc (Or.inl ⟨rfl, rfl⟩) h hu hv
      exact hfor t ht
    · exact Set.disjoint_left.1 hdis hu hv
    · obtain ⟨t, -, -, ht⟩ := exists_switch hf hb harc (Or.inr ⟨rfl, rfl⟩) h hv hu
      exact hrev t ht
  by_cases h : ∃ u, b u ∈ upSet f
  · left
    obtain ⟨u, hu⟩ := h
    rintro _ ⟨v, rfl⟩
    by_cases hv : b v ∈ range f
    · exact (hborder hv).1
    · have h' : b v ∈ upSet f ∪ downSet f := hcov ▸ (show b v ∈ (range f)ᶜ from hv)
      exact subset_closure (h'.resolve_right (hsame u v hu))
  · right
    rintro _ ⟨v, rfl⟩
    by_cases hv : b v ∈ range f
    · exact (hborder hv).2
    · have h' : b v ∈ upSet f ∪ downSet f := hcov ▸ (show b v ∈ (range f)ᶜ from hv)
      exact subset_closure (h'.resolve_left (fun hv' => h ⟨v, hv'⟩))

/-- A stationary common displacement and a uniform restriction on crossing direction imply
that the second path almost surely stays on one closed side of the first. -/
theorem ae_oneSided_of_stationary {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f b : Ω → ℝ → ℂ}
    (hf : ∀ ω, ProperLine (f ω)) (hb : ∀ ω, Continuous (b ω))
    (harc : ∀ ω u v, u < v → ¬ b ω '' Icc u v ⊆ range (f ω))
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (hbm : Measurable (Function.uncurry b))
    (hdir : (∀ ω t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t) ∨
      (∀ ω t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (upSet (f ω)) (downSet (f ω)) t))
    {d : ℝ} (hd : d ≠ 0) (htrans : ∀ ω, ∃ (w : ℂ) (c : ℝ), w.re = d ∧
      range (f (T ω)) = (fun z => z + w) '' range (f ω) ∧ ∀ s, b (T ω) s = b ω (s + c) + w) :
    ∀ᵐ ω ∂μ, range (b ω) ⊆ closure (upSet (f ω)) ∨ range (b ω) ⊆ closure (downSet (f ω)) := by
  classical
  rcases hdir with hrev | hfor
  · have hzero := measure_no_stationary_switch hT hf hb harc hfm hbm hrev hd htrans
    have hn : ∀ᵐ ω ∂μ, ¬ ∃ t, Switches (b ω) (upSet (f ω)) (downSet (f ω)) t :=
      ae_iff.2 (by simpa only [not_not] using hzero)
    filter_upwards [hn] with ω hω
    exact oneSided_of_no_switch (hf ω) (hb ω) (harc ω) (fun t ht => hω ⟨t, ht⟩)
      (fun t ht => hrev ω t (mem_range_of_switch (hf ω) (hb ω) (Or.inr ⟨rfl, rfl⟩) ht) ht)
  · have hzero := measure_no_stationary_reverseSwitch hT hf hb harc hfm hbm hfor hd htrans
    have hn : ∀ᵐ ω ∂μ, ¬ ∃ t, Switches (b ω) (downSet (f ω)) (upSet (f ω)) t :=
      ae_iff.2 (by simpa only [not_not] using hzero)
    filter_upwards [hn] with ω hω
    exact oneSided_of_no_switch (hf ω) (hb ω) (harc ω)
      (fun t ht => hfor ω t (mem_range_of_switch (hf ω) (hb ω) (Or.inl ⟨rfl, rfl⟩) ht) ht)
      (fun t ht => hω ⟨t, ht⟩)

end IGBlueprint.Lib.N29_1
