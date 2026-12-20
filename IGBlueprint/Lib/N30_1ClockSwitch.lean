import IGBlueprint.Lib.N30_1PassageSwitch

/-! The signed switch tests are invariant under a local directed
change of time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1ClockSwitch

/-- A continuous strictly increasing local time change preserves the
left and right approach filters. -/
theorem tendsto_sides {g : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt g t)
    {N : Set ℝ} (hN : N ∈ 𝓝 t) (hm : StrictMonoOn g N) :
    Tendsto g (𝓝[<] t) (𝓝[<] (g t)) ∧ Tendsto g (𝓝[>] t) (𝓝[>] (g t)) := by
  have ht : t ∈ N := mem_of_mem_nhds hN
  have hN' : ∀ᶠ u in 𝓝 t, u ∈ N := hN
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [hN'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hut
    exact hm hu ht hut
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [hN'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu htu
    exact hm ht hu htu

/-- The absence of both directional switches for a passage transfers to
the same physical traversal in its canonical recorded time. -/
theorem no_switch_of_local_clock {a b : Passage} {s t r : ℝ} {f : Flattening}
    (hp : a.pairedAt b s t) (hf : f.straight a s) (hn : ∀ e, ¬ a.crossesAt b s t e)
    {g : ℝ → ℝ} (hg0 : g r = t) (hgc : ContinuousAt g r)
    {N : Set ℝ} (hN : N ∈ 𝓝 r) (hgm : StrictMonoOn g N)
    {w : ℝ → ℂ} (hw : ∀ᶠ u in 𝓝 r, w u = b.pos (g u)) :
    (¬ ((∃ᶠ u in 𝓝[<] r, 0 < (f.F (w u)).im) ∧
          ∃ᶠ u in 𝓝[>] r, (f.F (w u)).im < 0)) ∧
    (¬ ((∃ᶠ u in 𝓝[<] r, (f.F (w u)).im < 0) ∧
          ∃ᶠ u in 𝓝[>] r, 0 < (f.F (w u)).im)) := by
  obtain ⟨hl,hr⟩ := tendsto_sides hgc hN hgm
  rw [hg0] at hl hr
  obtain ⟨h₁,h₂⟩ := N30_1PassageSwitch.no_switch_of_not_cross hp hf hn
  constructor
  · rintro ⟨ha,hb⟩
    apply h₁
    exact ⟨hl.frequently ((ha.and_eventually (hw.filter_mono nhdsWithin_le_nhds)).mono
      (fun u hu => by rw [← hu.2]; exact hu.1)),
      hr.frequently ((hb.and_eventually (hw.filter_mono nhdsWithin_le_nhds)).mono
        (fun u hu => by rw [← hu.2]; exact hu.1))⟩
  · rintro ⟨ha,hb⟩
    apply h₂
    exact ⟨hl.frequently ((ha.and_eventually (hw.filter_mono nhdsWithin_le_nhds)).mono
      (fun u hu => by rw [← hu.2]; exact hu.1)),
      hr.frequently ((hb.and_eventually (hw.filter_mono nhdsWithin_le_nhds)).mono
        (fun u hu => by rw [← hu.2]; exact hu.1))⟩

end IGBlueprint.Lib.N30_1ClockSwitch
