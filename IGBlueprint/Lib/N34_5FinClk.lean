import IGBlueprint.Lib.N34_5FinClkA

/-!
# Node 34.5, step `ClockStep`: the chain with the clock of the spherical area

The clock is a strictly increasing open embedding of the line (`clk_open`), it is onto below each of its values (`clk_surj`), and
`unclk` inverts it. So the path clauses of the chain are carried to the new clock. The other clauses do not see the clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

variable {c : Contour} {e : Inward}

theorem unclk_iic (h : c.atArea) (t : ℝ) : unclk c '' Iic (clk c t) = Iic t := by
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := clk_surj h hr
    rwa [unclk_clk h]
  · exact fun hs => ⟨clk c s, (clk_mono h).monotone hs, unclk_clk h s⟩

theorem unclk_bot (h : c.atArea) : Tendsto (unclk c) atBot atBot := by
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [eventually_le_atBot (clk c b)] with r hr
  obtain ⟨s, hs, rfl⟩ := clk_surj h hr
  rwa [unclk_clk h]

theorem comp_cont (h : c.atArea) {X : Type} [TopologicalSpace X] {f : ℝ → X} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContinuousOn f I) : ContinuousOn (f ∘ unclk c) (clk c '' I) := by
  rintro _ ⟨t, ht, rfl⟩
  refine ContinuousAt.continuousWithinAt (ContinuousAt.comp ?_ (unclk_cont h t))
  rw [unclk_clk h]
  exact hf.continuousAt (hI.mem_nhds ht)

theorem sph_physical (h : c.atArea) (he : e.physical) : (sph c e).physical := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := he
  refine ⟨(clk_open h).isOpenMap _ h1, ?_, comp_cont h h1 h3, h4.comp (unclk_bot h), comp_cont h h1 h5, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ r hr
    obtain ⟨s, hs, rfl⟩ := clk_surj h hr
    exact ⟨s, h2 t ht hs, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    show e.A (unclk c (clk c s)) ≤ e.A (unclk c (clk c t))
    rw [unclk_clk h, unclk_clk h]
    exact h6 hs ht ((clk_mono h).le_iff_le.1 hst)
  · rw [← h7]
    show (e.A ∘ unclk c) '' (clk c '' e.I) = _
    rw [← image_comp]
    exact image_congr fun t _ => congrArg e.A (unclk_clk h t)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a1, a2⟩ := h8 t ht
    refine ⟨?_, ?_⟩
    · show e.η (unclk c (clk c t)) ≠ 0
      rwa [unclk_clk h]
    · show points (e.U (e.A (unclk c (clk c t)))) = connectedComponentIn ((e.η ∘ unclk c) '' Iic (clk c t))ᶜ 0
      rw [unclk_clk h, image_comp, unclk_iic h]
      exact a2

/-- **Step 3: the change of the clock.** -/
theorem clockStep : ClockStep := fun _ h => ⟨clk_mono h, unclk_clk h, fun _ _ he =>
  ⟨sph_physical h he.2.2.1, he.2.2.2⟩⟩

end IGBlueprint.Lib.N34_5Fin
