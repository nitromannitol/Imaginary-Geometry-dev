import IGBlueprint.Lib.N48_4FinCon
import IGBlueprint.Lib.N38_4FinSteps

/-!
# Node 48.4: the critical chord

`chd_of_facts`: the facts of the critical chord which the tiling uses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint

theorem chd_of_facts {b : Curve} (h : N19_1Cor.Facts b) : Chd b := by
  have h0 : ∀ v ∈ Ioc (0:ℝ) 1, b.run v ≠ pt 0 := fun v hv e => hv.1.ne' (h.root v ⟨hv.1.le, hv.2⟩ e)
  have h1 : ∀ v ∈ Ico (0:ℝ) 1, b.run v ≠ pole := fun v hv e => hv.2.ne (h.stop v ⟨hv.1, hv.2.le⟩ e)
  refine ⟨h.half.2.2, h.half.1, h.half.2.1, h0, h1, h.real, fun s hs x y hxy hx => ?_, ?_⟩
  · obtain ⟨t, ht, e⟩ := hx
    obtain ⟨u, hu, h2, h3⟩ := h.run_order (hxy.symm) ⟨ht.1, ht.2.trans hs.2⟩ e
    exact ⟨u, ⟨hu.1, h2.trans ht.2⟩, h3⟩
  · by_contra hn
    push Not at hn
    have hr : ∀ v ∈ Ioo (0:ℝ) 1, b.run v = realPt (value (b.run v)).re := fun v hv => by
      rcases bdry_cases (h.half.2.2 ⟨v, Ioo_subset_Icc_self hv, rfl⟩) (hn v hv) with e | ⟨x, e⟩
      · exact absurd e (h1 v ⟨hv.1.le, hv.2⟩)
      · rw [e]; show realPt x = realPt ((x : ℂ)).re; rw [Complex.ofReal_re]
    have hc : ContinuousOn (fun v => (value (b.run v)).re) (Ioo 0 1) := fun v hv =>
      ((Complex.continuous_re.continuousAt.comp (WindSwap.continuousAt_value (h1 v ⟨hv.1.le, hv.2⟩))).comp
        (N17_2Window.continuous_run b).continuousAt).continuousWithinAt
    have hm : ∀ x : ℝ, x ≠ 0 → ∃ v ∈ Ioo (0:ℝ) 1, (value (b.run v)).re = x := fun x hx => by
      obtain ⟨v, hv, e⟩ := h.real x
      refine ⟨v, ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩, by rw [e]; exact Complex.ofReal_re x⟩
      · rintro rfl
        have : realPt x = pt 0 := e.symm.trans h.half.1
        exact hx (Complex.ofReal_injective (OnePoint.coe_injective this))
      · rintro rfl
        exact pole_ne_real x (e.symm.trans h.half.2.1)
    obtain ⟨v, hv, e⟩ := hm 1 one_ne_zero
    obtain ⟨v', hv', e'⟩ := hm (-1) (by norm_num)
    obtain ⟨r, hr', e0⟩ := (isPreconnected_Ioo.image _ hc).Icc_subset ⟨v', hv', e'⟩ ⟨v, hv, e⟩ (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
    have := hr r hr'
    have e0 : (value (b.run r)).re = 0 := e0
    rw [e0] at this
    exact h0 r ⟨hr'.1, hr'.2.le⟩ (this.trans (by simp [realPt]))

end IGBlueprint.Lib.N48_4Fin
