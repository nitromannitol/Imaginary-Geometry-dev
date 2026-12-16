import IGBlueprint.Lib.N6_1C9T

/-!
# Node 6.1: real visits before the entry into the boxes

* `exists_visit_of_not_exposed`: a point `x > 0` that is not exposed at `t` (before the lifetime)
  is dominated by a real point visited by the trace by time `t` (at its first swallowing,
  `N2_8.visit_of_swallow`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE MartChar MartChar.RealFlow

theorem exists_visit_of_not_exposed {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x : ℝ} (hx : 0 < x)
    (hne : ¬ a.toDrive.exposed x t) : ∃ s ≤ t, ∃ b : ℝ, x ≤ b ∧ a.η s = b := by
  have hwc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have hx' : a.W 0 < x := by rw [hW0]; exact hx
  have hE := N2_6.exposed_iff_alive a.toDrive hW hx'
  set S : Set ℝ≥0 := {v | ¬ a.toDrive.exposed x v} with hSdef
  have hSne : S.Nonempty := ⟨t, hne⟩
  set τ := sInf S with hτ
  have hτt : τ ≤ t := csInf_le (OrderBot.bddBelow S) hne
  have hbelow : ∀ v, v < τ → a.toDrive.exposed x v := fun v hv => by
    by_contra hnv
    exact absurd (csInf_le (OrderBot.bddBelow S) hnv) (not_le.2 hv)
  have hnot : ¬ a.toDrive.exposed x τ := by
    intro hτe
    obtain ⟨δ, hδ, hδa⟩ := N2_6.alive_extend hwc τ.2 ((hE τ).1 hτe)
    have hδe : a.toDrive.exposed x (τ + δ.toNNReal) := by
      refine (hE _).2 ?_
      rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
      exact hδa
    have hlt : τ < τ + δ.toNNReal := lt_add_of_pos_right _ (Real.toNNReal_pos.2 hδ)
    obtain ⟨v, hvS, hv⟩ := exists_lt_of_csInf_lt hSne hlt
    exact hvS (N2_6.exposed_mono a.toDrive hδe hv.le)
  have h0 : a.toDrive.exposed x 0 := by
    refine (hE 0).2 (alive_of_forall_lt hwc le_rfl fun s hs => ?_)
    have : s = 0 := le_antisymm hs.2 hs.1
    rw [this]
    show a.W (0 : ℝ).toNNReal < x
    rw [Real.toNNReal_zero]
    exact hx'
  have hτL : (τ : ℝ≥0∞) ≤ a.life := (ENNReal.coe_le_coe.2 hτt).trans ht.le
  have hsw : a.toDrive.swallows x τ := ⟨fun h => hnot (h ▸ h0), hτL, hnot, hbelow⟩
  obtain ⟨b, hb, he⟩ := N2_8.visit_of_swallow hg.1 hW hW0 hx hτL
    (N2_8.realSwallowAt_of_swallows hsw)
  exact ⟨τ, hτt, b, hb, he⟩

end IGBlueprint.Lib.N6_1
