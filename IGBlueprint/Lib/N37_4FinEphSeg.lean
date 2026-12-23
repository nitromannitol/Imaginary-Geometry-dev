import IGBlueprint.Lib.N28_2P2bRide

/-!
# Node 37.4, `EndPath`: the clock of the segment of a chord in an inlay

`launch_clk`: if the chord `d` up to the inner edge is the segment of the chord `b` in the inlay `τ`, then `b` runs through the image of `d` under `τ`
on a monotone clock, up to a time `r` before its end, at which `d` meets the inner edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin.Eph

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2P2 (Behind Inlay launchOf)

/-- A chord is the path behind the empty wall. -/
theorem behind_empty {b : Curve} (hb : b.Simple) (hc : halfChord b) : Behind ∅ (fun t => value (b.run (2 * t - 1))) (1 / 2) id b where
  closed := isClosed_empty
  holo := differentiableOn_id
  cont := continuousOn_id
  inj := injOn_id _
  far := tendsto_norm_cobounded_atTop.mono_left inf_le_left
  maps := mapsTo_id _
  off := fun _ _ h => h
  rim := fun x => Or.inr (Complex.ofReal_im x)
  chord := ⟨hb, hc⟩
  clock := by
    refine ⟨fun t => 2 * t - 1, by fun_prop, fun x _ y _ h => by simp only; linarith, by norm_num, fun t ht => by simp only; linarith [ht.2], ?_, fun t _ => rfl⟩
    have h1 : Tendsto (fun t : ℝ => 2 * t - 1) (𝓝 1) (𝓝 (2 * 1 - 1)) := (by fun_prop : Continuous fun t : ℝ => 2 * t - 1).tendsto 1
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at h1
    exact h1.mono_left nhdsWithin_le_nhds

/-- **The clock of the segment.** -/
theorem launch_clk {N : Nest} (hN : N.valid) {τ : ℂ → ℂ} {β : ℂ → ℝ} {V : Set ℂ} {z : ℂ} (hI : Inlay N V z τ β) (hV : V ⊆ H) {b d : Curve}
    (hb : b.Simple) (hbc : halfChord b) (h : d.through N.inner.edge.trace = (launchOf .bare τ β).segment N b) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 r) ∧ MonotoneOn θ (Icc 0 r) ∧ θ 0 = 0 ∧ (∀ x ∈ Ico 0 r, θ x ∈ Ico (0 : ℝ) 1) ∧
      (∀ x ∈ Icc 0 r, value (b.run x) = τ (value (d.run (θ x))) ∧ value (d.run (θ x)) ∈ closure (points N.inner.inside)) ∧
      d.run (θ r) ∈ N.inner.edge.trace := by
  obtain ⟨τ', hτ', hr⟩ := N28_2P2b.rides_of hN hV hI ⟨by norm_num, by norm_num⟩ (behind_empty hb hbc) (χ := τ) (fun y _ => rfl) (s := .right) (m := 0)
    (by norm_num)
  have hs : (launchOf (.one .right 0 0) τ β).segment N b = d.through N.inner.edge.trace := h.symm
  rw [hs] at hr
  obtain ⟨hlt, ⟨ρ, h1, h2, h3, h4, h5⟩, h6, h7⟩ := hr
  set Q := d.firstTime N.inner.edge.trace with hQ
  have hQI : Q ∈ unitInterval := N4_1.firstTime_mem d _
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, (d.through N.inner.edge.trace).run r = d.run (Q * r) := fun r hr => N1_1.part_run d hQI hr
  have hm : ∀ x ∈ Icc 0 (2 * τ' - 1), (x + 1) / 2 ∈ Icc (1 / 2) τ' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have m0 : (1 / 2 : ℝ) ∈ Icc (1 / 2) τ' := ⟨le_rfl, hlt.le⟩
  have m1 : τ' ∈ Icc (1 / 2) τ' := ⟨hlt.le, le_rfl⟩
  have hρ : ∀ x ∈ Icc (1 / 2) τ', ρ x ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨h3 ▸ h2.monotoneOn m0 hx hx.1, h4 ▸ h2.monotoneOn hx m1 hx.2⟩
  refine ⟨2 * τ' - 1, ⟨by linarith, by linarith [hτ'.2]⟩, fun x => Q * ρ ((x + 1) / 2), ?_, fun x hx y hy hxy => ?_, ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · exact continuousOn_const.mul (h1.comp (by fun_prop) hm)
  · exact mul_le_mul_of_nonneg_left (h2.monotoneOn (hm x hx) (hm y hy) (by linarith)) hQI.1
  · show Q * ρ ((0 + 1) / 2) = 0
    rw [zero_add, h3, mul_zero]
  · have k1 := hρ _ (hm x ⟨hx.1, hx.2.le⟩)
    have k2 : ρ ((x + 1) / 2) < 1 := h4 ▸ h2 (hm x ⟨hx.1, hx.2.le⟩) m1 (by linarith [hx.2])
    exact ⟨mul_nonneg hQI.1 k1.1, (mul_le_of_le_one_left k1.1 hQI.2).trans_lt k2⟩
  · have k1 := h5 _ (hm x hx)
    rw [show 2 * ((x + 1) / 2) - 1 = x by ring, hrun _ (hρ _ (hm x hx))] at k1
    have k2 := h6 _ (hρ _ (hm x hx))
    rw [hrun _ (hρ _ (hm x hx))] at k2
    exact ⟨k1, k2⟩
  · show d.run (Q * ρ ((2 * τ' - 1 + 1) / 2)) ∈ _
    rw [show (2 * τ' - 1 + 1) / 2 = τ' by ring, h4, ← hrun 1 ⟨zero_le_one, le_rfl⟩]
    exact h7

end IGBlueprint.Lib.N37_4Fin.Eph
