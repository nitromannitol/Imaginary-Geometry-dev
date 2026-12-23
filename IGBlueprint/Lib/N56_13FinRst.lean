import IGBlueprint.Lib.N56_13FinDefs
import IGBlueprint.Lib.N56_6FinAll
import IGBlueprint.Lib.N38_6FinBack

/-!
# Node 56.13: restarts

`inv_T3`: the property is invariant under turns. `startStep`: `StartStep`, by restarts at the first times at rational gaps. `backStep`:
`BackStep`; a circle point which is visited at three times is off the path for a while, and its visits are visits in the later chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_13Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis early gap_moves exists_miss vis_pull)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

/-- **`BackStep` holds.** -/
theorem backStep : BackStep := by
  intro W hA h z hz hz0 hv
  obtain ⟨ε, hε, hm⟩ := exists_miss hA hz0
  obtain ⟨τ, hτ, hM⟩ := h ε hε
  obtain ⟨z', h1, -, h2, h3⟩ := vis_pull hA (fun s hs => hm s (hs.trans_lt hτ)) hv
  refine hM z' (h2 hz) (fun h0 => hm τ hτ ?_) h3
  rw [← h1, h0]
  simp [radialTip, RadSew.shiftW]

/-- **Turns.** -/
theorem inv_T3 : N56_6Fin.Inv T3 := by
  intro W c hA hA' h z hz hz0 ⟨t, ht, htz⟩
  have hc : ∀ x y : ℝ, cis (x + y) = cis x * cis y := fun x y => N38_6Fin.cis_mul x y
  have e : ∀ s, radialTip (fun t => c + W t) s = cis c * radialTip W s := fun s =>
    N20_1.radialTip_rotate hA.cont (hA.gen0 s) c (hA'.gen0 s)
  have hne : cis c ≠ 0 := SW.cis_ne_zero c
  have hw : radialTip W (t 0) ∈ circle := by
    have h1 := mem_sphere_zero_iff_norm.1 hz
    rw [← htz 0, e, norm_mul, norm_cis, one_mul] at h1
    exact mem_sphere_zero_iff_norm.2 h1
  refine h _ hw (fun h0 => hz0 ?_) ⟨t, ht, fun i => mul_left_cancel₀ hne ?_⟩
  · rw [← htz 0, e, h0, hc]
  · rw [← e, ← e, htz i, htz 0]

/-- **`StartStep` holds.** -/
theorem startStep : StartStep := by
  intro μ hgood w x hx
  have hq : (0 : ℝ) < 8 := by norm_num
  have hρ : (-2 : ℝ) < 2 := by norm_num
  have hrest : ∀ᵐ r ∂OneRadial 8 2 μ w x, ∀ b : ℚ, (b : ℝ) ∈ Ioo 0 (2 * π) → ∀ N : ℕ,
      N20_1.levelStop (b : ℝ) 0 N r < N → AllGen (r.rest (N20_1.levelStop (b : ℝ) 0 N r)).W →
        T3 (r.rest (N20_1.levelStop (b : ℝ) 0 N r)).W := by
    refine ae_all_iff.2 fun b => ?_
    by_cases hb : (b : ℝ) ∈ Ioo 0 (2 * π)
    · obtain ⟨S, hS, hSD, hS1⟩ := N56_6Fin.full_set inv_T3 hq hρ (Ioo_subset_Icc_self hb) fun w => hgood w b hb
      exact (ae_all_iff.2 fun N : ℕ => N56_1Fin.restart_mem (w := w) hS hq hρ hx hS1 N).mono fun r h _ N hN hA => hSD _ (h N hN) hA
    · exact .of_forall fun r h => absurd h hb
  filter_upwards [hrest, gap_moves (w := w) (μ := μ) hq hρ hx, N23_1Fin.ae_allGen (w := w) (μ := μ) hq hρ hx] with r h1 h2 hA ε hε
  obtain ⟨hcont, h0, hI, hmv⟩ := h2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 from half_pos (NNReal.coe_pos.2 hε))
  obtain ⟨t, ht, hne⟩ := hmv n
  have htε : t < ε := by
    refine ht.trans_lt (NNReal.coe_lt_coe.1 ?_)
    unfold early
    push_cast
    linarith
  have hval : ∃ b : ℚ, (b : ℝ) ∈ Ioo 0 (2 * π) ∧ ∃ u ≤ t, r.oneGap u = b := by
    rcases lt_or_gt_of_ne (show r.oneGap t ≠ r.oneGap 0 by rw [h0]; exact hne) with h | h
    · obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn h
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t) hcont.continuousOn ⟨hb1.le, hb2.le⟩
      exact ⟨b, ⟨(hI t).1.trans_lt hb1, hb2.trans_le (hI 0).2⟩, u, hu.2, he⟩
    · obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn h
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hcont.continuousOn ⟨hb1.le, hb2.le⟩
      exact ⟨b, ⟨(hI 0).1.trans_lt hb1, hb2.trans_le (hI t).2⟩, u, hu.2, he⟩
  obtain ⟨b, hb, u, hut, hu⟩ := hval
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hle : N20_1.levelStop (b : ℝ) 0 N r ≤ t := (N20_1.levelStop_le_iff hcont hN).2 ⟨u, ⟨zero_le, hut⟩, hu⟩
  exact ⟨_, hle.trans_lt htε, h1 b hb N (hle.trans_lt hN) (N28_1Fin.allGen_shift hA _)⟩

end IGBlueprint.Lib.N56_13Fin
