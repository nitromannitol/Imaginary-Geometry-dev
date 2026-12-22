import IGBlueprint.S03
import IGBlueprint.Lib.N5_3SampledBoth
import IGBlueprint.Lib.N5_3PairPatchKernel
import IGBlueprint.Lib.N5_3FullLawReduction
import IGBlueprint.Lib.N5_3YuRectangle
import IGBlueprint.Lib.N15_5Assembly

/-!
# Node 15.5: subcritical root application (`flowing k`, no `WangWuLevel` carrier)

Specializes `N5_3Complete.two_angle_reads` to `flowing k` using `N5_3.all_word_rectangle`
(removing the `k = 4` `WangWuLevel` branch completely) and instantiates the standard-only
theorem `N15_5.n15_5_of_n3_2_and_subcritical` with declared ancestor `IGBlueprint.n3_2`.

Every proof step in `N15_5LeftFree`, `N15_5PlaneArms`, `N15_5CriticalExchange`, `N15_5Accumulate`,
`N15_5HitTransfer`, and `N15_5Assembly` uses only `[propext, Classical.choice, Quot.sound]`; the
only inherited non-strict carriers of `n15_5_root` are the two reviewed carriers already
inherited from declared ancestor `IGBlueprint.n3_2` (`External.Yu.prop_2_1` and
`External.Zhan.one_force_rev`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_5

open IGBlueprint IGBlueprint.Lib.N5_3

/-- Subcritical (`flowing k`) specialization of `N5_3.two_angle_reads`, using only
`N5_3.all_word_rectangle` (`External.Yu.prop_2_1`, no `k = 4` / `WangWuLevel` branch). -/
theorem subcritical_two_angle_reads : SubcriticalTwoAngleReads := by
  intro Ω _ P hP k d hk hd w v hw hv h H L R hL hR
  letI := hP
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨F, G, hF, hG, hFc, hFg, hGc, hGg, hFb, hGb⟩ := sampled_both_explicit hko hd hw hv h
  have hpair : (paired k w).map (fun z => (z.1, F z)) =
      (paired k v).map (fun z => (G z, z.1)) := by
    apply sampled_pair_eq_of hko hw hv hFg hGg
    intro A B hA hB
    exact all_word_rectangle hk hd hw hv h hA hB
  have hfull := sampled_full_law hko hd hw hv h hF hG hFg hGg hFb hGb hpair
  exact actual_reads_of_full_law hko hw hv hL hR hF hG hFc hGc hfull

theorem n15_5_root (K : ℝ) (hK : narrow K) (r : ℝ) (hr : r ∈ Ioc (-2) (-dual K / 2)) :
    let k := dual K
    (∃! μ, PlaneArms k r μ) ∧
    ∀ μ, PlaneArms k r μ →
      (∀ᵐ a ∂μ, let D₀ := incident a.2 (-1)
        D₀.ofChord a.2 ∧ D₀.base = Side.left.physicalRay) ∧
      (r = -k / 2 → μ.map exchangeArms = μ) ∧
      ∀ r' ∈ Ioc (-2) (-k / 2), PlaneArms k r' (μ.map exchangeArms) ↔ r = -k / 2 ∧ r' = r :=
  n15_5_of_n3_2_and_subcritical K hK r hr
    (fun k a b hk ha hb => (n3_2 k a b hk ha hb).1)
    subcritical_two_angle_reads

end IGBlueprint.Lib.N15_5
