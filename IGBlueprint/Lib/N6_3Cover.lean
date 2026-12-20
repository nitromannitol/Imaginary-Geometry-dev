import IGBlueprint.Lib.N6_3Pair
import IGBlueprint.Lib.N14_2Null

/-!
# Node 6.3: almost sure facts behind the countable cover

IG.tex 2381-2388: "choose `y` beyond the whole prefix through the last visit to `[-M, 0]` and `e`
by avoidance of `y`." For a legal word with ordinary variance:

* `ae_avoid_nat`: the chord almost surely avoids every positive integer (node 14.2's polar
  points, `N14_2.ordinary_polar`);
* `ae_box_cover`: hence, almost surely, for every positive integer `y` all small `e` have the
  chord missing the box `B̄(y - e/2, 2e)` of the interval comparison (`N6_3Pair`);
* `eventually_avoid`: a curve whose end lies outside a closed set stays outside it on a final
  time interval; with the almost sure end at `pole` (`N6_3.ae_finish_legal`) this gives
  `ae_last_visit`: every compact real segment is visited for the last time before a rational
  time below one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Cover

open IGBlueprint IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair

/-- **Avoidance of the integers**: a legal chord with ordinary variance almost surely avoids
every positive integer. -/
theorem ae_avoid_nat {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, ∀ n : ℕ, 0 < n → realPt n ∉ c.trace := by
  rw [ae_all_iff]
  intro n
  by_cases hn : 0 < n
  · filter_upwards [N14_2.ordinary_polar hk hw (x := (n : ℝ)) (by exact_mod_cast hn.ne')]
      with c hc _
    exact hc
  · exact Filter.Eventually.of_forall fun c h => absurd h hn

/-- **The box part of the cover**: almost surely, for every positive integer `y`, all small `e`
have the chord missing the box `B̄(y - e/2, 2e)`. -/
theorem ae_box_cover {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, ∀ n : ℕ, 0 < n → ∃ ε > 0, ∀ e, 0 < e → e < ε →
      c ∈ Miss (oneBox ((n : ℝ) - e / 2) (2 * e)) := by
  filter_upwards [ae_avoid_nat hk hw] with c hc n hn
  exact miss_of_not_mem (hc n hn)

/-- **A final time interval outside a closed set**: if the end of a curve lies outside a closed
set, the curve stays outside it from some rational time below one on. -/
theorem eventually_avoid {c : Curve} {K : Set Sph} (hK : IsClosed K) (hf : c.finish ∉ K) :
    ∃ q : ℚ, (q : ℝ) < 1 ∧ ∀ t ∈ Icc (q : ℝ) 1, c.run t ∉ K := by
  have hcont := (N17_2Window.continuous_run c).continuousAt (x := 1)
  have hnhds : c.run ⁻¹' Kᶜ ∈ 𝓝 (1 : ℝ) := hcont.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hf)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show 1 - δ < 1 by linarith)
  refine ⟨q, hq2, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- **The last visit to a compact real segment** comes before a rational time below one, almost
surely and simultaneously for all integer segments. -/
theorem ae_last_visit {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, ∀ a b : ℤ, ∃ q : ℚ, (q : ℝ) < 1 ∧
      ∀ t ∈ Icc (q : ℝ) 1, c.run t ∉ realPt '' Icc (a : ℝ) b := by
  filter_upwards [N6_3.ae_finish_legal hk hw] with c hc a b
  refine eventually_avoid ?_ ?_
  · exact (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  · rw [hc]
    rintro ⟨x, -, hx⟩
    exact OnePoint.coe_ne_infty _ hx

end IGBlueprint.Lib.N6_3Cover
