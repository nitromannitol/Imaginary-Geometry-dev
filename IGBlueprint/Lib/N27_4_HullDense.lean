import IGBlueprint.Lib.N27_4_JointSet
import IGBlueprint.Lib.N27_4_LinkFacts

/-! The exterior of a filled hull is dense along its boundary and the map has limits there (Node 27.4, card 144). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem link_hullMap {K : Set ℂ} (hh : IsHPHull (fillH K)) (w : ℂ) :
    hullMap K w ≠ 0 ↔ w ∈ H \ fillH K := by
  constructor
  · intro h
    by_contra hc
    exact h (if_neg hc)
  · intro hw h0
    have h1 : 0 < (ConformalImage.mapOut (fillH K) w).im :=
      (ConformalImage.isMapOut_mapOut hh).1.2.mapsTo hw
    have h2 : ConformalImage.mapOut (fillH K) w = 0 := (if_pos hw).symm.trans h0
    rw [h2, Complex.zero_im] at h1
    exact lt_irrefl _ h1

theorem hull_dense {K : Set ℂ} (hh : IsHPHull (fillH K)) (z : ℂ) :
    z ∈ closure (H \ fillH K) ↔
    ∀ m : ℕ, ∃ i : ℕ, ‖denseHPt i - z‖ < 1 / ((m : ℝ) + 1) ∧ hullMap K (denseHPt i) ≠ 0 := by
  constructor
  · intro hz m
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 hz (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
    have ho : IsOpen ((H \ fillH K) ∩ Metric.ball z (1 / ((m : ℝ) + 1))) :=
      hh.isOpen.inter Metric.isOpen_ball
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho w ⟨hw, by rw [Metric.mem_ball, dist_comm]; exact hd⟩
    obtain ⟨i, hi⟩ := dense_range_denseHPt w hw.1 r hr
    have h2 := hb (show denseHPt i ∈ Metric.ball w r by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hi)
    refine ⟨i, ?_, (link_hullMap hh _).2 h2.1⟩
    rw [← dist_eq_norm]
    exact h2.2
  · intro h
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, h1, h2⟩ := h m
    refine ⟨denseHPt i, (link_hullMap hh _).1 h2, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact h1.trans hm

theorem hull_tip_limit {K : Set ℂ} (hh : IsHPHull (fillH K)) {z : ℂ}
    (hz : z ∈ closure (H \ fillH K)) {u : ℝ}
    (ht : Tendsto (ConformalImage.mapOut (fillH K)) (𝓝[H \ fillH K] z) (𝓝 (u : ℂ))) :
    hullTip K z = u := by
  have hx : ∀ m : ℕ, ∃ i : ℕ, ‖denseHPt i - z‖ < 1 / ((m : ℝ) + 1) ∧
      hullMap K (denseHPt i) ≠ 0 := (hull_dense hh z).1 hz
  have hs := fun m => Nat.find_spec (hx m)
  have h1 : Tendsto (fun m => denseHPt (Nat.find (hx m))) atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => (hs m).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m => denseHPt (Nat.find (hx m))) atTop (𝓝[H \ fillH K] z) :=
    tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun m => (link_hullMap hh _).1 (hs m).2⟩
  have h3 : Tendsto (fun m => (ConformalImage.mapOut (fillH K) (denseHPt (Nat.find (hx m)))).re)
      atTop (𝓝 u) := (Complex.continuous_re.tendsto (u : ℂ)).comp (ht.comp h2)
  unfold hullTip
  refine Tendsto.limUnder_eq (h3.congr fun m => ?_)
  rw [dif_pos (hx m)]
  exact congrArg Complex.re (if_pos ((link_hullMap hh _).1 (hs m).2)).symm

end IGBlueprint.Lib.N27_4
