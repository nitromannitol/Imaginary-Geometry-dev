import IGBlueprint.Lib.N27_1Q14
import IGBlueprint.Lib.N27_3K8
import IGBlueprint.Lib.N27_1FinDsB
import IGBlueprint.Lib.N29_7FinFil
import IGBlueprint.Lib.N29_7FinCell

/-!
# Node 27.1, piece Q15: the receiver up to a live time is a fine plane ray

`ae_plane`: almost surely, at every live time `q` the ray read on its clock is a fine plane ray stopped at `q`.
The stopped rays in a countable family of windows are stopped fine plane rays (`N27_3K8.upper`), and every live
time comes before the exit from one of these windows (`N27_3K8.exists_window`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib

namespace IGBlueprint.Lib.N27_1Q15

/-- A fine plane ray leaves every bounded window. -/
theorem fine_leaves {e : PlaneRay} (he : N29_7Fin.Fine e) {W : Window} (h0 : (0 : ℂ) ∈ points W)
    (hW : IsCompact (closure (points W))) : N22_1Fin.Leaves W e := by
  have hexp : e.η = fun t => Complex.exp (e.tipLog t) := funext fun t => (he.exp t).symm
  refine N22_1Fin.leaves_of h0 (N27_1Fin.eta_bot he) (by rw [hexp]; exact he.cont.cexp) ?_
  obtain ⟨R, hR⟩ := hW.isBounded.exists_norm_le
  obtain ⟨t, ht⟩ := ((Real.tendsto_exp_atTop.comp he.line.hi).eventually_gt_atTop R).exists
  refine ⟨t, fun h => ?_⟩
  have h1 := hR _ (subset_closure h)
  rw [← he.exp t, Complex.norm_exp] at h1
  exact absurd h1 (not_le.2 ht)

/-- The stopped plane rays are stopped fine rays, in every window. -/
theorem refAe_fine {p : Seed} (hp : p.good) (hk : p.q < 4) (V O : Window) :
    N27_3K8.RefAe p V O fun _ g => ∃ e, N29_7Fin.Fine e ∧ g = e.exitRay V := by
  intro M n _
  filter_upwards [N29_7Fin.ae_ray_entrance hp hk] with y hy l using ⟨_, hy.2.addIndex _, rfl⟩

/-- **The receiver up to a live time is a stopped fine plane ray.** -/
theorem ae_plane {k : ℝ} (hk : flowing k) {U : Window} (hU : N27_3K1.Dom U 0) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {z : ℂ} {θ : ℝ} {h : Ω → Fld U} {γ : Ω → Ray}
    (hs : RaySample (.proper U 0) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ x ∂P, ∀ q, Ray.live (around U z) (γ x) q →
      ∃ e : PlaneRay, N29_7Fin.Fine e ∧ Ray.atClock (around U z) (γ x) q = e.absolute q := by
  have hp := N26_1Fin.flow_good k hk
  have hfits : (Background.proper U 0).fits (.flow k 0 0) :=
    ⟨.inl ⟨hU.1, hU.2.2.1, hU.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.1⟩
  have hr : ∀ᵐ x ∂P, N25_1Fin.Rg (.flow k 0 0) (around U z) (γ x) := N43_1Fin.ae_rg_one hp hfits hs
  have hfine : ∀ᵐ x ∂P, N28_2Fin.Fine (around U z) (γ x) :=
    N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits hs
  obtain ⟨W, hW⟩ := N25_1Fin.exists_wins (O := U) (z := z) hs.1
  have hstop : ∀ᵐ x ∂P, ∀ n, ∃ e, N29_7Fin.Fine e ∧ Ray.stop (around U z) (W n) (γ x) = e.exitRay (W n) := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨O, -, -, hO, -⟩ := N27_3K8.exists_windows (b := .proper U 0) (z := fun _ => z) (V := fun _ => W n)
      (fun _ => hW.zero n) (fun _ => hW.conn n) (fun _ => hW.cpt n) (fun _ => hW.sub n)
    exact N27_3K8.upper hp hfits hs (hO 0) (refAe_fine hp hk.2 (W n) (around O z))
  filter_upwards [hr, hfine, hstop] with x h1 h2 h3 q hq
  obtain ⟨n, hn⟩ := N27_3K8.exists_window h1 h2 hW hq
  obtain ⟨e, he, h4⟩ := h3 n
  refine ⟨e, he, ?_⟩
  have hin : insideCompactly (W n) (around U z) :=
    ⟨hW.cpt n, fun w hw => (N28_2Fin.points_around' U z).2 (hW.sub n w hw)⟩
  have hl := fine_leaves he (hW.zero n) (hW.cpt n)
  rw [N27_3K8.clock_stop h1 (hW.zero n) hin hn.le, h4]
  rw [h4] at hn
  have h5 : (e.exitRay (W n)).exitTime (W n) = e.exitTime (W n) :=
    N22_1Fin.exitTime_congr (N22_1Fin.SamePast.absolute e _) hl le_rfl
  rw [h5] at hn
  exact N22_1Fin.absolute_absolute e hn.le

end IGBlueprint.Lib.N27_1Q15
