import IGBlueprint.Lib.N78_MyiKoe
import IGBlueprint.Lib.N78_MubFlw
import IGBlueprint.Lib.N78_KmcLip
import IGBlueprint.Lib.N37_3Opening

/-!
# Node 78.1, `GrowStep`: `flowMean` is Lipschitz in the scale of the boundary

The bound of `N78_Kmc.mean_lip` has one constant for all times, so it goes to the limit at the closing time (`flow_scl`), which is the same for all
points of a ball off the curve. The height in a strip has the same property (`im_scl`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Myi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.E3 (flowMean IsRunOf)

/-- The mean of a word is bounded on `H`. -/
theorem word_bdd (k : ℝ) (w : Word) : ∃ C : ℝ, ∀ z ∈ H, |w.mean k z| ≤ C := by
  obtain ⟨C, hC⟩ := (N37_3.mean_spec k w).2.1
  exact ⟨C, hC⟩

open IGBlueprint.Lib.N78_Kmv (drv cont_drv close_neBot)
open IGBlueprint.Lib.N4_5ClosingMean (closing)
open IGBlueprint.Lib.N18_1Fin (toClose)

/-- **The mean of a run is Lipschitz in the scale of the curve.** -/
theorem flow_scl {k : ℝ} {w : Word} {a : Stage} (hF : N7_3Fin.Facts w a) (h : IsRunOf w a.path a) (hl : 0 < a.life) (hL : N78_Mvc.Lims k w a) :
    ∃ C : ℝ, 0 ≤ C ∧ Scl (H \ a.path.finiteTrace) C (flowMean k w a.path) := by
  obtain ⟨C, hC0, hLip⟩ := N78_Kmc.mean_lip k w
  refine ⟨C, hC0.le, fun z r hr hsub y hy y' hy' => ?_⟩
  have hsub1 : ball z r ⊆ H \ a.path.finiteTrace := (ball_subset_ball (by linarith)).trans hsub
  have hzb : z ∈ ball z (2 * r) := mem_ball_self (by positivity)
  have hzr : z ∈ ball z r := mem_ball_self hr
  have hz := hsub hzb
  have hne : (toClose a z).NeBot := close_neBot hF hl hz.1
  have hcl : ∀ y ∈ ball z r, toClose a y = toClose a z := fun y hy => by
    unfold toClose
    rw [N18_1Fin.closing_const hF.gen (convex_ball z r).isPreconnected hsub1 hy hzr]
  have lim : ∀ y ∈ ball z r, Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s y) (toClose a z) (𝓝 (flowMean k w a.path y)) := fun y hy => by
    rw [← hcl y hy]; exact N78_Mvc.lim_flow hF h hl hL (hsub1 hy)
  refine le_of_tendsto ((lim y hy).sub (lim y' hy')).abs ?_
  filter_upwards [N18_1Fin.eventually_lt_close (a := a) z] with s hs
  exact hLip (cont_drv hF) s hr (fun x hx => ⟨(hsub hx).1, Set.disjoint_left.1
    (N4_5CompactMeanLimit.disjoint_hull hF.gen (convex_ball z _).isPreconnected hsub hzb hs) hx⟩) hy hy'

/-- **The mean of the flow in a univalent map** into the half plane off the curve. -/
theorem flow_bound (k : ℝ) (w : Word) {c : Curve} (hs : c.Simple) {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g H) (hi : InjOn g H)
    (hm : MapsTo g H (H \ c.finiteTrace)) (r : ℝ) : chartBound (fun z => flowMean k w c (g z)) r := by
  by_cases h : ∃ a, IsRunOf w c a
  · obtain ⟨a, ha⟩ := h
    have hp : a.path = c := ha.2.2.2
    subst hp
    obtain ⟨C, hC, hF⟩ := flow_scl (k := k) (N78_Mub.facts_of_run ha hs) ha (N78_Mub.life_pos ha hs) (N78_Mub.lims_of_run ha hs)
    exact scl_bound hC hF hd hi hm r
  · obtain ⟨C, hC⟩ := word_bdd k w
    refine N43_5Fin.chartBound_bdd (C := C) fun z hz => ?_
    unfold flowMean
    rw [ite_eq_left (show g z ∈ QuantumZipper.H from (hm hz).1), dite_eq_right h]
    exact hC _ (hm hz).1

/-- The height in a strip. -/
theorem im_scl {M : ℝ} : Scl {z : ℂ | z.re ∈ Ioo 0 M} M fun z => z.im := by
  intro z r hr hb y _ y' _
  have h1 : 2 * r ≤ M := by
    have h2 : ∀ s ∈ Ioo (0 : ℝ) (2 * r), z.re + s < M ∧ 0 < z.re - s := fun s hs => by
      have a : ∀ t : ℝ, |t| < 2 * r → z + (t : ℂ) ∈ ball z (2 * r) := fun t ht => by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real]; exact ht
      have b := hb (a s (by rw [abs_of_pos hs.1]; exact hs.2))
      have c := hb (a (-s) (by rw [abs_neg, abs_of_pos hs.1]; exact hs.2))
      simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, mem_Ioo] at b c
      exact ⟨b.2, by linarith [c.1]⟩
    by_contra h3
    push Not at h3
    have h4 := h2 (max (M / 2) r) ⟨lt_max_of_lt_right hr, max_lt (by linarith) (by linarith)⟩
    linarith [h4.1, h4.2, le_max_left (M / 2) r]
  rw [← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans ?_
  have h5 : 1 ≤ M / r := by rw [le_div_iff₀ hr]; linarith
  nlinarith [norm_nonneg (y - y')]

end IGBlueprint.Lib.N78_Myi
