import IGBlueprint.Lib.N58_1FinSkp
import IGBlueprint.Lib.N51_1FinTreCha
import IGBlueprint.Lib.N51_1FinTreDet
import IGBlueprint.Lib.N43_3FinAsm
import IGBlueprint.Lib.N9_8D

/-!
# Node 58.1, the step `ReadStep`: the interval in the half-plane

`cut_of`: the past of a target is a `Cut` of itself. `av_of_free`: a free circle point is available at an earlier time. `arc_real`: an arc of the
circle contains the image of a real interval. `readStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_3Fin
open IGBlueprint.Lib.N51_1Fin
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_iff av_time Cut marked_of)
open IGBlueprint.Lib.N1_1 (part_zero_one)

/-- The past of a target ends at the full fusion of the target. -/
theorem cut_of {d : Fusion} (hu : d.u ∈ H) (hR : Run d.a (Fusion.r d)) : Cut (Fusion.past d) (Fusion.past d) d.u := by
  have hv := (marked_of hu hR).1
  have hs := cut_side hR.whole hR.gen hu (Fusion.time d)
  exact ⟨hu, ⟨1, ⟨zero_le_one, le_rfl⟩, part_zero_one _⟩, hs.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩

theorem toH_zero (u : ℂ) : toH u 0 = pt u := by
  unfold toH
  rw [N33_1Fin.diskToHalf_pt zero_ne_one]
  simp [N33_1Fin.dh]

/-- A free circle point is available with the target. -/
theorem av_of_free {W : Angle} (hA : IGBlueprint.Lib.N23_1Fin.AllGen W) {u : ℂ} (hu : u ∈ H) {t : ℝ≥0} {B : Curve}
    (hB : B.trace = toH u '' (radialTip W '' Icc 0 t)) {x : ℝ} (hx : Free W t x) : Av (toH u (cis x)) (pt u) B := by
  have hE : ∀ z ∈ radialTip W '' Icc 0 t, ‖z‖ ≤ 1 := by rintro _ ⟨s, -, rfl⟩; exact norm_tip hA s
  have hdom : radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := (hA.gen0 t).2.2.2.2.2
  have hne : (radialDomain W t).Nonempty := ⟨_, (hA.gen0 t).2.2.1.mapsTo (show (0 : ℂ) ∈ D from Metric.mem_ball_self one_pos)⟩
  have h0 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by
    rw [hdom] at hne; exact connectedComponentIn_nonempty_iff.1 hne
  have hcell : B.atPoint u = toH u '' radialDomain W t := by
    unfold Curve.atPoint
    rw [hB, ← toH_zero u, ← comp_toH hu hE h0, ← hdom]
  have hu' : pt u ∉ B.trace := (N51_1Fin.Tre.atPoint_sub (cell_at hA hu hB).1).2
  refine (av_iff hu hu').2 ⟨?_, ?_⟩
  · rw [hB]
    rintro ⟨z, ⟨s, hs, rfl⟩, he⟩
    refine hx.1 s hs.2 ?_
    have := congrArg (toD u) he
    rwa [toD_toH hu (norm_tip hA s), toD_toH hu (norm_cis x).le] at this
  · rw [hcell]
    exact image_closure_subset_closure_image (continuous_toH hu) (mem_image_of_mem _ hx.2)

/-- Every circle point near `cis x` has an angle near `x`. -/
theorem angle_near (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ z in 𝓝 (cis x), ‖z‖ = 1 → ∃ y, |y - x| < δ ∧ cis y = z := by
  have hc : ContinuousAt (fun z : ℂ => (z / cis x).arg) (cis x) := by
    refine ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => z / cis x) ?_ (continuousAt_id.div_const _)
    rw [div_self (SW.cis_ne_zero x)]
    exact Complex.continuousAt_arg Complex.one_mem_slitPlane
  have h0 : (cis x / cis x).arg = 0 := by rw [div_self (SW.cis_ne_zero x), Complex.arg_one]
  have h1 := hc (Metric.ball_mem_nhds _ hδ)
  filter_upwards [h1] with z hz hz1
  rw [mem_preimage, h0, Metric.mem_ball, Real.dist_eq, sub_zero] at hz
  refine ⟨x + (z / cis x).arg, by rwa [add_sub_cancel_left], ?_⟩
  rw [← cis_mul_cis]
  have h2 : ‖z / cis x‖ = 1 := by rw [norm_div, hz1, norm_cis, div_one]
  have h3 := Complex.norm_mul_exp_arg_mul_I (z / cis x)
  rw [h2, Complex.ofReal_one, one_mul] at h3
  rw [show cis (z / cis x).arg = z / cis x from h3, mul_div_cancel₀ _ (SW.cis_ne_zero x)]

/-- **An arc of the circle contains the image of a real interval off zero.** -/
theorem arc_real {u : ℂ} (hu : u ∈ H) {α β : ℝ} (h : α < β) : ∃ a b : ℝ, a < b ∧ ∀ y ∈ Ioo a b, y ≠ 0 ∧ ∃ x ∈ Ioo α β, toH u (cis x) = realPt y := by
  obtain ⟨α', β', h1, h2, h3⟩ := trim h (toD u pole)
  obtain ⟨x₀, hx₀⟩ := exists_between h1
  have hf := toH_frontier hu (norm_cis x₀)
  obtain ⟨y₀, hy₀⟩ : ∃ y : ℝ, toH u (cis x₀) = realPt y := by
    rcases N43_3Fin.real_or_pole hf with h4 | h4
    · refine absurd ?_ (h3 x₀ hx₀)
      rw [← h4, toD_toH hu (norm_cis x₀).le]
    · exact h4
  have hreal : ∀ y : ℝ, realPt y ∈ closure half := N9_8.realPt_mem_closure_half
  have hc : Continuous fun y : ℝ => toD u (realPt y) := (continuousOn_toD hu).comp_continuous
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hreal
  have e0 : toD u (realPt y₀) = cis x₀ := by rw [← hy₀, toD_toH hu (norm_cis x₀).le]
  have h5 := angle_near x₀ (lt_min (sub_pos.2 hx₀.1) (sub_pos.2 hx₀.2))
  rw [← e0] at h5
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hc.continuousAt h5)
  have key : ∀ y ∈ Ioo a b, ∃ x ∈ Ioo α β, toH u (cis x) = realPt y := fun y hy => by
    have hyf : realPt y ∈ frontier half := N17_2Far.pt_real_mem y
    obtain ⟨x, hx1, hx2⟩ := hsub hy (norm_toD_frontier hu hyf)
    refine ⟨x, h2 ?_, by rw [hx2, toH_toD hu (hreal y)]⟩
    have a1 := (abs_lt.1 (hx1.trans_le (min_le_left _ _))).1
    have a2 := (abs_lt.1 (hx1.trans_le (min_le_right _ _))).2
    constructor <;> linarith
  rcases le_or_gt b 0 with h6 | h6
  · exact ⟨a, b, hab.1.trans hab.2, fun y hy => ⟨(hy.2.trans_le h6).ne, key y hy⟩⟩
  · exact ⟨max a 0, b, max_lt (hab.1.trans hab.2) h6, fun y hy =>
      ⟨((le_max_right _ _).trans_lt hy.1).ne', key y ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩⟩⟩

/-- **The interval read in the half-plane.** -/
theorem readStep : ReadStep := by
  rintro d hu hR ⟨α, β, hαβ, hS⟩
  obtain ⟨a, b, hab, h⟩ := arc_real hu hαβ
  have hv := (marked_of hu hR).1
  refine ⟨a, b, hab, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hy0, x, hx, he⟩ := h y hy
  refine ⟨fun h0 => hy0 (N9_8.realPt_injective (by rw [h0]; unfold realPt; simp)), ?_, fun t ht => ?_⟩
  · have htr : (Fusion.past d).trace = toH d.u '' (radialTip (Fusion.r d).W '' Icc 0 (Fusion.time d)) := cut_trace hR.whole hu (Fusion.time d)
    rw [htr, ← he]
    rintro ⟨z, ⟨s, hs, rfl⟩, h1⟩
    refine (hS x hx).1 s hs.2 ?_
    have := congrArg (toD d.u) h1
    rwa [toD_toH hu (norm_tip hR.gen s), toD_toH hu (norm_cis x).le] at this
  · obtain ⟨s, hs, hB⟩ := cut_strict hR.whole hu hv.1 (N51_1Fin.Tre.strict_part (cut_of hu hR).len ht)
    rw [← he]
    exact av_time.2 (av_of_free hR.gen hu hB ((hS x hx).2 s hs))

end IGBlueprint.Lib.N58_1Fin
