import IGBlueprint.Lib.N79_1FedBegFld
import IGBlueprint.Lib.N79_1PosStaLin

/-!
# `BeginStep` of node 79.1: the two curves up to the small crosscut

`left_curve`: the chord of `w` up to the crosscut, read by `Υ`, is the image under `bigJ` of its segment in the first launch.
`right_curve`: the line of the steps, stopped at the half disc and then at the crosscut, is the image under `bigJ` of the segment of its chord in the
second launch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedBeg

open IGBlueprint
open IGBlueprint.Lib.N6_3Nest (semiNest semiNest_valid)
open IGBlueprint.Lib.N79_1Fed (Cht)
open IGBlueprint.Lib.N79_1PosSta (flatA flatB outer_closed arc_sub zero_arc launch_through through_stop Arc)

variable {Υ : ℂ → ℂ} {α : ℂ → ℝ} {δ c ε s y : ℝ} {w W : Word}

/-- The closed half disc of the common coordinate. -/
abbrev Shell : Set Sph := closure (onSphere (semiNest 1).outer.inside)

/-- The common coordinate, sent to the coordinate of the edge. -/
def bigJ (Υ : ℂ → ℂ) (s : ℝ) : SphereMap := fun x => pt (Υ ((s : ℂ) * value x))

/-- `Υ` on the sphere. -/
def seenBy (Υ : ℂ → ℂ) : SphereMap := fun x => pt (Υ (value x))

theorem shell_ball {z : ℂ} (hz : ‖z‖ ≤ 3) : z ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.2 (by linarith)

theorem im_nonneg (h : Cht Υ 0 δ) {z : ℂ} (hz : z ∈ ball (((0 : ℝ) : ℂ)) δ) (h0 : 0 ≤ z.im) : 0 ≤ (Υ z).im := by
  rcases h0.eq_or_lt with h1 | h1
  · exact (ups_zero h hz h1.symm).ge
  · exact (h.up z hz h1).le

theorem bigJ_right (hB : (flatB W (gee Υ s y) α).valid (semiNest 1)) :
    EqOn (translate ((-y : ℝ) : ℂ) ∘ (flatB W (gee Υ s y) α).embed) (bigJ Υ s) Shell ∧ InjOn (bigJ Υ s) Shell := by
  have e : EqOn (translate ((-y : ℝ) : ℂ) ∘ (flatB W (gee Υ s y) α).embed) (bigJ Υ s) Shell := fun x _ => by
    show pt (Υ ((s : ℂ) * value x) + (y : ℂ) + ((-y : ℝ) : ℂ)) = pt (Υ ((s : ℂ) * value x))
    congr 1; push_cast; ring
  exact ⟨e, ((N79Edges.translate_injective' _).comp_injOn hB.2.2.2.1).congr e⟩

/-- **The chord of `w`.** -/
theorem left_curve (h : Cht Υ 0 δ) (hs : 0 < s) (hsδ : 4 * s ≤ δ) (hA : (flatA w s).valid (semiNest 1)) {K : Curve} (h0 : K.start = pt 0)
    (hc : K.trace ⊆ closure half) : ∃ v ∈ Ioc (0:ℝ) 1, (∀ t ∈ Icc 0 v, ∃ z ∈ ball (((0 : ℝ) : ℂ)) δ, 0 ≤ z.im ∧ K.run t = pt z) ∧
      (K.part 0 v).map (seenBy Υ) = ((flatA w s).segment (semiNest 1) K).map (bigJ Υ s) := by
  have hN := semiNest_valid (one_pos : (0:ℝ) < 1)
  have hKc : IsCompact Shell := isClosed_closure.isCompact
  set V := (flatA w s).embed '' Arc with hV
  have hVc : IsClosed V := ((N19_2.isCompact_trace _).image_of_continuousOn (hA.2.2.1.mono arc_sub)).isClosed
  have m0 : pt 0 ∈ Shell := by
    refine closure_minimal (s := pt '' halfDisk 3) ?_ isClosed_closure (image_closure_subset_closure_image OnePoint.continuous_coe ⟨0, ?_, rfl⟩)
    · rw [← N79_1PosSta.outer_points]; exact subset_closure
    · have h1 := N79_1PosSta.near_bot (x := 0) (by simp)
      refine mem_closure_of_tendsto (f := id) (b := 𝓝[H] (0 : ℂ)) (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 3)), self_mem_nhdsWithin] with u h1 h2 using ⟨h2, h1⟩
  have h0V : K.run 0 ∉ V := by
    rintro ⟨x, hx, e⟩
    have e1 : (flatA w s).embed x = (flatA w s).embed (pt 0) := e.trans (h0.trans hA.2.1.symm)
    exact zero_arc (hA.2.2.2.1 (arc_sub hx) m0 e1 ▸ hx)
  have hτ := N15_3G1Cut.firstTime_mem K V
  have htr := N5_4.segment_trace_closed hN hA h0 hc
  have hsub := N4_1.segment_trace_subset hN hA h0 hc
  have hpos : ∀ x ∈ Shell, ∃ z ∈ ball (((0 : ℝ) : ℂ)) δ, 0 ≤ z.im ∧ (flatA w s).embed x = pt z := fun x hx => by
    obtain ⟨z, rfl, h1, h2⟩ := outer_closed hx
    exact ⟨(s : ℂ) * z, scale_ball hs hsδ (shell_ball h1), by rw [Complex.im_ofReal_mul]; exact mul_nonneg hs.le h2, rfl⟩
  refine ⟨K.firstTime V, ⟨N27_4.firstTime_pos hVc h0V, hτ.2⟩, fun t ht => ?_, ?_⟩
  · have h1 : K.run t ∈ (K.through V).trace := by rw [N6_3Fin.trace_through]; exact ⟨t, ht, rfl⟩
    obtain ⟨x, hx, e⟩ := hsub h1
    obtain ⟨z, z1, z2, z3⟩ := hpos x (N4_1.closure_inner_subset hN hx)
    exact ⟨z, z1, z2, e.symm.trans z3⟩
  · have hYc : ContinuousOn (seenBy Υ) ((flatA w s).embed '' Shell) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, z1, -, z3⟩ := hpos x hx
      rw [z3]
      refine (ContinuousAt.comp (x := pt z) (g := pt) OnePoint.continuous_coe.continuousAt ?_).continuousWithinAt
      exact ContinuousAt.comp (x := pt z) (g := Υ) (h.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds z1)) (SphereRiemann.continuousAt_value z)
    show (K.through V).map _ = _
    rw [hV, ← N5_4.segment_map_embed hN hA h0 hc,
      N17_2Chart.map_map hKc (hKc.image_of_continuousOn hA.2.2.1) htr hA.2.2.1 (mapsTo_image _ _) hYc]
    rfl

/-- **The line of the steps.** -/
theorem right_curve (h : Cht Υ 0 δ) (hs : 0 < s) (hsδ : 4 * s ≤ δ) (hS : Small Υ c ε s) (hB : (flatB W (gee Υ s y) α).valid (semiNest 1))
    {L : Curve} (h0 : L.start = pt 0) (hc : L.trace ⊆ closure half) :
    ((L.map (translate ((-y : ℝ) : ℂ))).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ).through (bigJ Υ s '' Arc) =
      ((flatB W (gee Υ s y) α).segment (semiNest 1) L).map (bigJ Υ s) := by
  have hN := semiNest_valid (one_pos : (0:ℝ) < 1)
  obtain ⟨e, hi⟩ := bigJ_right hB
  have htc := N30_2Trace.continuous_translate ((-y : ℝ) : ℂ)
  have hJc : ContinuousOn (bigJ Υ s) Shell := (htc.comp_continuousOn hB.2.2.1).congr e.symm
  have hV : IsClosed (bigJ Υ s '' Arc) := ((N19_2.isCompact_trace _).image_of_continuousOn (hJc.mono arc_sub)).isClosed
  have e1 := launch_through hN hB htc.continuousOn e hi h0 hc
  have htr := N5_4.segment_trace_closed hN hB h0 hc
  rw [← e1]
  refine through_stop hV (disjoint_left.2 fun x hx hx' => hx' ?_)
  rw [e1, N4_1.trace_map_compact isClosed_closure.isCompact htr hJc] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨z, rfl, h2, h3⟩ := outer_closed (htr hu)
  refine ⟨Υ ((s : ℂ) * z), ⟨im_nonneg h (scale_ball hs hsδ (shell_ball h2)) ?_, hS z h2 h3⟩, rfl⟩
  rw [Complex.im_ofReal_mul]; exact mul_nonneg hs.le h3

end IGBlueprint.Lib.N79_1FedBeg
