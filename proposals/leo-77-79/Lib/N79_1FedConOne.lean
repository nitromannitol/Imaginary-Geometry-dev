import IGBlueprint.Lib.N79_1FedConLin
import IGBlueprint.Lib.N79_1FedConWrd

/-!
# `ContactStep` of node 79.1: one starting point

`matched`: 4.1 for the line of the word from `x` and the line of `b` from `Υ x`. `one_spot`: almost surely the line of the word from `x`, stopped at its
exit from the half disc of radius `r`, is a piece of a curve `N` whose image under the chart satisfies `Hits`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedCon

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Cht Back Reads)
open IGBlueprint.Lib.N79_1PosSta (flatA flatB flatA_valid matches_AB Dw Arc aff aff_cont aff_inj outer_closed arc_sub zero_arc launch_through
  ae_graph)
open IGBlueprint.Lib.N6_3Nest (semiNest semiNest_valid)
open IGBlueprint.Lib.N79_1Cov (discOut CoverHalf)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N5_2Fin (limL limR)

variable {Υ Φ : ℂ → ℂ} {a α : ℂ → ℝ} {x₀ δ c ε x r q v : ℝ} {b₀ b : Steps}

theorem lims_b (hb : b.valid) (h₁ : ∀ x ∉ b.changes, b.value x = v) (y : ℝ) : limL b.value y = v ∧ limR b.value y = v :=
  flat_lims hb one_pos fun t _ ht => h₁ t ht

theorem lims_b₀ (hb₀ : b₀.valid) (h₀ : ∀ x : ℝ, |x - x₀| < δ → x ∉ b₀.changes ∧ b₀.value x = v) {y : ℝ} (hy : |y - x₀| < δ) :
    limL b₀.value y = v ∧ limR b₀.value y = v := by
  obtain ⟨h1, h2⟩ := h₀ y hy
  obtain ⟨h3, h4⟩ := N5_2Fin.lim_eq_of_notMem hb₀ h1
  exact ⟨h3.trans h2, h4.trans h2⟩

theorem ready_b (hq : 0 < q) (hb₀ : b₀.valid) (hb : b.valid) (h₀ : ∀ x : ℝ, |x - x₀| < δ → x ∉ b₀.changes ∧ b₀.value x = v)
    (h₁ : ∀ x ∉ b.changes, b.value x = v) (hx : |x - x₀| < δ) (hW : (b₀.word q x 0).ready) (X : ℝ) : (b.word q X 0).ready := by
  obtain ⟨h1, h2⟩ := lims_b₀ hb₀ h₀ hx
  obtain ⟨h3, h4⟩ := lims_b hb h₁ X
  exact ready_flat hq hb₀ hb (h1.trans h3.symm) (h2.trans h4.symm) hW

/-- **4.1 for the two lines.** -/
theorem matched (hq : 0 < q) (hb₀ : b₀.valid) (hb : b.valid) (h₀ : ∀ x : ℝ, |x - x₀| < δ → x ∉ b₀.changes ∧ b₀.value x = v)
    (h₁ : ∀ x ∉ b.changes, b.value x = v) (hC : Cht Υ x₀ δ) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) (hW₀ : (b₀.word q x 0).ready) (X : ℝ) :
    ∃ α : ℂ → ℝ, Lift (ball 0 4) (near Υ x r) α ∧ (∀ t ∈ Ioo (-4 : ℝ) 4, α t = 0) ∧ (flatA (b₀.word q x 0) r).valid (semiNest 1) ∧
      (flatB (b.word q X 0) (near Υ x r) α).valid (semiNest 1) ∧ ∃ R : Fld Dw → Curve,
        (∀ᵐ g ∂(b₀.word q x 0).field q, R ((flatA (b₀.word q x 0) r).localField (semiNest 1) q g) =
          (flatA (b₀.word q x 0) r).segment (semiNest 1) (graphPath q (b₀.word q x 0) g)) ∧
        ∀ᵐ g ∂(b.word q X 0).field q, R ((flatB (b.word q X 0) (near Υ x r) α).localField (semiNest 1) q g) =
          (flatB (b.word q X 0) (near Υ x r) α).segment (semiNest 1) (graphPath q (b.word q X 0) g) := by
  have hW := ready_b hq hb₀ hb h₀ h₁ (by linarith) hW₀ X
  obtain ⟨-, n2, -, n4, -, n6, -⟩ := near_flat hC hr hin
  obtain ⟨α, a1, a2, a3⟩ := near_launch hC hr hin hW
  have a4 := flatA_valid hW₀ hr
  have hpt : ∀ t : ℝ, |t| < 4 → |r * t + x - x₀| < δ := fun t ht => by
    have h1 := abs_add_le (r * t) (x - x₀)
    rw [abs_mul, abs_of_pos hr] at h1
    rw [show r * t + x - x₀ = r * t + (x - x₀) by ring]
    nlinarith
  have m1 : ∀ t : ℝ, |t| < 4 → t ≠ 0 → r * t ∉ (b₀.word q x 0).marks := fun t ht h0 => by
    obtain ⟨l1, l2⟩ := lims_b₀ hb₀ h₀ (hpt t ht)
    rw [N5_2Fin.word_marks hb₀, not_or, not_not]
    exact ⟨mul_ne_zero hr.ne' h0, l1.trans l2.symm⟩
  have m2 : ∀ t : ℝ, |t| < 4 → t ≠ 0 → (near Υ x r t).re ∉ (b.word q X 0).marks := fun t ht h0 => by
    obtain ⟨l1, l2⟩ := lims_b hb h₁ ((near Υ x r t).re + X)
    rw [N5_2Fin.word_marks hb, not_or, not_not]
    refine ⟨fun h => h0 ?_, l1.trans l2.symm⟩
    have h2 : near Υ x r t = near Υ x r 0 := by rw [n4]; exact Complex.ext h (n6 t (abs_lt.1 ht))
    exact Complex.ofReal_eq_zero.1 (n2 (by rw [mem_ball_zero_iff, Complex.norm_real]; exact ht) (mem_ball_self (by norm_num)) h2)
  obtain ⟨-, R, -, r1, r2⟩ := (n4_1 q hq).1 (semiNest 1) (flatA (b₀.word q x 0) r) (flatB (b.word q X 0) (near Υ x r) α)
    (semiNest_valid one_pos) a4 a3 (matches_AB a1 a2 n4 m1 m2 fun t ht h0 => by
      rw [N5_2Fin.word_heights hq hb₀ _ _ (m1 t ht h0), N5_2Fin.word_heights hq hb _ _ (m2 t ht h0), (lims_b₀ hb₀ h₀ (hpt t ht)).2,
        (lims_b hb h₁ _).2])
  exact ⟨α, a1, a2, a4, a3, R, N5_4.graph_agreement_field hq hW₀.1 r1, N5_4.graph_agreement_field hq hW.1 r2⟩

theorem arc_out : (aff (r : ℂ) (x : ℂ)) '' Arc ⊆ discOut x r := by
  rintro _ ⟨s, hs, rfl⟩ ⟨ζ, ⟨-, h2⟩, e⟩
  have hs' : s ∈ (N6_3Nest.arc 1).trace := hs
  rw [N6_3Nest.arc_trace] at hs'
  obtain ⟨u, rfl⟩ := hs'
  have e' : ζ = (r : ℂ) * N6_3Nest.arcF 1 u + x := OnePoint.coe_injective e
  rw [e', add_sub_cancel_right, norm_mul, N6_3Nest.norm_arcF zero_le_one, mul_one, Complex.norm_real] at h2
  exact absurd h2 (not_lt.2 (Real.le_norm_self r))

/-- The points of the curves `N`. -/
def Pts (x r : ℝ) : Set Sph := {s | ∃ z : ℂ, ‖z‖ ≤ 3 ∧ 0 ≤ z.im ∧ s = pt (spot x r z)}

/-- **One starting point.** -/
theorem one_spot (hCov : CoverHalf) (hq : flowing q) (hb₀ : b₀.valid) (hb : b.valid) (hC : Cht Υ x₀ δ) (hB : Back Υ Φ a x₀ δ c ε)
    (h₀ : ∀ x : ℝ, |x - x₀| < δ → x ∉ b₀.changes ∧ b₀.value x = v) (h₁ : ∀ x ∉ b.changes, b.value x = v)
    {F : ℚ → Fld (halfDisc c ε) → Curve} (hF : ∀ y : ℚ, |y - c| < ε → (b.word q (-y) 0).ready → Reads q b c ε y (F y))
    (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) (hD : ∀ z : ℂ, ‖z‖ < 4 → ‖Υ (spot x r z) + c‖ < ε) (hW₀ : (b₀.word q x 0).ready) :
    ∀ᵐ h ∂b₀.law, ∃ N : Curve, N.Simple ∧ ((b₀.line q x 0 h).through (discOut x r)).subarc N ∧ N.trace ⊆ Pts x r ∧
      Hits q b c ε (fun y => F y (coordField (halfDisc c ε) Φ a (chi q) h)) (N.map (onPt Υ)) := by
  set X := (Υ x).re with hX
  have hyr : (X : ℂ) = Υ x := Complex.ext rfl (by simp [hC.real x (by linarith)])
  have hW := ready_b hq.1 hb₀ hb h₀ h₁ (by linarith) hW₀ X
  obtain ⟨α, a1, a2, a3, a4, R, r1, r2⟩ := matched hq.1 hb₀ hb h₀ h₁ hC hr hin hW₀ X
  have hJc := big_cont hC hr hin
  have hJi := big_inj hC hr hin
  have hAc : IsClosed (big Υ x r '' Arc) := ((N19_2.isCompact_trace _).image_of_continuousOn (hJc.mono arc_sub)).isClosed
  have h0o : pt 0 ∈ Out := by
    have h := N6_3Nest.semiNest_valid (one_pos : (0:ℝ) < 1)
    refine frontier_subset_closure ?_
    rw [h.2.2.1.2.2.2.2.2.2.1]
    exact Or.inr ⟨0, ⟨h.2.2.1.1.le, h.2.2.1.2.1.le⟩, by simp [realPt]⟩
  -- the line of the steps
  have hB' : ∀ᵐ g ∂b.law, Hits q b c ε (fun y => F y (restrictField (halfDisc c ε) g))
      ((R (rd Υ α q x r (restrictField (halfDisc c ε) g))).map (big Υ x r)) := by
    obtain ⟨hl, he⟩ := N79Transfer.field_law hq.1 hb X 0 hW
    have hF' : ∀ᵐ g ∂b.law, ∀ y : ℚ, |y - c| < ε → (b.word q (-y) 0).ready →
        F y (restrictField (halfDisc c ε) g) = (b.line q (-y) 0 g).through (halfD c ε)ᶜ := by
      refine ae_all_iff.2 fun y => ?_
      by_cases h : |y - c| < ε ∧ (b.word q (-y) 0).ready
      · filter_upwards [(hF y h.1 h.2).2] with g hg _ _ using hg
      · exact Eventually.of_forall fun g h1 h2 => absurd ⟨h1, h2⟩ h
    filter_upwards [hCov q hq b hb X 0 hW, hF', ae_of_ae_map hl.1 (hl.2 ▸ r2), ae_of_ae_map hl.1 (hl.2 ▸ ae_graph hq hW)]
      with g ⟨_, g2⟩ g3 g4 ⟨_, g6, g7⟩
    rw [rd_line hC hr hin hD a1 (b.word q X 0) g, g4]
    set C := graphPath q (b.word q X 0) (N79Transfer.shift q X 0 g) with hCd
    have hth : (b.line q X 0 g).through (big Υ x r '' Arc) = ((flatB (b.word q X 0) (near Υ x r) α).segment (semiNest 1) C).map (big Υ x r) := by
      rw [he g]
      refine launch_through (semiNest_valid one_pos) a4 (N30_2Trace.continuous_translate _).continuousOn (fun s hs => ?_) hJi g6 g7
      obtain ⟨z, -, rfl⟩ := out_pt hs
      show pt (near Υ x r z + (X : ℂ)) = pt (Υ (spot x r z))
      rw [hyr, near, sub_add_cancel]
    rw [← hth]
    have hst : (b.line q X 0 g).run 0 = pt X := by
      rw [he g]
      have h1 : ((graphPath q (b.word q X 0) (N79Transfer.shift q X 0 g)).map (translate X)).run 0 =
          translate X ((graphPath q (b.word q X 0) (N79Transfer.shift q X 0 g)).run 0) := N6_3Fin.map_start_of (N30_2Trace.continuous_translate _) _
      have h2 : (graphPath q (b.word q X 0) (N79Transfer.shift q X 0 g)).run 0 = pt 0 := g6
      rw [h1, h2]; show pt (0 + (X : ℂ)) = _; rw [zero_add]
    refine hits_line hAc hst ?_ (fun τ hτ y₀ hy₀ => g2 τ hτ y₀ hy₀ (by rw [(lims_b hb h₁ y₀).1, (lims_b hb h₁ y₀).2])) (fun ξ hξ => ?_) g3
    · rintro ⟨s, hs, e⟩
      have h1 : big Υ x r (pt 0) = pt X := by show pt (Υ (spot x r 0)) = _; rw [hyr]; simp [spot]
      exact zero_arc (hJi (arc_sub hs) h0o (e.trans h1.symm) ▸ hs)
    · have hseg := N5_4.segment_trace_closed (semiNest_valid one_pos) a4 g6 g7
      rw [hth, N62_6Fin.trace_map' (hJc.mono hseg)] at hξ
      obtain ⟨s, hs, e⟩ := hξ
      obtain ⟨z, hz, rfl⟩ := out_pt (hseg hs)
      have e' : Υ (spot x r z) = ξ := OnePoint.coe_injective e
      have h1 := hD z (mem_ball_zero_iff.1 hz)
      rwa [e', ← Complex.ofReal_add, Complex.norm_real] at h1
  have hA' := law_transfer (q := q) (P := fun k => Hits q b c ε (fun y => F y k) ((R (rd Υ α q x r k)).map (big Υ x r))) hb₀ hb hC hB h₀ h₁ hB'
  -- the line of the word
  obtain ⟨hl, he⟩ := N79Transfer.field_law hq.1 hb₀ x 0 hW₀
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  filter_upwards [hA', ae_of_ae_map hl.1 (hl.2 ▸ r1), ae_of_ae_map hl.1 (hl.2 ▸ ae_graph hq hW₀)] with h h1 h2 ⟨h3, h4, h5⟩
  rw [rd_word hC hB hr hin hD a1 a2 (b₀.word q x 0) h, h2] at h1
  set C := graphPath q (b₀.word q x 0) (N79Transfer.shift q x 0 h) with hCd
  have hJ₁c : Continuous (aff (r : ℂ) (x : ℂ)) := aff_cont hr' _
  have hJ₁i : Function.Injective (aff (r : ℂ) (x : ℂ)) := aff_inj hr' _
  have hseg := N5_4.segment_trace_closed (semiNest_valid one_pos) a3 h4 h5
  have hth : (b₀.line q x 0 h).through (aff (r : ℂ) (x : ℂ) '' Arc) = ((flatA (b₀.word q x 0) r).segment (semiNest 1) C).map (aff (r : ℂ) (x : ℂ)) := by
    rw [he h]
    exact launch_through (semiNest_valid one_pos) a3 (N30_2Trace.continuous_translate _).continuousOn
      (fun s hs => by obtain ⟨z, -, rfl⟩ := out_pt hs; rfl) hJ₁i.injOn h4 h5
  have hAc₁ : IsClosed (aff (r : ℂ) (x : ℂ) '' Arc) := ((N19_2.isCompact_trace _).image hJ₁c).isClosed
  have hL : (b₀.line q x 0 h).Simple := by
    rw [he h]; exact (ExtWangWuLevel.map_simple h3 (N30_2Trace.continuous_translate _) (HalfDiscLine.translate_injective _)).1
  have hst : (b₀.line q x 0 h).run 0 = aff (r : ℂ) (x : ℂ) (pt 0) := by
    rw [he h]
    have k1 : (C.map (translate x)).run 0 = translate x (C.run 0) := N6_3Fin.map_start_of (N30_2Trace.continuous_translate _) _
    have k2 : C.run 0 = pt 0 := h4
    rw [k1, k2]; show pt (0 + (x : ℂ)) = pt ((r : ℂ) * 0 + x); rw [mul_zero]
  have hpos : 0 < (b₀.line q x 0 h).firstTime (aff (r : ℂ) (x : ℂ) '' Arc) := N27_4.firstTime_pos hAc₁ (by
    rw [hst]; rintro ⟨s, hs, e⟩; exact zero_arc (hJ₁i e ▸ hs))
  refine ⟨(b₀.line q x 0 h).through (aff (r : ℂ) (x : ℂ) '' Arc), N4_5B.simple_part hL le_rfl hpos (N37_3.firstTime_mem _ _).2,
    N79_1Clo.through_subarc _ arc_out, ?_, ?_⟩
  · rw [hth, N30_2Trace.trace_map _ hJ₁c]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, rfl, k1, k2⟩ := outer_closed (hseg hs)
    exact ⟨z, k1, k2, by show pt ((r : ℂ) * z + x) = _; rw [spot, add_comm]⟩
  · have hcomp : ContinuousOn (onPt Υ) (aff (r : ℂ) (x : ℂ) '' Out) := onPt_cont isOpen_ball hC.diff.continuousOn (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨z, hz, rfl⟩ := out_pt hs
      exact ⟨spot x r z, spot_mem hr hin (mem_ball_zero_iff.1 hz), by show pt ((r : ℂ) * z + x) = _; rw [spot, add_comm]⟩)
    have e : (((flatA (b₀.word q x 0) r).segment (semiNest 1) C).map (aff (r : ℂ) (x : ℂ))).map (onPt Υ) =
        ((flatA (b₀.word q x 0) r).segment (semiNest 1) C).map (big Υ x r) := by
      rw [N17_2Chart.map_map isClosed_closure.isCompact (isClosed_closure.isCompact.image hJ₁c) hseg hJ₁c.continuousOn (mapsTo_image _ _) hcomp]
      refine N17_2Chart.map_congr hseg fun s hs => ?_
      obtain ⟨z, -, rfl⟩ := out_pt hs
      show pt (Υ ((r : ℂ) * z + x)) = pt (Υ (spot x r z))
      rw [spot, add_comm]
    rw [hth, e]; exact h1

end IGBlueprint.Lib.N79_1FedCon
