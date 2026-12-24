import IGBlueprint.Lib.N79_1PosStaFld
import IGBlueprint.Lib.N79_1PosStaCrv
import IGBlueprint.Lib.N79_1Edges
import IGBlueprint.Lib.N79HalfDiscLine
import IGBlueprint.Lib.N37_4FinBnkFaiA
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N79_1TwoGraphs
import IGBlueprint.Lib.N12_1FinRef

/-!
# Step 1a of 79.1, `StartStep`: the line of the edge, up to a small crosscut

`edge_side`: for the field of the strip, `edgeLine` is simple, starts at its height, and up to the image of the unit half circle it is the
image of the function `R` of the field in the common coordinate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N6_3Nest (semiNest semiNest_valid)
open IGBlueprint.Lib.N79_1Edge (halfBall rot halfD)

/-- An affine map of the sphere. -/
def aff (a b : ℂ) : SphereMap := OnePoint.map fun z => a * z + b

theorem aff_pt (a b z : ℂ) : aff a b (pt z) = pt (a * z + b) := rfl

private def affHom (a b : ℂ) (ha : a ≠ 0) : Sph ≃ₜ Sph := ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).onePointCongr

theorem aff_cont {a : ℂ} (ha : a ≠ 0) (b : ℂ) : Continuous (aff a b) := (affHom a b ha).continuous
theorem aff_inj {a : ℂ} (ha : a ≠ 0) (b : ℂ) : Function.Injective (aff a b) := (affHom a b ha).injective

/-- The unit half circle. -/
abbrev Arc : Set Sph := (semiNest 1).inner.edge.trace

theorem outer_closed {q : Sph} (hq : q ∈ closure (onSphere (semiNest 1).outer.inside)) : ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ 3 ∧ 0 ≤ z.im := by
  have h : closure (onSphere (semiNest 1).outer.inside) ⊆ pt '' (closedBall 0 3 ∩ {z : ℂ | 0 ≤ z.im}) := by
    refine closure_minimal ?_ (((isCompact_closedBall (0 : ℂ) 3).inter_right
      (isClosed_le continuous_const Complex.continuous_im)).image OnePoint.continuous_coe).isClosed
    show pt '' points (semiNest 1).outer.inside ⊆ _
    rw [outer_points]
    exact image_mono fun z hz => ⟨ball_subset_closedBall hz.2, (show 0 < z.im from hz.1).le⟩
  obtain ⟨z, hz, rfl⟩ := h hq
  exact ⟨z, rfl, mem_closedBall_zero_iff.1 hz.1, hz.2⟩

theorem arc_sub : Arc ⊆ closure (onSphere (semiNest 1).outer.inside) := by
  have hN := semiNest_valid (one_pos : (0:ℝ) < 1)
  have hin : closure (onSphere (semiNest 1).inner.inside) ⊆ closure (onSphere (semiNest 1).outer.inside) :=
    closure_mono (hN.2.2.2.1.2.2.1.trans hN.2.2.2.2.2.2.1)
  refine Subset.trans (Subset.trans ?_ frontier_subset_closure) hin
  rw [hN.1.2.2.2.2.2.2.1]; exact subset_union_left

theorem zero_arc : pt 0 ∉ Arc := by
  intro h
  have h' : pt 0 ∈ (N6_3Nest.arc 1).trace := h
  rw [N6_3Nest.arc_trace] at h'
  obtain ⟨u, e⟩ := h'
  have e' : N6_3Nest.arcF 1 u = 0 := OnePoint.coe_injective e
  have h1 := N6_3Nest.norm_arcF zero_le_one (u : ℝ)
  rw [e', norm_zero] at h1
  exact zero_ne_one h1

theorem closed_image {J : SphereMap} (hJ : Continuous J) : IsClosed (J '' Arc) :=
  ((N19_2.isCompact_trace _).image hJ).isClosed

theorem image_notMem {J : SphereMap} (hJ : Function.Injective J) : J (pt 0) ∉ J '' Arc := by
  rintro ⟨q, hq, e⟩
  exact zero_arc (hJ e ▸ hq)

variable {I : AnnularCut} {p : PairParameters} {j : Bool} {c ε s y : ℝ}

theorem ae_graph {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ g ∂w.field k, (graphPath k w g).Simple ∧ (graphPath k w g).start = pt 0 ∧ (graphPath k w g).trace ⊆ closure half := by
  have hpath := N14_1.pathOf_graphPath hk.1 hw.1 (N14_1.hasLawOn_id (w.field k))
  have h1 := (N37_4Fin.path_offl hk hw).mono fun x hx => hx.1
  have hpath' : AEMeasurable (fun g => (graphPath k w g, g)) (w.field k) ∧ (w.field k).map (fun g => (graphPath k w g, g)) = paired k w := hpath
  rw [← hpath'.2] at h1
  filter_upwards [ae_of_ae_map hpath'.1 h1, N5_4.ae_graph_geom hk.1 hw.1] with g a b using ⟨a, b.1, b.2⟩

/-- The geometry of the line up to the crosscut, for one path. -/
theorem line_geom {L : Curve} (hs : 0 < s) (hy : |y - c| < ε) (hD : ∀ z : ℂ, ‖z‖ ≤ 3 → 0 ≤ z.im → ‖(s : ℂ) * z + ((-y : ℝ) : ℂ) + c‖ < ε)
    {W : Word} (hA : (flatA W s).valid (semiNest 1)) (hL : L.Simple) (h0 : L.start = pt 0) (hc : L.trace ⊆ closure half) :
    let C := (L.map (translate ((-y : ℝ) : ℂ))).through (halfD c ε)ᶜ
    C.trace ⊆ pt '' closedBall (-(c : ℂ)) ε ∧ (C.map rot).Simple ∧ (C.map rot).run 0 = pt (y * Complex.I) ∧
      (C.map rot).through (aff (-Complex.I * s) (y * Complex.I) '' Arc) =
        ((flatA W s).segment (semiNest 1) L).map (aff (-Complex.I * s) (y * Complex.I)) := by
  intro C
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have ha : -Complex.I * (s : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hs'
  have hx : |-y + c| < ε := by rw [show -y + c = -(y - c) by ring, abs_neg]; exact hy
  have htc := N30_2Trace.continuous_translate ((-y : ℝ) : ℂ)
  have hti := N79Edges.translate_injective' ((-y : ℝ) : ℂ)
  have hTs := N6_3Fin.map_start_of htc L
  have hT0 : (L.map (translate ((-y : ℝ) : ℂ))).start = pt ((-y : ℝ) : ℂ) := by
    rw [hTs, h0]; show pt (0 + ((-y : ℝ) : ℂ)) = _; rw [zero_add]
  have hTt : (L.map (translate ((-y : ℝ) : ℂ))).trace ⊆ closure half := by
    rw [N30_2Trace.trace_map _ htc]
    refine (image_mono hc).trans ?_
    refine (image_closure_subset_closure_image htc).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z + ((-y : ℝ) : ℂ), by show 0 < (z + ((-y : ℝ) : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz, rfl⟩
  have hTi := (ExtWangWuLevel.map_simple hL htc hti).1
  have hpos : 0 < (L.map (translate ((-y : ℝ) : ℂ))).firstTime (halfD c ε)ᶜ := N79Edges.firstTime_pos hT0 hTt hx
  have hCs : C.Simple := N4_5B.simple_part hTi le_rfl hpos (N15_3G1Cut.firstTime_mem _ _).2
  have hC0 : C.run 0 = pt ((-y : ℝ) : ℂ) := (N1_1J.part_start _ _ _).trans hT0
  have hCb : C.trace ⊆ pt '' closedBall (-(c : ℂ)) ε := by
    rintro _ ⟨t, ht, rfl⟩
    exact N79_1Edge.through_mem hx hC0 t ht
  refine ⟨hCb, N79_1Edge.rot_simple hCs, ?_, ?_⟩
  · rw [N79_1Edge.rot_start hCs, hC0, N79_1Edge.rot_pt]
    congr 1; push_cast; ring
  · -- the line up to the crosscut of the half disc
    set J₁ := aff (s : ℂ) ((-y : ℝ) : ℂ) with hJ₁
    have hJ₁c : Continuous J₁ := aff_cont hs' _
    have hJ₁i : Function.Injective J₁ := aff_inj hs' _
    have e1 : (L.map (translate ((-y : ℝ) : ℂ))).through (J₁ '' Arc) = ((flatA W s).segment (semiNest 1) L).map J₁ :=
      launch_through (semiNest_valid one_pos) hA htc.continuousOn (fun q hq => by
        obtain ⟨z, rfl, -, -⟩ := outer_closed hq; rfl) hJ₁i.injOn h0 hc
    have htr := N5_4.segment_trace_closed (semiNest_valid one_pos) hA h0 hc
    have e2 : C.through (J₁ '' Arc) = ((flatA W s).segment (semiNest 1) L).map J₁ := by
      rw [← e1]
      refine through_stop (closed_image hJ₁c) (disjoint_left.2 fun q hq hq' => hq' ?_)
      rw [e1, N30_2Trace.trace_map _ hJ₁c] at hq
      obtain ⟨q', h1, rfl⟩ := hq
      obtain ⟨z, rfl, h2, h3⟩ := outer_closed (htr h1)
      refine ⟨(s : ℂ) * z + ((-y : ℝ) : ℂ), ⟨?_, hD z h2 h3⟩, rfl⟩
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_nonneg hs.le h3
    have e3 : ∀ q, q ∈ closure (onSphere (semiNest 1).outer.inside) → rot (J₁ q) = aff (-Complex.I * s) (y * Complex.I) q := fun q hq => by
      obtain ⟨z, rfl, -, -⟩ := outer_closed hq
      show pt (-Complex.I * ((s : ℂ) * z + ((-y : ℝ) : ℂ))) = pt (-Complex.I * s * z + y * Complex.I)
      congr 1; push_cast; ring
    have e4 : aff (-Complex.I * s) (y * Complex.I) '' Arc = rot '' (J₁ '' Arc) := by
      rw [image_image]; exact image_congr fun q hq => (e3 q (arc_sub hq)).symm
    rw [e4, N77_3Fin.Sup.through_map (K := univ) (E := univ) (V := J₁ '' Arc) N79_1Edge.continuous_rot.continuousOn (subset_univ _)
      (closed_image hJ₁c) ((N19_2.isCompact_trace _).image hJ₁c |>.image N79_1Edge.continuous_rot).isClosed
      (fun q _ => (N79_1Edge.injective_rot.mem_set_image).symm) (subset_univ _), e2,
      N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hJ₁c.continuousOn (mapsTo_univ _ _) N79_1Edge.continuous_rot.continuousOn]
    exact N17_2Chart.map_congr htr e3

end IGBlueprint.Lib.N79_1PosSta
