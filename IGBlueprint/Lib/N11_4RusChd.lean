import IGBlueprint.Lib.N11_4RusTop
import IGBlueprint.Lib.N11_4RdgDefs

/-!
# Node 11.4, the departure of the redrawn chord, part R9: the chart of the chord

The flanks of a chord as arcs, what the chart of the chord sends to the cut, and `chord_unique`: a point of the closed
half plane which this chart sends into the window has no other preimage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rus

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {P : Set Sph}

theorem cut_eq (J : Junction) (x : DepChord) : depCut J .redraw x = halfᶜ ∪ ⋃ t, flk J x t := by
  unfold depCut
  rw [image_union, depShift_compl_half, image_iUnion]
  rfl

theorem flk_cut (J : Junction) (x : DepChord) (t : Side) : flk J x t ⊆ depCut J .redraw x := by
  rw [cut_eq]
  exact (subset_iUnion (fun t => flk J x t) t).trans subset_union_right

/-- The flank as a curve. -/
def fc (J : Junction) (x : DepChord) (t : Side) : Curve := (x.c t).map (depShift J .redraw x)

theorem fc_trace (J : Junction) (x : DepChord) (t : Side) : (fc J x t).trace = flk J x t :=
  N6_3Fin.map_trace_of (depShift J .redraw x).continuous (x.c t)

theorem flk_closed (J : Junction) (x : DepChord) (t : Side) : IsClosed (flk J x t) :=
  ((isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).image (depShift J .redraw x).continuous).isClosed

theorem end_not_half (e : End) : e.turn (pt 0) ∉ half := fun h => by
  obtain ⟨w, hw, h'⟩ := (turn_mem_half e _).1 h
  obtain rfl := OnePoint.coe_injective h'
  exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)

/-- The bank of a side lies on its flank. -/
theorem bank_flk (ok : x.OK J .redraw r N₀ B₀) {s : Side} {u : ℝ} (hu : u ∈ s.ray) :
    (x.zoomed J .redraw).f (realPt u) ∈ flk J x (departSide J.e s) := depFlank_banks ok s u hu

theorem end_mem (ok : x.OK J .redraw r N₀ B₀) (t : Side) : J.e.turn (pt 0) ∈ flk J x t := by
  have h0 : pt 0 ∈ closure (departSide J.e t).physicalRay :=
    N10_7.realPt_mem_closure_ray (departSide J.e t) (t := 0) (by rw [mul_zero])
  have hmaps : MapsTo (x.zoomed J .redraw).f (departSide J.e t).physicalRay (flk J x t) := by
    rintro _ ⟨u, hu, rfl⟩
    have := bank_flk ok hu
    rwa [departSide_departSide] at this
  have hsub : (departSide J.e t).physicalRay ⊆ closure half := by
    rintro _ ⟨u, -, rfl⟩
    exact N2_9.realPt_mem_closure_half u
  have hmem := ((ok.good.2.1.2 (pt 0) zero_mem_closure_half).mono hsub).mem_closure h0 hmaps
  rw [(flk_closed J x t).closure_eq] at hmem
  rwa [show (x.zoomed J .redraw).f (pt 0) = J.e.turn (pt 0) from ok.launch] at hmem

theorem finish_map {g : SphereMap} (hg : Continuous g) (c : Curve) : (c.map g).finish = g c.finish := by
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked (hg.comp_continuousOn (N1_2.continuousOn_run c))
  exact h.finish

/-- The ends of a flank with a shield. -/
theorem fc_ends (ok : x.OK J .redraw r N₀ B₀) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) :
    (fc J x t).start = pt 0 ∧ (fc J x t).finish = pole := by
  have h := ok.flanks t
  have e : J.flank .redraw t = some (J.edgePiece t) := ite_eq_left ht
  rw [e] at h
  obtain ⟨⟨⟨h1, h2, -⟩, -, -⟩, -⟩ := h
  set b : ℝ := Real.exp (-(J.e.sign * (x.D + (J.edgePiece t).off))) with hb
  have hb0 : 0 < b := Real.exp_pos _
  set k := dilationHomeo hb0.ne' with hk
  have ez : zoomEnd J.e (x.D + (J.edgePiece t).off) (x.c t) = (x.c t).map k := rfl
  rw [ez] at h1 h2
  rw [N53_2Fin.start_map_on k.continuous.continuousOn] at h1
  rw [finish_map k.continuous] at h2
  have e1 : (x.c t).start = pt 0 := k.injective (h1.trans (dilationHomeo_zero hb0.ne').symm)
  have e2 : (x.c t).finish = pole := k.injective (h2.trans (dilationHomeo_pole hb0.ne').symm)
  constructor
  · rw [fc, N53_2Fin.start_map_on (depShift J .redraw x).continuous.continuousOn, e1]
    exact dilationHomeo_zero _
  · rw [fc, finish_map (depShift J .redraw x).continuous, e2]
    exact dilationHomeo_pole _

theorem fc_simple (hf : FlankFacts J P x) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) : (fc J x t).Simple :=
  (N27_4.map_simple_trace (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)) subset_rfl
    (depShift J .redraw x).continuous.continuousOn (depShift J .redraw x).injective.injOn (hf.arc t ht).1).1

theorem pole_not_half : pole ∉ half := fun ⟨_, _, e⟩ => OnePoint.coe_ne_infty _ e

theorem zero_not_half : pt 0 ∉ half := fun h => by
  obtain ⟨w, hw, h'⟩ := h
  obtain rfl := OnePoint.coe_injective h'
  exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)

/-- **A flank with a shield, parametrized from the end.** -/
theorem flank_arc (ok : x.OK J .redraw r N₀ B₀) (hf : FlankFacts J P x) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) :
    ∃ γ : ℝ → Sph, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = flk J x t ∧ γ 0 = J.e.turn (pt 0) := by
  obtain ⟨h0, h1⟩ := fc_ends ok ht
  have hs := fc_simple hf ht
  have hc := N1_2.continuousOn_run (fc J x t)
  cases he : J.e
  · exact ⟨(fc J x t).run, hc, hs, fc_trace J x t, h0⟩
  · have hm : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨fun u => (fc J x t).run (1 - u), hc.comp (by fun_prop) hm, fun u hu v hv e => ?_, ?_, ?_⟩
    · have := hs (hm hu) (hm hv) e
      linarith
    · rw [← fc_trace]
      ext p
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨1 - u, hm hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨1 - u, hm hu, by simp⟩
    · show (fc J x t).run (1 - 0) = _
      rw [sub_zero]
      refine h1.trans ?_
      show pole = dilation (-1) (invert (pt 0))
      rw [show invert (pt 0) = pole from ite_eq_left rfl]
      rfl

theorem reach_flk (ok : x.OK J .redraw r N₀ B₀) (hf : FlankFacts J P x) {p : Sph}
    (hW : p ∈ J.e.near (-(20 * J.L))) (t : Side) : Reach p (flk J x t) := by
  by_cases ht : J.e.wallValue (J.p.wall t) = 0
  · by_cases hpt : p ∈ flk J x t
    · rw [← fc_trace] at hpt ⊢
      refine reach_near hpt ?_
      filter_upwards [(isOpen_near J.e (-(20 * J.L))).mem_nhds hW] with z hz hzt
      exact physicalRay_compl_half t ((hf.wall t ht).1 ⟨fc_trace J x t ▸ hzt, hz⟩)
    · intro y hy _
      refine ⟨flk J x t, fun z hz => ⟨hz, fun e => hpt ((show z = p from e) ▸ hz)⟩, ?_, hy, J.e.turn (pt 0),
        end_mem ok t, end_not_half _⟩
      rw [← fc_trace]
      exact isPreconnected_Icc.image _ (N1_2.continuousOn_run _)
  · obtain ⟨h0, h1⟩ := fc_ends ok ht
    rw [← fc_trace]
    exact reach_arc (fc_simple hf ht) (h0 ▸ zero_not_half) (h1 ▸ pole_not_half) p

theorem not_low {p : Sph} (hcl : p ∈ closure half) : p ∉ pt '' {z : ℂ | z.im < 0} := by
  intro hl
  obtain ⟨q, ⟨a, ha, rfl⟩, b, hb, e⟩ := mem_closure_iff.1 hcl _
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)) hl
  obtain rfl := OnePoint.coe_injective e
  exact lt_asymm (show b.im < 0 from ha) hb

theorem region_off (ok : x.OK J .redraw r N₀ B₀) : (x.zoomed J .redraw).region ⊆ (depCut J .redraw x)ᶜ := by
  obtain ⟨z, -, e⟩ := isComp_depCut ok
  rw [e]
  exact connectedComponentIn_subset _ _

theorem region_open (ok : x.OK J .redraw r N₀ B₀) : IsOpen (x.zoomed J .redraw).region := by
  obtain ⟨z, -, e⟩ := isComp_depCut ok
  rw [e]
  exact (isClosed_depCut J .redraw x).isOpen_compl.connectedComponentIn

/-- The chart of the chord sends the line to the cut. -/
theorem line_cut (ok : x.OK J .redraw r N₀ B₀) {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) :
    (x.zoomed J .redraw).f u ∈ depCut J .redraw x := by
  refine boundary_mem_cut (isClosed_depCut J .redraw x) (halfCompl_subset_depCut J .redraw x) (isComp_depCut ok) ok.good.2.1
    (halfCompl_subset_depCut J .redraw x ?_) hu hn
  rw [show (x.zoomed J .redraw).f pole = J.e.turn pole from ok.goal]
  exact turn_pole_notMem _

theorem chord_cl (ok : x.OK J .redraw r N₀ B₀) {u : Sph} (hu : u ∈ closure half) :
    (x.zoomed J .redraw).f u ∈ closure half :=
  closure_mono (show (x.zoomed J .redraw).f '' half ⊆ half from ok.good.2.2)
    (ok.good.2.1.2.image_closure (mem_image_of_mem _ hu))

/-- **In the window the chart of the chord takes no value twice.** -/
theorem chord_unique (ok : x.OK J .redraw r N₀ B₀) (hf : FlankFacts J P x) {u v : Sph} (hu : u ∈ closure half)
    (hv : v ∈ closure half) (hW : (x.zoomed J .redraw).f u ∈ J.e.near (-(20 * J.L)))
    (h : (x.zoomed J .redraw).f v = (x.zoomed J .redraw).f u) : v = u := by
  by_cases hc : (x.zoomed J .redraw).f u ∈ depCut J .redraw x
  · refine preimage_unique (isClosed_depCut J .redraw x) (isComp_depCut ok) ok.good.2.1 hc ?_ hv hu h rfl
    rw [cut_eq]
    exact punctured_preconnected (not_low (chord_cl ok hu)) _ fun t => reach_flk ok hf hW t
  · have h1 : u ∈ half := by_contra fun k => hc (line_cut ok hu k)
    have h2 : v ∈ half := by_contra fun k => hc (h ▸ line_cut ok hv k)
    exact ok.good.2.1.1.2.2.1.injOn h2 h1 h

end Lib.N11_4Rus
end IGBlueprint
