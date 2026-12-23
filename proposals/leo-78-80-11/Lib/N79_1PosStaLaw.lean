import IGBlueprint.Lib.N79_1PosStaLin

/-!
# Step 1a of 79.1, `StartStep`: the line of the edge under the field of the strip

`edge_side`: almost surely `edgeLine` is simple, starts at its height, and up to the small crosscut it is the image of the function `R` of
the field read in the common coordinate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N6_3Nest (semiNest semiNest_valid)
open IGBlueprint.Lib.N79_1Edge (halfBall rot halfD)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {I : AnnularCut} {p : PairParameters} {j : Bool} {c ε s y : ℝ}

/-- The place of the half circle in the strip. -/
abbrev place (s y : ℝ) : SphereMap := aff (-Complex.I * s) (y * Complex.I)

theorem place_pt (s y : ℝ) (z : ℂ) : place s y (pt z) = pt (spin s y z) := by
  show pt (-Complex.I * s * z + y * Complex.I) = pt (-Complex.I * (s * z) + y * Complex.I)
  rw [mul_assoc]

theorem scale_ne (hs : 0 < s) : -Complex.I * (s : ℂ) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hs.ne')

theorem meas_map {J : SphereMap} (hJ : Continuous J) : Measurable fun C : Curve => C.map J :=
  (N17_2Chart.continuous_mapCurve hJ).measurable

theorem edgeTo_meas {V : Window} (hs : 0 < s) (hD : ∀ z ∈ halfDisk 2, (s : ℂ) * z + ((-y : ℝ) : ℂ) ∈ points V) :
    Measurable (edgeTo p j s y : Fld V → Fld Dw) :=
  N79Transfer.measurable_pull ((differentiable_id.const_mul _).add_const _).differentiableOn
    (fun a _ b _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') (add_right_cancel h)) (by rw [middle_points]; exact hD)
    continuousOn_const

theorem edgeField_meas (hI : I.marked) (h0 : 0 < ε) (hε : 2*ε < min π I.modulus) : Measurable fun h => I.edgeField p h c ε := by
  have hm : 2 * ε < I.modulus := hε.trans_le (min_le_right _ _)
  have hball : points (halfBall (-c) ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [mem_half] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) I.openStrip := fun w hw =>
    ((I.angle_of_harmonic p (turn_facts hI).2.1 (turn_facts hI).2.2.1) w hw).1.continuousAt.continuousWithinAt
  have hcoe : points (halfDisc c ε) = points (halfBall (-c) ε) := by rw [halfDisc_eq]
  exact N79Transfer.measurable_pull (f := fun ζ => E I (-Complex.I*ζ))
    (g := fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)
    (by rw [hcoe]; exact (edge_diff hI hm).mono hball) (by rw [hcoe]; exact (edge_inj hI hε).mono hball)
    (by rw [hcoe]; exact fun ζ hζ => maps_window hI (in_strip hm (hball hζ)))
    (by rw [hcoe]; exact (hang.comp (by fun_prop) fun ζ hζ => in_strip hm (hball hζ)).add continuousOn_const)

theorem edge_side (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2*ε < min π I.modulus) (hs : 0 < s) (hy : |y - c| < ε)
    (hW : (edgeWord p I j c ε y).ready) (hA : (flatA (edgeWord p I j c ε y) s).valid (semiNest 1))
    (hD : ∀ z : ℂ, ‖z‖ ≤ 3 → 0 ≤ z.im → ‖(s : ℂ) * z + ((-y : ℝ) : ℂ) + c‖ < ε)
    {R : Fld Dw → Curve} (hR : Measurable R)
    (hr : ∀ᵐ g ∂(edgeWord p I j c ε y).field p.q, R ((flatA (edgeWord p I j c ε y) s).localField (semiNest 1) p.q g) =
      (flatA (edgeWord p I j c ε y) s).segment (semiNest 1) (graphPath p.q (edgeWord p I j c ε y) g)) :
    ∀ᵐ h ∂I.gaussian p, (I.edgeLine p j c ε y h).Simple ∧ (I.edgeLine p j c ε y h).run 0 = pt (y * Complex.I) ∧
      (I.edgeLine p j c ε y h).through (place s y '' Arc) = (R (edgeTo p j s y (I.edgeField p h c ε))).map (place s y) := by
  obtain ⟨hv, -⟩ := edgeSteps_spec p I c ε
  have hx : |-y + c| < ε := by rw [show -y + c = -(y - c) by ring, abs_neg]; exact hy
  have hD2 : ∀ z ∈ halfDisk 2, (s : ℂ) * z + ((-y : ℝ) : ℂ) ∈ points (halfBall (-c) ε) := fun z hz => by
    refine mem_half.2 ⟨?_, ?_⟩
    · have h1 := hD z (by have := mem_ball_zero_iff.1 hz.2; linarith) (show 0 < z.im from hz.1).le
      rwa [Complex.ofReal_neg c, sub_neg_eq_add]
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_pos hs hz.1
  set F := Classical.epsilon (I.EdgeVersion p j c ε y) with hF
  have hFs : I.EdgeVersion p j c ε y F :=
    Classical.epsilon_spec (HalfDiscLine.exists_stopped_line_reader hp.1 hv (-y) (pathAngle p j) c ε hW hx)
  obtain ⟨hFm, hFe⟩ := hFs
  set N : Set (Fld (halfDisc c ε)) := {k | (F k).trace ⊆ pt '' closedBall (-(c : ℂ)) ε ∧ ((F k).map rot).Simple ∧
    ((F k).map rot).run 0 = pt (y * Complex.I) ∧
      ((F k).map rot).through (place s y '' Arc) = (R (edgeTo p j s y k)).map (place s y)} with hN
  have hpl : Continuous (place s y) := aff_cont (scale_ne hs) _
  have hrm : Measurable fun k => (F k).map rot := (meas_map N79_1Edge.continuous_rot).comp hFm
  have hNm : MeasurableSet N := by
    refine (hFm (N79_1Graphs.measurableSet_trace_subset ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed)).inter
      ((hrm N4_5I.measurableSet_simple).inter ((?_ : MeasurableSet _).inter ?_))
    · exact measurableSet_eq_fun ((N1_1.measurable_run 0).comp hrm) measurable_const
    · exact measurableSet_eq_fun ((N37_3.measurable_through (closed_image hpl)).comp hrm)
        ((meas_map hpl).comp (hR.comp (edgeTo_meas hs (by rw [halfDisc_eq]; exact hD2))))
  have hlaw := N79Transfer.field_law hp.1.1 hv (-y) (pathAngle p j) hW
  have hb : ∀ᵐ g ∂(I.edgeSteps p c ε).law, restrictField (halfDisc c ε) g ∈ N := by
    have h1 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ hr)
    have h2 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ ae_graph hp.1 hW)
    filter_upwards [hFe, h1, h2] with g e1 e2 e3
    have hgeo := line_geom hs hy hD hA e3.1 e3.2.1 e3.2.2
    have e4 : F (restrictField (halfDisc c ε) g) = ((graphPath p.q (edgeWord p I j c ε y)
        (N79Transfer.shift p.q (-y) (pathAngle p j) g)).map (translate ((-y : ℝ) : ℂ))).through (halfD c ε)ᶜ := by
      rw [e1, hlaw.2 g]; rfl
    obtain ⟨g1, g2, g3, g4⟩ := hgeo
    rw [hN]
    refine ⟨by rw [e4]; exact g1, by rw [e4]; exact g2, by rw [e4]; exact g3, ?_⟩
    rw [e4, line_field hp hs hD2 g]
    exact g4.trans (congrArg (fun C : Curve => C.map (place s y)) e2.symm)
  have hle : halfDisc c ε ≤ hWin := by rw [halfDisc_eq]; exact fun z hz => (mem_half.1 hz).2
  have h1 : ∀ᵐ k ∂(I.edgeSteps p c ε).law.map (restrictField (halfDisc c ε)), k ∈ N :=
    (ae_map_iff (N79Transfer.measurable_restrict hle).aemeasurable hNm).2 hb
  have h2 := ae_of_ae_map (edgeField_meas (p := p) (c := c) hI h0 hε).aemeasurable ((edge_equiv p hI h0 hε).1.ae_le h1)
  filter_upwards [h2] with h hh
  obtain ⟨g1, g2, g3, g4⟩ := hh
  have e : I.edgeLine p j c ε y h = (F (I.edgeField p h c ε)).map rot :=
    N79_1Edge.map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (g1 ⟨t, ht, rfl⟩)
  rw [e]
  exact ⟨g2, g3, g4⟩

end IGBlueprint.Lib.N79_1PosSta
