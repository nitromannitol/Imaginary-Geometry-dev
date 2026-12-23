import IGBlueprint.Lib.N79_1CloEdg

/-!
# Node 79.1, lines in small windows: change of the half disc

`changeStep : ChangeStep`: the line of the edge in a smaller half disc is the line of the larger one, stopped at its exit from the smaller one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edge_equiv edgeSteps_spec edgeField_meas halfDisc_eq mem_half)
open IGBlueprint.Lib.N79_1Edge (halfBall rot halfD)
open IGBlueprint.Lib.N79_1Pos (capOut)
open IGBlueprint.Lib.N5_2Fin (limL limR)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {j : Bool} {c ε c' ε' y : ℝ}

theorem ready_iff_lims {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (x θ : ℝ) :
    (b.word k x θ).ready ↔ limL b.value x + θ * chi k < lam k ∧ -lam k < limR b.value x + θ * chi k := by
  have hl : 0 < lam k := N14_1.lam_pos' hk
  have h1 := N5_2Fin.cum_left_lim hk hb x θ (r := 0) le_rfl
  have h2 := N5_2Fin.cum_right_lim hk hb x θ (r := 0) le_rfl
  rw [neg_zero, zero_add] at h1
  rw [zero_add] at h2
  constructor
  · intro h
    have g1 := N43_3Fin.Cho.base_of_ready h .left
    have g2 := N43_3Fin.Cho.base_of_ready h .right
    constructor <;> nlinarith
  · rintro ⟨g1, g2⟩
    refine N5_2Fin.ready_of_cum (N5_2.word_ordered b k x θ) fun s => ?_
    cases s
    · by_contra h; nlinarith [not_lt.1 h]
    · by_contra h; nlinarith [not_lt.1 h]

/-- The data of the smaller half disc are those of the larger one. -/
theorem steps_same (h0 : 0 < ε') (h : |c' - c| + ε' ≤ ε) {x : ℝ} (hx : |x + c'| < ε') (h1 : x ∉ (I.edgeSteps p c ε).changes)
    (h2 : x ∉ (I.edgeSteps p c' ε').changes) : (I.edgeSteps p c ε).value x = (I.edgeSteps p c' ε').value x := by
  have a1 := abs_lt.1 hx
  have a2 : |x + c| < ε := by
    have := abs_add_le (x + c') (c - c')
    rw [show x + c' + (c - c') = x + c by ring, abs_sub_comm] at this
    linarith
  have a3 := abs_lt.1 a2
  rw [(edgeSteps_spec p I c ε).2 x h1, (edgeSteps_spec p I c' ε').2 x h2]
  rw [min_eq_right (show -x ≤ c + 2 * ε by linarith), max_eq_right (show c - 2 * ε ≤ -x by linarith),
    min_eq_right (show -x ≤ c' + 2 * ε' by linarith), max_eq_right (show c' - 2 * ε' ≤ -x by linarith)]

theorem disc_sub (h : |c' - c| + ε' ≤ ε) : halfDisc c' ε' ≤ halfDisc c ε := by
  rw [halfDisc_eq, halfDisc_eq]
  intro z hz
  obtain ⟨h1, h2⟩ := mem_half.1 hz
  refine mem_half.2 ⟨?_, h2⟩
  have h3 : ‖((c - c' : ℝ) : ℂ)‖ = |c' - c| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have h4 := norm_add_le (z - ((-c' : ℝ) : ℂ)) ((c - c' : ℝ) : ℂ)
  rw [show z - ((-c' : ℝ) : ℂ) + ((c - c' : ℝ) : ℂ) = z - ((-c : ℝ) : ℂ) by push_cast; ring, h3] at h4
  linarith

theorem halfD_sub (h : |c' - c| + ε' ≤ ε) : halfD c' ε' ⊆ halfD c ε := by
  refine image_mono fun z hz => ⟨hz.1, ?_⟩
  have h3 : ‖((c - c' : ℝ) : ℂ)‖ = |c' - c| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have h4 := norm_add_le (z + c') ((c - c' : ℝ) : ℂ)
  rw [show z + c' + ((c - c' : ℝ) : ℂ) = z + c by push_cast; ring, h3] at h4
  linarith [hz.2]

/-- The field of the smaller half disc is a restriction. -/
theorem edgeField_restrict (hI : I.marked) (hε : 2 * ε < min π I.modulus) (h0 : 0 < ε) (h : |c' - c| + ε' ≤ ε) (g : Fld I.window) :
    restrictField (halfDisc c' ε') (I.edgeField p g c ε) = I.edgeField p g c' ε' := by
  have hm : 2 * ε < I.modulus := hε.trans_le (min_le_right _ _)
  have hball : points (halfBall (-c) ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [mem_half] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) I.openStrip := fun w hw =>
    ((I.angle_of_harmonic p (N79_1PosSta.turn_facts hI).2.1 (N79_1PosSta.turn_facts hI).2.2.1) w hw).1.continuousAt.continuousWithinAt
  have hcoe : points (halfDisc c ε) = points (halfBall (-c) ε) := by rw [halfDisc_eq]
  exact N21_2.restrictField_pullAdd (f := fun ζ => N79_1PosSta.E I (-Complex.I*ζ)) (disc_sub h)
    (by rw [hcoe]; exact (N79_1PosSta.edge_diff hI hm).mono hball) (by rw [hcoe]; exact (N79_1PosSta.edge_inj hI hε).mono hball)
    (by rw [hcoe]; exact fun ζ hζ => N79_1PosSta.maps_window hI (N79_1PosSta.in_strip hm (hball hζ)))
    (by rw [hcoe]; exact (hang.comp (by fun_prop) fun ζ hζ => N79_1PosSta.in_strip hm (hball hζ)).add continuousOn_const) g

theorem ready_change (hp : p.good) (h0 : 0 < ε') (h : |c' - c| + ε' ≤ ε) (hy : |y - c'| < ε') :
    (edgeWord p I j c ε y).ready ↔ (edgeWord p I j c' ε' y).ready := by
  have hb := (edgeSteps_spec p I c ε).1
  have hb' := (edgeSteps_spec p I c' ε').1
  have hS : IsOpen {x : ℝ | |x + c'| < ε'} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨e1, e2⟩ := lims_eq hb hb' hS (fun x hx h1 h2 => steps_same h0 h hx h1 h2) (y := -y) (neg_near hy)
  unfold edgeWord
  rw [ready_iff_lims hp.1.1 hb, ready_iff_lims hp.1.1 hb', e1, e2]

/-- The lines of the two half discs, for the field of the strip. -/
theorem lineIn_change (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (h0' : 0 < ε') (h : |c' - c| + ε' ≤ ε)
    (hy : |y - c'| < ε') (hW : (edgeWord p I j c ε y).ready) : ∀ᵐ g ∂I.gaussian p,
      lineIn p I j c' ε' y (I.edgeField p g c' ε') = (lineIn p I j c ε y (I.edgeField p g c ε)).through (halfD c' ε')ᶜ := by
  have hW' := (ready_change hp h0' h hy).1 hW
  have hb := (edgeSteps_spec p I c ε).1
  have hb' := (edgeSteps_spec p I c' ε').1
  have hy2 : |y - c| < ε := by have := abs_sub_le y c' c; linarith
  have hε' : 2 * ε' < min π I.modulus := by linarith [abs_nonneg (c' - c)]
  obtain ⟨F, -, hF, hF'⟩ := two_readers hp.1 hb hb' (-y) (pathAngle p j) c' ε' hW hW' (neg_near hy)
    fun x hx h1 h2 => steps_same h0' h hx h1 h2
  have a1 : ∀ᵐ g ∂I.gaussian p, lineIn p I j c' ε' y (I.edgeField p g c' ε') = F (I.edgeField p g c' ε') :=
    edge_transfer hI h0' hε' (P := fun k => lineIn p I j c' ε' y k = F k) (by
      filter_upwards [(lineIn_spec hp hy hW').2, hF'] with g g1 g2
      rw [g1]; exact g2.symm)
  have a2 : ∀ᵐ g ∂I.gaussian p, F (restrictField (halfDisc c' ε') (I.edgeField p g c ε)) =
      (lineIn p I j c ε y (I.edgeField p g c ε)).through (halfD c' ε')ᶜ :=
    edge_transfer hI h0 hε (P := fun k => F (restrictField (halfDisc c' ε') k) = (lineIn p I j c ε y k).through (halfD c' ε')ᶜ) (by
      filter_upwards [(lineIn_spec hp hy2 hW).2, hF] with g g1 g2
      rw [g1, N77_3Fin.Sup.through_through (compl_subset_compl.2 (halfD_sub h)),
        N43_1Fin.restrict_restrict (disc_sub h) (halfDisc_le c ε)]
      exact g2)
  filter_upwards [a1, a2] with g g1 g2
  rw [g1, ← g2, edgeField_restrict hI hε h0 h]

/-- **The change of the half disc.** -/
theorem changeStep : ChangeStep := by
  intro p I hp hI j c ε c' ε' y h0 hε h0' h hy hW
  have hW' := (ready_change hp h0' h hy).1 hW
  have hy2 : |y - c| < ε := by have := abs_sub_le y c' c; linarith
  have hε' : 2 * ε' < min π I.modulus := by linarith [abs_nonneg (c' - c)]
  refine ⟨hW', ?_⟩
  filter_upwards [lineIn_change hp hI h0 hε h0' h hy hW, edge_transfer hI h0 hε (P := fun k => InHalf c ε y (lineIn p I j c ε y k)) (ae_lineIn hp hy2 hW),
    edge_transfer hI h0' hε' (P := fun k => InHalf c' ε' y (lineIn p I j c' ε' y k)) (ae_lineIn hp hy hW')] with g g1 g2 g3
  rw [edgeLine_rot g2, edgeLine_rot g3]
  refine ⟨(rot_run g2.simple).1, ?_, ?_⟩
  · rw [(rot_run g2.simple).2, g2.start, rot_end]
  · rw [rot_through g2.half (fun x hx => half_ne (g2.near hx)), g1]

end IGBlueprint.Lib.N79_1Clo

#print axioms IGBlueprint.Lib.N79_1Clo.changeStep
