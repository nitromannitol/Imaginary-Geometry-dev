import IGBlueprint.Lib.N79_1CloTwo
import IGBlueprint.Lib.N79_1CloPts
import IGBlueprint.Lib.N79_1PosStaLaw
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N77_3FinSpa
import IGBlueprint.Lib.N80_3FinRibTrv

/-!
# Node 79.1, lines in small windows: the lines of the edge as lines of a half-plane field

`edge_transfer`: almost sure properties of the half-plane field in a half disc hold for the field of the strip, with no measurability.
`lineIn`: the line of the half-plane field up to its exit, as a function of the field in the half disc; `edgeLine` is its quarter turn.
`changeStep : ChangeStep`.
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

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {j : Bool} {c ε y : ℝ}

theorem halfDisc_le (c ε : ℝ) : halfDisc c ε ≤ hWin := by rw [halfDisc_eq]; exact fun z hz => (mem_half.1 hz).2

/-- **Transfer from the half-plane field to the field of the strip**, with no measurability. -/
theorem edge_transfer (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) {P : Fld (halfDisc c ε) → Prop}
    (h : ∀ᵐ g ∂(I.edgeSteps p c ε).law, P (restrictField (halfDisc c ε) g)) : ∀ᵐ h ∂I.gaussian p, P (I.edgeField p h c ε) := by
  have := HalfDiscLine.prob_steps (edgeSteps_spec p I c ε).1
  have s1 : StandardBorelSpace (Fld (halfDisc c ε)) := LQGMetric.standardBorelSpace_distOn _
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hm := (N79Transfer.measurable_restrict (halfDisc_le c ε)).aemeasurable (μ := (I.edgeSteps p c ε).law)
  exact ae_of_ae_map (edgeField_meas (p := p) (c := c) hI h0 hε).aemeasurable
    ((edge_equiv p hI h0 hε).1.ae_le (IGBlueprint.Lib.N79_1Image.ae_map_of_standard hm h))

/-- The line of the half-plane field from `-y` up to its exit, read in the half disc. -/
def lineIn (p : PairParameters) (I : AnnularCut) (j : Bool) (c ε y : ℝ) : Fld (halfDisc c ε) → Curve :=
  Classical.epsilon (I.EdgeVersion p j c ε y)

theorem neg_near (hy : |y - c| < ε) : |-y + c| < ε := by rw [show -y + c = -(y - c) by ring, abs_neg]; exact hy

theorem lineIn_spec (hp : p.good) (hy : |y - c| < ε) (hW : (edgeWord p I j c ε y).ready) :
    Measurable (lineIn p I j c ε y) ∧ ∀ᵐ g ∂(I.edgeSteps p c ε).law, lineIn p I j c ε y (restrictField (halfDisc c ε) g) =
      ((I.edgeSteps p c ε).line p.q (-y) (pathAngle p j) g).through (halfD c ε)ᶜ :=
  Classical.epsilon_spec (p := I.EdgeVersion p j c ε y)
    (HalfDiscLine.exists_stopped_line_reader hp.1 (edgeSteps_spec p I c ε).1 (-y) (pathAngle p j) c ε hW (neg_near hy))

/-- A line of a half-plane field with a ready word is simple. -/
theorem line_geom {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} (hr : (b.word k x θ).ready) :
    ∀ᵐ g ∂b.law, (b.line k x θ g).Simple ∧ (b.line k x θ g).start = pt (x : ℂ) ∧ (b.line k x θ g).trace ⊆ closure half := by
  have h := moved_law hk hb hr
  have h1 := N79_1PosSta.ae_graph hk hr
  rw [← h.2] at h1
  filter_upwards [ae_of_ae_map h.1 h1, N79Edges.ae_start_trace hk.1 hb x θ] with g g1 g2
  exact ⟨(ExtWangWuLevel.map_simple g1.1 (N30_2Trace.continuous_translate _) (HalfDiscLine.translate_injective _)).1, g2⟩

theorem half_mem {x : Sph} (h : x ∈ closure half) (hx : x ≠ pole) : ∃ z : ℂ, x = pt z ∧ 0 ≤ z.im := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  exact ⟨z, rfl, by
    have h1 : z ∈ closure {w : ℂ | 0 < w.im} := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]; exact h
    rwa [Complex.closure_setOf_lt_im] at h1⟩

/-- The geometry of the stopped line. -/
structure InHalf (c ε y : ℝ) (L : Curve) : Prop where
  simple : L.Simple
  start : L.run 0 = pt ((-y : ℝ) : ℂ)
  near : L.trace ⊆ pt '' closedBall (-(c : ℂ)) ε
  half : L.trace ⊆ closure half
  live : ∀ t ∈ Ico (0:ℝ) 1, L.run t ∈ halfD c ε

theorem stopped_in {L : Curve} (hL : L.Simple) (h0 : L.start = pt ((-y : ℝ) : ℂ)) (ht : L.trace ⊆ closure half) (hy : |y - c| < ε) :
    InHalf c ε y (L.through (halfD c ε)ᶜ) := by
  have hpos : 0 < L.firstTime (halfD c ε)ᶜ := N79Edges.firstTime_pos h0 ht (neg_near hy)
  have hmem := N37_3.firstTime_mem L (halfD c ε)ᶜ
  have hrun : ∀ s ∈ unitInterval, (L.through (halfD c ε)ᶜ).run s = L.run (L.firstTime (halfD c ε)ᶜ * s) := fun s hs => N1_1.part_run L hmem hs
  have hst : (L.through (halfD c ε)ᶜ).run 0 = pt ((-y : ℝ) : ℂ) := by rw [hrun 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; exact h0
  refine ⟨N43_4Fin.part_simple hL hpos hmem.2, hst, ?_, ?_, fun t ht' => ?_⟩
  · rintro _ ⟨t, ht', rfl⟩
    exact N79_1Edge.through_mem (neg_near hy) hst t ht'
  · rintro _ ⟨t, ht', rfl⟩
    rw [hrun t ht']
    exact ht ⟨_, ⟨mul_nonneg hmem.1 ht'.1, mul_le_one₀ hmem.2 ht'.1 ht'.2⟩, rfl⟩
  · rw [hrun t ⟨ht'.1, ht'.2.le⟩]
    by_contra h
    have h1 : L.firstTime (halfD c ε)ᶜ * t < L.firstTime (halfD c ε)ᶜ := mul_lt_of_lt_one_right hpos ht'.2
    refine absurd (csInf_le (N37_3.firstTime_bdd L _) (mem_insert_of_mem _ ⟨?_, h⟩)) (not_le.2 h1)
    exact ⟨mul_nonneg hmem.1 ht'.1, h1.le.trans hmem.2⟩

theorem half_ne {x : Sph} (h : x ∈ pt '' closedBall (-(c : ℂ)) ε) : x ≠ pole := N79_1Edge.ne_infty_of_mem h

/-- The line of the edge is a quarter turn of the line of the half-plane. -/
theorem edgeLine_rot {h : Fld I.window} (hL : InHalf c ε y (lineIn p I j c ε y (I.edgeField p h c ε))) :
    I.edgeLine p j c ε y h = (lineIn p I j c ε y (I.edgeField p h c ε)).map rot :=
  N79_1Edge.map_eq_rot fun t ht => half_ne (hL.near ⟨t, ht, rfl⟩)

theorem ae_lineIn (hp : p.good) (hy : |y - c| < ε) (hW : (edgeWord p I j c ε y).ready) :
    ∀ᵐ g ∂(I.edgeSteps p c ε).law, InHalf c ε y (lineIn p I j c ε y (restrictField (halfDisc c ε) g)) := by
  filter_upwards [(lineIn_spec hp hy hW).2, line_geom hp.1 (edgeSteps_spec p I c ε).1 hW] with g g1 g2
  rw [g1]; exact stopped_in g2.1 g2.2.1 g2.2.2 hy

theorem rot_run {L : Curve} (hL : L.Simple) : (L.map rot).Simple ∧ (L.map rot).run 0 = rot (L.run 0) :=
  ⟨(ExtWangWuLevel.map_simple hL N79_1Edge.continuous_rot N79_1Edge.injective_rot).1,
    (ExtWangWuLevel.map_simple hL N79_1Edge.continuous_rot N79_1Edge.injective_rot).2.1⟩

theorem rot_end (y : ℝ) : rot (pt ((-y : ℝ) : ℂ)) = pt (y * Complex.I) := by
  rw [N79_1Edge.rot_pt]; congr 1; push_cast; ring

/-- The quarter turn of a curve of the closed half-plane stopped at its exit from a half disc. -/
theorem rot_through {L : Curve} (hh : L.trace ⊆ closure half) (hn : ∀ x ∈ L.trace, x ≠ pole) (c r : ℝ) :
    (L.map rot).through (capOut c r) = (L.through (halfD c r)ᶜ).map rot := by
  set E : Set Sph := (pt '' ball (-(c : ℂ)) r)ᶜ with hE
  have hEc : IsClosed E := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl
  have hi := N79_1Edge.injective_rot
  have h1 : L.through (halfD c r)ᶜ = L.through E := by
    refine N80_3Fin.through_congr fun x hx => not_congr ?_
    obtain ⟨z, rfl, hz⟩ := half_mem (hh hx) (hn x hx)
    constructor
    · rintro ⟨w, ⟨-, h2⟩, h3⟩
      exact ⟨w, by rw [mem_ball_iff_norm, sub_neg_eq_add]; exact h2, h3⟩
    · rintro ⟨w, h2, h3⟩
      obtain rfl := OnePoint.coe_injective h3
      exact ⟨w, ⟨hz, by rwa [mem_ball_iff_norm, sub_neg_eq_add] at h2⟩, rfl⟩
  rw [h1, ← N4_1.through_map_injective N79_1Edge.continuous_rot hi hEc]
  refine N80_3Fin.through_congr fun x hx => ?_
  rw [N30_2Trace.trace_map _ N79_1Edge.continuous_rot] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨z, rfl, hz⟩ := half_mem (hh hx) (hn x hx)
  rw [hi.mem_set_image]
  refine not_congr ?_
  have e : ‖-Complex.I * z - (c : ℂ) * Complex.I‖ = ‖z + c‖ := by
    rw [show -Complex.I * z - (c : ℂ) * Complex.I = -Complex.I * (z + c) by ring, norm_mul, norm_neg, Complex.norm_I, one_mul]
  constructor
  · rintro ⟨w, ⟨-, h2⟩, h3⟩
    obtain rfl : w = -Complex.I * z := OnePoint.coe_injective (h3.trans (N79_1Edge.rot_pt z))
    exact ⟨z, by rw [mem_ball_iff_norm, sub_neg_eq_add, ← e]; exact h2, rfl⟩
  · rintro ⟨w, h2, h3⟩
    obtain rfl := OnePoint.coe_injective h3
    rw [mem_ball_iff_norm, sub_neg_eq_add] at h2
    exact ⟨-Complex.I * w, ⟨by simpa using hz, by rw [e]; exact h2⟩, (N79_1Edge.rot_pt w).symm⟩

end IGBlueprint.Lib.N79_1Clo
