import IGBlueprint.Lib.N79_1RulBasEdg

/-!
# Step 1b of 79.1, `BaseStep`: the order of two lines of the edge

`edge_order`: Theorem 1.5 (i) for two lines of the edge at heights which differ by `m` turns. `edge_single`: one line alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1RulBas

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut InteractingSLE
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec angle_turn)
open IGBlueprint.Lib.N79_1Edge (rot halfD)
open IGBlueprint.Lib.N79_1Pos (turn)
open IGBlueprint.Lib.N79_1Clo (lineIn lineIn_spec ae_lineIn edge_transfer edgeLine_rot InHalf line_geom)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {c ε : ℝ}

theorem translate_zero (q : Sph) : translate ((0 : ℝ) : ℂ) q = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + ((0 : ℝ) : ℂ)) = pt z; rw [Complex.ofReal_zero, add_zero]

theorem rep_zero {L M : Curve} {y : ℝ} (hL : L.Simple) (e : M = L.through (halfD c ε)ᶜ) (hin : InHalf c ε y M) : Rep (M.map rot) L 0 := by
  have h0 : L.map (translate ((-0 : ℝ) : ℂ)) = L := by
    rw [neg_zero]; exact N15_8Fin.map_ident _ translate_zero
  subst e
  have h := rep_of (c := c) (ε := ε) (y := y) (d := 0) hL (by rw [h0]; exact hin)
  rwa [h0] at h

/-- The first line. -/
theorem ae_first (hp : p.good) {s : Bool} {y : ℝ} (hy : |y - c| < ε) (hW : (edgeWord p I s c ε y).ready) :
    ∀ᵐ g ∂(I.edgeSteps p c ε).law, InHalf c ε y (lineIn p I s c ε y (restrictField (halfDisc c ε) g)) ∧
      Rep ((lineIn p I s c ε y (restrictField (halfDisc c ε) g)).map rot) ((I.edgeSteps p c ε).line p.q (-y) (pathAngle p s) g) 0 := by
  filter_upwards [(lineIn_spec hp hy hW).2, ae_lineIn hp hy hW, line_geom hp.1 (edgeSteps_spec p I c ε).1 hW] with g g1 g2 g3
  exact ⟨g2, rep_zero g3.1 g1 g2⟩

/-- The angle of the second line in the coordinate of the first one. -/
def lowAngle (p : PairParameters) (s : Bool) (m : ℤ) : ℝ := pathAngle p s + -(m * p.r) / chi p.q

/-- The second line, `m` turns higher. -/
theorem ae_second (hp : p.good) {s : Bool} {y : ℝ} (m : ℤ) (hy : |y - c| < ε)
    (hW : (edgeWord p I s (c + fullTurn * m) ε (y + fullTurn * m)).ready) :
    ((I.edgeSteps p c ε).word p.q (-y) (lowAngle p s m)).ready ∧ ∀ᵐ g ∂(I.edgeSteps p c ε).law,
      InHalf (c + fullTurn * m) ε (y + fullTurn * m) (lineIn p I s (c + fullTurn * m) ε (y + fullTurn * m)
        (turnDisc c ε (fullTurn * m) (-(m * p.r)) (restrictField (halfDisc c ε) g))) ∧
      Rep ((lineIn p I s (c + fullTurn * m) ε (y + fullTurn * m)
        (turnDisc c ε (fullTurn * m) (-(m * p.r)) (restrictField (halfDisc c ε) g))).map rot)
        ((I.edgeSteps p c ε).line p.q (-y) (lowAngle p s m) g) (fullTurn * m) := by
  have hb := (edgeSteps_spec p I c ε).1
  have hb' := (edgeSteps_spec p I (c + fullTurn * m) ε).1
  have hS := steps_shifted p I c ε m
  have hy' : |y + fullTurn * m - (c + fullTurn * m)| < ε := by rwa [add_sub_add_right_eq_sub]
  have ex : -(y + fullTurn * m) + fullTurn * m = -y := by ring
  have hr := (shift_ready hp.1 hb hb' hS).1 hW
  rw [ex] at hr
  refine ⟨hr, ?_⟩
  have hl := shift_law hb hb' hS
  have h1 := (lineIn_spec hp hy' hW).2.and (ae_lineIn hp hy' hW)
  rw [← hl.2] at h1
  have h2 := shift_line hp.1 hb hb' hS hW
  rw [ex] at h2
  filter_upwards [ae_of_ae_map hl.1 h1, h2, line_geom hp.1 hb hr] with g g1 g2 g3
  obtain ⟨g4, g5⟩ := g1
  rw [restrict_turn] at g4 g5
  rw [g2] at g4
  refine ⟨g5, ?_⟩
  rw [g4] at g5 ⊢
  exact rep_of g3.1 g5

theorem low_lt (hp : p.good) {s s' : Bool} {m : ℤ} (h : turn p s < turn p s' - m * p.r) : pathAngle p s < lowAngle p s' m := by
  have hχ : 0 < chi p.q := N43_1Fin.chi_pos hp.1
  refine lt_of_mul_lt_mul_right ?_ hχ.le
  unfold lowAngle
  rw [add_mul, div_mul_cancel₀ _ hχ.ne', angle_turn hp, angle_turn hp]
  linarith

/-- **The order of two lines of the edge.** -/
theorem edge_order (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) {s s' : Bool} {y y' : ℝ} {m : ℤ}
    (hy : |y - c| < ε) (hy' : |y' - c| < ε) (hyy : y ≤ y') (hθ : turn p s < turn p s' - m * p.r) (hW : (edgeWord p I s c ε y).ready)
    (hW' : (edgeWord p I s' (c + fullTurn * m) ε (y' + fullTurn * m)).ready) :
    ∀ᵐ h ∂I.gaussian p, ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂, EFits (I.edgeLine p s c ε y h) y 0 a γ₁ ∧
      EFits (I.edgeLine p s' (c + fullTurn * m) ε (y' + fullTurn * m) h) y' (fullTurn * m) a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁ := by
  obtain ⟨hr, h2⟩ := ae_second hp m hy' hW'
  have ho := ae_order hp.1 (edgeSteps_spec p I c ε).1 (neg_le_neg hyy) (low_lt hp hθ) hW hr
  have key := edge_transfer hI h0 hε (P := fun k => InHalf c ε y (lineIn p I s c ε y k) ∧
      InHalf (c + fullTurn * m) ε (y' + fullTurn * m) (lineIn p I s' (c + fullTurn * m) ε (y' + fullTurn * m) (turnDisc c ε (fullTurn * m) (-(m * p.r)) k)) ∧
      ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂, EFits ((lineIn p I s c ε y k).map rot) y 0 a γ₁ ∧
        EFits ((lineIn p I s' (c + fullTurn * m) ε (y' + fullTurn * m) (turnDisc c ε (fullTurn * m) (-(m * p.r)) k)).map rot) y' (fullTurn * m) a γ₂ ∧
          range γ₂ ⊆ closedLeftSide γ₁) (by
    filter_upwards [ho, ae_first hp hy hW, h2] with g g1 g2 g3
    refine ⟨g2.1, g3.1, fun a ha => ?_⟩
    obtain ⟨a₁, b1, b2⟩ := g2.2.time ha
    obtain ⟨a₂, c1, c2⟩ := g3.2.time ha
    obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := g1 (max a₁ a₂) ⟨b1.1.trans (le_max_left _ _), max_lt b1.2 c1.2⟩
    exact ⟨γ₁, γ₂, b2 _ (le_max_left _ _) _ _ f1, c2 _ (le_max_right _ _) _ _ f2, f3⟩)
  filter_upwards [key] with h hh
  obtain ⟨h3, h4, h5⟩ := hh
  rw [← edgeField_turn hI hε h0 m h] at h4 h5
  rw [edgeLine_rot h3, edgeLine_rot h4]
  exact h5

/-- Before its end the line of the edge is in the open half disc. -/
theorem rot_live {L : Curve} {y : ℝ} (hL : InHalf c ε y L) : ∀ t ∈ Ico (0:ℝ) 1, ∃ w : ℂ, (L.map rot).run t = pt w ∧ ‖w - c * Complex.I‖ < ε := by
  intro t ht
  obtain ⟨g, -, g1, gm, gt, gr⟩ := map_clock hL.simple N79_1Edge.continuous_rot N79_1Edge.injective_rot
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨z, ⟨-, hz⟩, e⟩ := hL.live (g t) ⟨(gt ht').1, g1 ▸ gm ht' ⟨zero_le_one, le_rfl⟩ ht.2⟩
  refine ⟨-Complex.I * z, by rw [gr t ht', ← e]; rfl, ?_⟩
  rwa [show -Complex.I * z - (c : ℂ) * Complex.I = -Complex.I * (z + c) by ring, norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- **One line of the edge.** -/
theorem edge_single (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) {s : Bool} {y : ℝ} (hy : |y - c| < ε)
    (hW : (edgeWord p I s c ε y).ready) :
    ∀ᵐ h ∂I.gaussian p, (I.edgeLine p s c ε y h).Simple ∧
      (∀ t ∈ Ico (0:ℝ) 1, ∃ w : ℂ, (I.edgeLine p s c ε y h).run t = pt w ∧ ‖w - c * Complex.I‖ < ε) ∧ ∀ a ∈ Ico (0:ℝ) 1, ∃ γ, EFits (I.edgeLine p s c ε y h) y 0 a γ := by
  have key := edge_transfer hI h0 hε (P := fun k => InHalf c ε y (lineIn p I s c ε y k) ∧
      ∀ a ∈ Ico (0:ℝ) 1, ∃ γ, EFits ((lineIn p I s c ε y k).map rot) y 0 a γ) (by
    filter_upwards [ae_single hp.1 (edgeSteps_spec p I c ε).1 hW, ae_first hp hy hW] with g g1 g2
    refine ⟨g2.1, fun a ha => ?_⟩
    obtain ⟨a₁, b1, b2⟩ := g2.2.time ha
    obtain ⟨γ, f⟩ := g1 a₁ b1
    exact ⟨γ, b2 _ le_rfl _ _ f⟩)
  filter_upwards [key] with h hh
  rw [edgeLine_rot hh.1]
  exact ⟨(N79_1Clo.rot_run hh.1.simple).1, rot_live hh.1, hh.2⟩

end IGBlueprint.Lib.N79_1RulBas
