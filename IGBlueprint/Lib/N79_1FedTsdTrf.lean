import IGBlueprint.Lib.N79_1FedStyFre
import IGBlueprint.Lib.N79_1RulBas
import IGBlueprint.Lib.N79_1CloMrk

/-!
# `TurnSide` of node 79.1: almost sure facts for the field of the reference

`Refs p I x L T`: for almost every path and disk field the property `T` holds for all fields of the strip over the disk field. `refs_turn`: an almost sure
property of the half-plane field holds for the field of the edge at a rational height and at all its turns. `refs_change`: the change of the half disc.
`refs_pair`: Theorem 1.5 (i) for a line of the edge and a line some turns higher or lower, both orders.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1FedTsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed InteractingSLE.Supp9B
open InteractingSLE (closedLeftSide)
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (rot halfD)
open IGBlueprint.Lib.N79_1Pos (capOut)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn ready_change steps_same halfD_sub halfDisc_le two_readers neg_near edgeField_restrict
  edgeLine_rot rot_through half_ne line_geom)
open IGBlueprint.Lib.N79_1RulBas (turnDisc shift_law steps_shifted restrict_turn edgeField_turn Rep Fits EFits ae_order ae_single ae_first ae_second lowAngle)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {L : CircleWord → Measure DiskPair}

/-- For almost every path and disk field, `T` holds for all fields of the strip over the disk field. -/
def Refs (p : PairParameters) (I : AnnularCut) (x : ℝ) (L : CircleWord → Measure DiskPair) (T : Fld I.window → Prop) : Prop :=
  ∀ᵐ y ∂L (refWord p I), ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → T h

/-- The situation of the texts of `InRefs`. -/
structure Sit (p : PairParameters) (I : AnnularCut) (x : ℝ) (L : CircleWord → Measure DiskPair) : Prop where
  good : p.good
  marked : I.marked
  sep : I.separated
  tip : TipRead I
  lvl : x ∈ Ioo 0 I.modulus
  ker : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L

/-- **An almost sure property of the half-plane field**, at a rational height and at all its turns. -/
theorem refs_turn (S : Sit p I x L) {c ε : ℚ} (h0 : 0 < ε) (hε : 2 * (ε:ℝ) < min π I.modulus) (hx : (ε:ℝ) < mid I x) (m : ℤ)
    {P : Fld (halfDisc (c + fullTurn * m) ε) → Prop}
    (h : ∀ᵐ g ∂(I.edgeSteps p (c + fullTurn * m) ε).law, P (restrictField (halfDisc (c + fullTurn * m) ε) g)) :
    Refs p I x L fun h => P (I.edgeField p h (c + fullTurn * m) ε) := by
  have hl := shift_law (edgeSteps_spec p I c ε).1 (edgeSteps_spec p I (c + fullTurn * m) ε).1 (steps_shifted p I c ε m)
  rw [← hl.2] at h
  have h1 := ae_of_ae_map hl.1 h
  simp only [restrict_turn] at h1
  filter_upwards [edge_transfer_ref S.good S.marked S.sep S.tip S.lvl S.ker h0 hε hx
    (P := fun k => P (turnDisc c ε (fullTurn * m) (-(m * p.r)) k)) h1] with y hy g hg
  rw [edgeField_turn S.marked hε (by exact_mod_cast h0) m g]
  exact hy g hg

/-- **The change of the half disc**, from the turn of a rational height to a rational height. -/
theorem refs_change (S : Sit p I x L) {c ε c' ε' : ℚ} {y : ℝ} (h0 : 0 < ε) (hε : 2 * (ε:ℝ) < min π I.modulus) (hx : (ε:ℝ) < mid I x) (m : ℤ)
    (h0' : 0 < ε') (h : |(c':ℝ) - (c + fullTurn * m)| + ε' ≤ ε) (hy : |y - c'| < ε') (hW' : (edgeWord p I false c' ε' y).ready) :
    (edgeWord p I false (c + fullTurn * m) ε y).ready ∧ Refs p I x L fun h => (I.edgeLine p false (c + fullTurn * m) ε y h).Simple ∧
      (I.edgeLine p false c' ε' y h).Simple ∧ I.edgeLine p false c' ε' y h = (I.edgeLine p false (c + fullTurn * m) ε y h).through (capOut c' ε') := by
  have h0r : (0:ℝ) < ε := by exact_mod_cast h0
  have h0r' : (0:ℝ) < ε' := by exact_mod_cast h0'
  have hW := (ready_change S.good h0r' h hy).2 hW'
  have hy2 : |y - (c + fullTurn * m)| < ε := by have := abs_sub_le y c' (c + fullTurn * m); linarith
  have hle : (ε':ℝ) ≤ ε := by linarith [abs_nonneg ((c':ℝ) - (c + fullTurn * m))]
  have hb := (edgeSteps_spec p I (c + fullTurn * m) ε).1
  have hb' := (edgeSteps_spec p I c' ε').1
  obtain ⟨F, -, hF, hF'⟩ := two_readers S.good.1 hb hb' (-y) (pathAngle p false) c' ε' hW hW' (neg_near hy)
    fun x hx h1 h2 => steps_same h0r' h hx h1 h2
  have a1 := edge_transfer_ref S.good S.marked S.sep S.tip S.lvl S.ker h0' (by linarith) (by linarith)
    (P := fun k => lineIn p I false c' ε' y k = F k ∧ InHalf c' ε' y (lineIn p I false c' ε' y k)) (by
      filter_upwards [(lineIn_spec S.good hy hW').2, hF', ae_lineIn S.good hy hW'] with g g1 g2 g3
      exact ⟨by rw [g1]; exact g2.symm, g3⟩)
  have a2 := refs_turn S h0 hε hx m
    (P := fun k => F (restrictField (halfDisc c' ε') k) = (lineIn p I false (c + fullTurn * m) ε y k).through (halfD c' ε')ᶜ ∧
      InHalf (c + fullTurn * m) ε y (lineIn p I false (c + fullTurn * m) ε y k)) (by
      filter_upwards [(lineIn_spec S.good hy2 hW).2, hF, ae_lineIn S.good hy2 hW] with g g1 g2 g3
      refine ⟨?_, g3⟩
      rw [g1, N77_3Fin.Sup.through_through (compl_subset_compl.2 (halfD_sub h)),
        N43_1Fin.restrict_restrict (N79_1Clo.disc_sub h) (halfDisc_le _ _)]
      exact g2)
  refine ⟨hW, ?_⟩
  filter_upwards [a1, a2] with w w1 w2 g hg
  obtain ⟨b1, b2⟩ := w1 g hg
  obtain ⟨b3, b4⟩ := w2 g hg
  refine ⟨by rw [edgeLine_rot b4]; exact N79_1Edge.rot_simple b4.simple, by rw [edgeLine_rot b2]; exact N79_1Edge.rot_simple b2.simple, ?_⟩
  rw [edgeLine_rot b2, edgeLine_rot b4, rot_through b4.half (fun x hx => half_ne (b4.near hx)), ← b3, b1, edgeField_restrict S.marked hε h0r h g]

/-- **One line of the edge** runs along a proper curve. -/
theorem refs_single (S : Sit p I x L) {c ε : ℚ} {y : ℝ} (h0 : 0 < ε) (hε : 2 * (ε:ℝ) < min π I.modulus) (hx : (ε:ℝ) < mid I x) (hy : |y - c| < ε)
    (hW : (edgeWord p I false c ε y).ready) : Refs p I x L fun h => ∀ a ∈ Ico (0:ℝ) 1, ∃ γ, EFits (I.edgeLine p false c ε y h) y 0 a γ := by
  filter_upwards [edge_transfer_ref S.good S.marked S.sep S.tip S.lvl S.ker h0 hε hx (P := fun k => InHalf c ε y (lineIn p I false c ε y k) ∧
      ∀ a ∈ Ico (0:ℝ) 1, ∃ γ, EFits ((lineIn p I false c ε y k).map rot) y 0 a γ) (by
    filter_upwards [ae_single S.good.1 (edgeSteps_spec p I c ε).1 hW, ae_first S.good hy hW] with g g1 g2
    refine ⟨g2.1, fun a ha => ?_⟩
    obtain ⟨a₁, b1, b2⟩ := g2.2.time ha
    obtain ⟨γ, f⟩ := g1 a₁ b1
    exact ⟨γ, b2 _ le_rfl _ _ f⟩)] with w hw g hg
  obtain ⟨h1, h2⟩ := hw g hg
  rw [edgeLine_rot h1]; exact h2

/-- **A line of the edge and a line `m` turns higher**, both seen at the height of the first one. For `m < 0` the second line has the larger angle. -/
theorem refs_pair (S : Sit p I x L) {c ε : ℚ} {y y' : ℝ} (h0 : 0 < ε) (hε : 2 * (ε:ℝ) < min π I.modulus) (hx : (ε:ℝ) < mid I x) (m : ℤ)
    (hy : |y - c| < ε) (hy' : |y' - c| < ε) (hW : (edgeWord p I false c ε y).ready)
    (hW' : (edgeWord p I false (c + fullTurn * m) ε (y' + fullTurn * m)).ready) :
    Refs p I x L fun h => ∀ a ∈ Ico (0:ℝ) 1,
      (m < 0 → y ≤ y' → ∃ γ γ', EFits (I.edgeLine p false c ε y h) y 0 a γ ∧
        EFits (I.edgeLine p false (c + fullTurn * m) ε (y' + fullTurn * m) h) y' (fullTurn * m) a γ' ∧ range γ ⊆ closedRightSide γ') ∧
      (0 < m → y' ≤ y → ∃ γ γ', EFits (I.edgeLine p false c ε y h) y 0 a γ ∧
        EFits (I.edgeLine p false (c + fullTurn * m) ε (y' + fullTurn * m) h) y' (fullTurn * m) a γ' ∧ range γ ⊆ closedLeftSide γ') := by
  have hb := (edgeSteps_spec p I c ε).1
  have hr : 0 < p.r := S.good.2.1.trans S.good.2.2
  have hχ : 0 < chi p.q := N43_1Fin.chi_pos S.good.1
  obtain ⟨hr', h2⟩ := ae_second S.good m hy' hW'
  set Q : Fld (halfDisc c ε) → Prop := fun k => InHalf c ε y (lineIn p I false c ε y k) ∧
      InHalf (c + fullTurn * m) ε (y' + fullTurn * m) (lineIn p I false (c + fullTurn * m) ε (y' + fullTurn * m) (turnDisc c ε (fullTurn * m) (-(m * p.r)) k)) ∧
      ∀ a ∈ Ico (0:ℝ) 1,
      (m < 0 → y ≤ y' → ∃ γ γ', EFits ((lineIn p I false c ε y k).map rot) y 0 a γ ∧
        EFits ((lineIn p I false (c + fullTurn * m) ε (y' + fullTurn * m) (turnDisc c ε (fullTurn * m) (-(m * p.r)) k)).map rot) y' (fullTurn * m) a γ' ∧
          range γ ⊆ closedRightSide γ') ∧
      (0 < m → y' ≤ y → ∃ γ γ', EFits ((lineIn p I false c ε y k).map rot) y 0 a γ ∧
        EFits ((lineIn p I false (c + fullTurn * m) ε (y' + fullTurn * m) (turnDisc c ε (fullTurn * m) (-(m * p.r)) k)).map rot) y' (fullTurn * m) a γ' ∧
          range γ ⊆ closedLeftSide γ') with hQ
  have key := edge_transfer_ref S.good S.marked S.sep S.tip S.lvl S.ker h0 hε hx (P := Q) (by
    have o1 : ∀ᵐ g ∂(I.edgeSteps p c ε).law, m < 0 → y ≤ y' → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂, Fits ((I.edgeSteps p c ε).line p.q (-y) (pathAngle p false) g) (-y) a γ₁ ∧
        Fits ((I.edgeSteps p c ε).line p.q (-y') (lowAngle p false m) g) (-y') a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁ := by
      by_cases hm : m < 0 ∧ y ≤ y'
      · have hm' : (m:ℝ) < 0 := by exact_mod_cast hm.1
        have hlt : pathAngle p false < lowAngle p false m := by
          unfold lowAngle
          have : 0 < -(m * p.r) / chi p.q := div_pos (by nlinarith) hχ
          linarith
        filter_upwards [ae_order S.good.1 hb (neg_le_neg hm.2) hlt hW hr'] with g hg _ _ using hg
      · exact .of_forall fun g h1 h2 => absurd ⟨h1, h2⟩ hm
    have o2 : ∀ᵐ g ∂(I.edgeSteps p c ε).law, 0 < m → y' ≤ y → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂, Fits ((I.edgeSteps p c ε).line p.q (-y') (lowAngle p false m) g) (-y') a γ₁ ∧
        Fits ((I.edgeSteps p c ε).line p.q (-y) (pathAngle p false) g) (-y) a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁ := by
      by_cases hm : 0 < m ∧ y' ≤ y
      · have hm' : (0:ℝ) < m := by exact_mod_cast hm.1
        have hlt : lowAngle p false m < pathAngle p false := by
          unfold lowAngle
          have : -(m * p.r) / chi p.q < 0 := div_neg_of_neg_of_pos (by nlinarith) hχ
          linarith
        filter_upwards [ae_order S.good.1 hb (neg_le_neg hm.2) hlt hr' hW] with g hg _ _ using hg
      · exact .of_forall fun g h1 h2 => absurd ⟨h1, h2⟩ hm
    filter_upwards [o1, o2, ae_first S.good hy hW, h2] with g g1 g2 g3 g4
    refine ⟨g3.1, g4.1, fun a ha => ?_⟩
    obtain ⟨a₁, b1, b2⟩ := g3.2.time ha
    obtain ⟨a₂, c1, c2⟩ := g4.2.time ha
    have hmax : max a₁ a₂ ∈ Ico (0:ℝ) 1 := ⟨b1.1.trans (le_max_left _ _), max_lt b1.2 c1.2⟩
    refine ⟨fun hm hyy => ?_, fun hm hyy => ?_⟩
    · obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := g1 hm hyy _ hmax
      refine ⟨γ₁, γ₂, b2 _ (le_max_left _ _) _ _ f1, c2 _ (le_max_right _ _) _ _ f2,
        range_subset_closedRightSide f1.1 f2.1 (by rw [f1.2.1]; simp) (by rw [f2.2.1]; simp) ?_ f3⟩
      rw [f1.2.1, f2.2.1, Complex.ofReal_re, Complex.ofReal_re]; linarith
    · obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := g2 hm hyy _ hmax
      exact ⟨γ₂, γ₁, b2 _ (le_max_left _ _) _ _ f2, c2 _ (le_max_right _ _) _ _ f1, f3⟩)
  filter_upwards [key] with w hw h hh
  obtain ⟨h3, h4, h5⟩ := hw h hh
  rw [← edgeField_turn S.marked hε (by exact_mod_cast h0) m h] at h4 h5
  rw [edgeLine_rot h3, edgeLine_rot h4]
  exact h5

end IGBlueprint.Lib.N79_1FedTsd
