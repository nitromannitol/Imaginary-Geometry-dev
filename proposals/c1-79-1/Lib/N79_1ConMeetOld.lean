import IGBlueprint.Lib.N79_1ConMeetWeak

/-! ## `MeetOn` on the old edge: the two cases which the proof does not reach, as named statements -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N62_7Fin
open scoped NNReal ENNReal Real Classical

/-- The word of an edge line of a cut, for path 2. -/
abbrev edgeWord (p : PairParameters) (I : AnnularCut) (i : ℚ × ℚ × ℝ) :=
  (I.edgeSteps p i.1 i.2.1).word p.q (-i.2.2) (pathAngle p true)

/-- `A` runs along the edge line `i` of `I` around its time `t`, as the edge clause of `follows` gives it. -/
def RunsAlong (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (A : Curve) (t : ℝ) (i : ℚ × ℚ × ℝ) : Prop :=
  EdgeOk p I true i ∧ ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ t < b ∧ b < 1 ∧ (A.part a b).subarc (lineOf p I h true (.inr i))

/-- `MeetOn` at a contact on the old edge, in the case `C` of the two edge lines (`i` of `J`, `i'` of `I`) and of the
heights of the contact in `J` and in `I`. -/
def OldContact (p : PairParameters)
    (C : AnnularCut → AnnularCut → ℚ × ℚ × ℝ → ℚ × ℚ × ℝ → ℝ → ℝ → Prop) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ i, EdgeOk p J true i → ∀ s0 s q0 q : ℝ, 0 ≤ s0 → s0 < s → s < 1 →
      0 ≤ q0 → q0 < q → q < 1 →
      H.run '' Icc s0 s = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q0 q →
      H.run s0 = (lineOf p J (restrictField J.window h) true (.inr i)).run q0 →
      H.run s = (lineOf p J (restrictField J.window h) true (.inr i)).run q → H.run s ∈ J.base →
      ∀ t ∈ Ico (0 : ℝ) 1, A.run t = pt (Φc (value (H.run s))) → A.run t ∈ I.base →
      ∀ i', RunsAlong p I h A t i' → C I J i i' (value (H.run s)).im (Φc (value (H.run s))).im →
        ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc q 1,
          H.run '' Icc s u = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q v

/-- **(a)** one of the two edge words is ready and not legal. -/
def MeetOnIllegal (p : PairParameters) : Prop :=
  OldContact p fun I J i i' _ _ => ¬ ((edgeWord p J i).legal ∧ (edgeWord p I i').legal)

/-- **(b)** the two words are legal and the contact is not on the same side of the two roots. -/
def MeetOnCrossSide (p : PairParameters) : Prop :=
  OldContact p fun I J i i' y y' =>
    (edgeWord p J i).legal ∧ (edgeWord p I i').legal ∧ (i.2.2 - y) * (i'.2.2 - y') ≤ 0

/-- both are weaker than `MeetOn` -/
theorem oldContact_of_meetOn {p : PairParameters} (hM : MeetOn p)
    (C : AnnularCut → AnnularCut → ℚ × ℚ × ℝ → ℚ × ℚ × ℝ → ℝ → ℝ → Prop) : OldContact p C := by
  intro I good s hs K hKg
  filter_upwards [hM I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i ok s0 s q0 q h0 h1 h2 h3 h4 h5 e0 e1 e2 hb _ _ _ _ _ _ _
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i ok s0 s q0 q h0 h1 h2 h3 h4 h5 e0 e1 e2 hb

end IGBlueprint.Root79Line2
