import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines
import IGBlueprint.Lib.P4K4Rays

/-! IG IV, P4, statement (2): the interaction rule at every common point of `H` which is new for both lines and at
which they do not arrive together.  The other line need not have been missed before: it is only new there.

Also: two lines which have arrived together at such a point are matched there on both sides.

Every clause is local at a point of `H`; nothing is said about the starts, about the real line, or (in the printed
form) about a ray beyond its first hit of the real line.  The proofs read the rule on interior rays which cover the
boundary lines near the point, by 27.5. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.Lib.P4K4

/-- The rule at every fresh common point of `H` at which the two lines have not arrived together. -/
def RuleFresh (k : ℝ) (a b : Passage) : Prop :=
  ∀ s t, a.freshAt b s t → a.pos s ∈ H → ¬ a.sameIn b s t → a.rule b k s t

/-- Two lines which have arrived together at a fresh common point of `H` are matched there on both sides. -/
def MatchedFresh (k : ℝ) (a b : Passage) : Prop :=
  ∀ s t, a.freshAt b s t → a.pos s ∈ H → a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t

private theorem freshAt_swap {a b : Passage} {s t : ℝ} (h : b.freshAt a t s) : a.freshAt b s t :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem of_ruleAt {k : ℝ} {a b : Passage}
    (h : ∀ s t, a.freshAt b s t → a.pos s ∈ H → RuleAt k a b s t ∧ RuleAt k b a t s) :
    (RuleFresh k a b ∧ RuleFresh k b a) ∧ (MatchedFresh k a b ∧ MatchedFresh k b a) := by
  have h' : ∀ t s, b.freshAt a t s → b.pos t ∈ H → RuleAt k b a t s := fun t s hf hH => by
    have hf' := freshAt_swap hf
    exact (h s t hf' (hf'.2.2 ▸ hH)).2
  exact ⟨⟨fun s t hf hH => (h s t hf hH).1.2, fun t s hf hH => (h' t s hf hH).2⟩,
    fun s t hf hH => (h s t hf hH).1.1, fun t s hf hH => (h' t s hf hH).1⟩

/-- The interior ray from `z` at angle `θ` and the boundary line from `x` at angle `φ`, of one field. -/
theorem fresh_rule_ray_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, RuleFresh k (Passage.ray hWin z (γ ω) k θ) (boundaryPassage k φ (X ω)) ∧
      RuleFresh k (boundaryPassage k φ (X ω)) (Passage.ray hWin z (γ ω) k θ) := by
  filter_upwards [ruleAt_ray_line P k x θ φ z hk b hb hr h hh hlaw γ hγ X hX] with ω h1
  exact (of_ruleAt h1).1

/-- The boundary lines of one field from `x` and `y`, which may be equal, at any angles. -/
theorem fresh_rule_line_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (hrx : (b.word k x θ).ready) (hry : (b.word k y φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (Y : Ω → Curve) (hY : BoundaryLine k b y φ P h Y) :
    ∀ᵐ ω ∂P, RuleFresh k (boundaryPassage k θ (X ω)) (boundaryPassage k φ (Y ω)) ∧
      RuleFresh k (boundaryPassage k φ (Y ω)) (boundaryPassage k θ (X ω)) := by
  filter_upwards [ruleAt_line_line P k x y θ φ hk b hb hrx hry h hh hlaw X hX Y hY] with ω h1
  exact (of_ruleAt h1).1

/-- The arrivals together, ray against line. -/
theorem fresh_matched_ray_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, MatchedFresh k (Passage.ray hWin z (γ ω) k θ) (boundaryPassage k φ (X ω)) ∧
      MatchedFresh k (boundaryPassage k φ (X ω)) (Passage.ray hWin z (γ ω) k θ) := by
  filter_upwards [ruleAt_ray_line P k x θ φ z hk b hb hr h hh hlaw γ hγ X hX] with ω h1
  exact (of_ruleAt h1).2

/-- The arrivals together, line against line. -/
theorem fresh_matched_line_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (hrx : (b.word k x θ).ready) (hry : (b.word k y φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (Y : Ω → Curve) (hY : BoundaryLine k b y φ P h Y) :
    ∀ᵐ ω ∂P, MatchedFresh k (boundaryPassage k θ (X ω)) (boundaryPassage k φ (Y ω)) ∧
      MatchedFresh k (boundaryPassage k φ (Y ω)) (boundaryPassage k θ (X ω)) := by
  filter_upwards [ruleAt_line_line P k x y θ φ hk b hb hrx hry h hh hlaw X hX Y hY] with ω h1
  exact (of_ruleAt h1).2

end IGBlueprint.Lib.P4K4
