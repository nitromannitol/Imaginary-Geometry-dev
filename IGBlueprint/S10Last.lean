import IGBlueprint.Bands
import IGBlueprint.Updates

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! From a stopped prefix to a whole conditional two-force sample.
Extreme images include passive points at ±b. -/

def Stage.imageOf (a : Stage) (s : Side) (x : ℝ) : ℝ≥0 → ℝ :=
  Classical.epsilon (s.select (InteractingSLE.IsLeftForceImage a.W x)
    (InteractingSLE.IsRightForceImage a.W x))

def PrefixStop.time (S : PrefixStop) (a : Stage) : ℝ≥0 :=
  sInf {t | a.segment t = S.cut a.path}

def PrefixStop.before (S : PrefixStop) (radius : ℝ) : Set Stage :=
  {a | a.path ∈ S.live ∧ (S.time a : ℝ≥0∞) < a.life ∧
    (S.cut a.path).finiteTrace ⊆ Metric.ball (0 : ℂ) radius}

abbrev CutPair := Curve × ℝ × ℝ

def PrefixStop.extremes (S : PrefixStop) (b : ℝ) (a : Stage) : CutPair :=
  let t := S.time a
  (S.cut a.path, a.W t - a.imageOf .left (-b) t, a.imageOf .right b t - a.W t)

def comparableGaps (ε x y : ℝ) :=
  0 < x ∧ 0 < y ∧ ε*(x+y) ≤ x ∧ ε*(x+y) ≤ y

def freshChord (k : ℝ) (w : Word) (z : CutPair) :=
  chordal k (.two (w.total .left) (w.total .right) z.2.1 z.2.2)

def FreshComparison (k : ℝ) (w : Word) (b R ε err : ℝ) : Prop :=
  ∃ S : PrefixStop, S.Valid ∧
    let μ := stageLaw k w
    let E := S.before (R*b)
    let data := S.extremes b
    let rest := fun a => Stage.liftedFuture a (S.time a)
    (∀ᵐ a ∂μ.restrict E, comparableGaps ε (data a).2.1 (data a).2.2) ∧
    (∃ J : Measure (Stage × Curve), J.map Prod.fst = μ ∧
      Given (J.restrict (Prod.fst ⁻¹' E)) (data ∘ Prod.fst) Prod.snd (freshChord k w) ∧
      J.real {p | p.1.life = ⊤ ∧ ¬(p.1 ∈ E ∧ rest p.1 = p.2)} ≤ err) ∧
    ∀ (A : Set (CutPair × Curve)) (p : ℝ), MeasurableSet A → 0 ≤ p →
      (∀ᵐ a ∂μ.restrict E, (freshChord k w (data a)).real {c | (data a,c) ∈ A} ≤ p) →
      μ.real {a | a.life = ⊤ ∧ (a ∉ E ∨ (data a,rest a) ∈ A)} ≤ p + err

def ReverseCost (k l r ε C δ : ℝ) : Prop :=
  ∀ x y, comparableGaps ε x y →
    let v := Word.two l r x y
    ∀ (A : Set Curve) (p : ℝ), MeasurableSet A → 0 ≤ p → (chordal k v.check).real A ≤ p →
      (reverseLaw (chordal k v)).real A ≤ C*p^δ

/-- 10.6. A coupling with a *fresh* sample given the stopped data.
The estimate concerns failure jointly with completion, with no conditioning
of the fresh sample on the future of the original chord. -/
theorem n10_6 (k : ℝ) (hk : ordinary k) (l r : List ℝ) :
    ∃ ε C c δ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ 0 < δ ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    -2 < w.total .right →
      ReverseCost k (w.total .left) (w.total .right) ε C δ ∧
      ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R →
        FreshComparison k w b R ε (C*R^(-c)) := by
  sorry

end IGBlueprint
