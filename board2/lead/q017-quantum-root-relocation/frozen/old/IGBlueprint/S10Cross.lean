import IGBlueprint.S10Last

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- Joint failure at arbitrary distinct prescribed indices. -/
def Sparse {Ω ι : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (bad : ι → Ω → Prop) : Prop :=
  ∀ n : ℕ, ∀ j : Fin n → ι, Function.Injective j →
    P.real {ω | ∀ i, bad (j i) ω} ≤ p ^ n

def ClearSlit (f : SphereMap) (R : Region) : Prop :=
  JordanSubstrip f ∨
  ∃ (g : SphereMap) (a : Stage) (t : ℝ≥0), JordanSubstrip g ∧ SlitMap a t ∧
    ((EqOn f (g ∘ a.zipChart t) (closure half) ∧
       Disjoint ((a.segment t).map g).trace R) ∨
     (EqOn f (g ∘ exchange ∘ a.zipChart t ∘ exchange) (closure half) ∧
       Disjoint ((a.segment t).map (g ∘ exchange)).trace R))

structure LevelCut where
  h : ℝ
  arc : Curve

namespace LevelCut

def valid (C : LevelCut) (f : SphereMap) : Prop :=
  Crosscut half C.arc ∧ C.arc.start ∈ Side.left.physicalRay ∧
    C.arc.finish ∈ Side.right.physicalRay ∧ f '' C.arc.trace ⊆ atLevel C.h

def radius (C : LevelCut) (s : Side) := ‖value (s.select C.arc.start C.arc.finish)‖

def controlled (C : LevelCut) (f : SphereMap) (s : Side) (b : ℝ) : Prop :=
  ∀ x ∈ s.ray, ∀ ε : ℝ, 0 < ε →
    (|x| ≤ C.radius s → low (C.h+b+ε) (f (realPt x))) ∧
    (C.radius s ≤ |x| → high (C.h-b-ε) (f (realPt x)))

def straight (C : LevelCut) (f : SphereMap) (s : Side) (b : ℝ) : Prop :=
  C.controlled f s b ∧
  (bank f s ∩ band C.h b = s.physicalRay ∩ band C.h b) ∧
  ∀ x ∈ s.ray, f (realPt x) ∈ atLevel C.h → |x| = C.radius s

def horizontal (C : LevelCut) (f : SphereMap) (b : ℝ) : Prop :=
  (∃ s, C.straight f s b) ∨ (∀ s, C.controlled f s b)

def test (C : LevelCut) (f : SphereMap) (D₀ D : ℝ) (c : Curve) : Prop :=
  let t := c.firstTime C.arc.trace
  (∀ u ∈ Ico 0 t, low (C.h+D₀+D) (f (c.run u))) ∧
    (∀ u ∈ Ioc t 1, high (C.h-D₀-D) (f (c.run u)))

end LevelCut

/-- A route in the true continuation component in prime ends. The path
leaves from the last tip, has interior in the open survivor, and approaches
the target without revisiting the slit. -/
def FreeRoute (f : SphereMap) (c : Curve) (R : Region) : Prop :=
  ∃ U g d, IsComp (half \ c.trace) U ∧ ChordChart g U c.finish pole ∧
    IsChord half (pt 0) pole d ∧ d.openTrace ⊆ half ∧ (f ∘ g) '' d.trace ⊆ R

def LevelCut.routes (C : LevelCut) (f : SphereMap) (b : ℝ) (c : Curve) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    FreeRoute f (c.through C.arc.trace) {z | high (C.h-b-ε) z} ∧
    FreeRoute (f ∘ exchange) ((changeEnds c).through (exchange '' C.arc.trace))
      {z | low (C.h+b+ε) z}

def CrossingSetup (f : SphereMap) {n : ℕ} (V : Fin n → LevelCut) (b D : ℝ) :=
  ClearSlit f (⋃ i, band (V i).h (b+D)) ∧
  (∀ i, (V i).valid f) ∧
  ∀ i j, i < j → (V i).h + D ≤ (V j).h ∧ ∀ s, (V i).radius s < (V j).radius s

def singleLaw (k l r x y : ℝ) (rev : Bool) : Measure Curve :=
  let P := chordal k (.two l r x y)
  if rev then reverseLaw P else P

/-- 10.8. The two tail directions are included. Heights and the finite
index set are chosen after the required spacing. Horizontal cuts satisfying
the bank controls qualify with arbitrarily small additional margins. -/
theorem n10_8 (k l r ε : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (he : 0 < ε) (p : ℝ) (hp : 0 < p) :
    ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ D D₀ : ℝ, D₁ ≤ D → 0 ≤ D₀ →
    ∀ (x y : ℝ) (rev : Bool), (x = 0 ∧ y = 0) ∨ comparableGaps ε x y →
    ∀ (f : SphereMap) {n : ℕ} (V : Fin n → LevelCut), CrossingSetup f V D₀ D →
      let μ := singleLaw k l r x y rev
      ((∀ i, (V i).horizontal f D₀) → ∀ᵐ c ∂μ, ∀ i, (V i).routes f D₀ c) ∧
      ((∀ᵐ c ∂μ, ∀ i, (V i).routes f D₀ c) →
        Sparse μ p (fun i c => ¬ (V i).test f D₀ D c)) := by
  sorry

end IGBlueprint
