import IGBlueprint.StripChain
import IGBlueprint.S10Cross

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! The local test sees two middles and the two intervening shields. 
The other test uses the actual list of launch histories and pieces. -/

structure BandTests where
  middle : Set Curve
  edge : Side → Set Curve
  accept : Set Visible
  margin : ℝ
  outer : ℝ
  view : ℝ

namespace BandTests

def regular (T : BandTests) (b L : ℝ) {n : ℕ} (a : Fin n → ℝ) (v : Visible) : Prop :=
  v.separated (b*L) T.margin ∧
  subarcIn T.middle (b*L) T.margin v.1 ∧ subarcIn T.middle (b*L) T.margin v.2.2 ∧
  subarcIn (T.edge .left) (b*L) T.margin v.2.1.1 ∧
  subarcIn (T.edge .right) (b*L) T.margin v.2.1.2 ∧
  ∀ i, ∀ c ∈ ({v.1,v.2.1.1,v.2.1.2,v.2.2} : Set Curve), noReturn (a i) (L/10) c

def family (T : BandTests) (K : Set Curve) : Prop :=
  compactCurves K ∧ ∀ c ∈ K, c.Simple ∧ c.trace ⊆ closure half ∩ band 0 T.outer

def valid (T : BandTests) (p : Profile) (e : End) (b L : ℝ) {n : ℕ} (a : Fin n → ℝ) :=
  0 < T.margin ∧ b*L < T.outer ∧ T.outer < T.view ∧
  T.family T.middle ∧ (∀ c ∈ T.middle, c.trace ⊆ half) ∧
  (∀ s, T.family (T.edge s) ∧ ∀ c ∈ T.edge s, WallShape p e s c) ∧
  MeasurableSet T.accept ∧ (∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) ∧
  ∀ v : Visible, (∀ c ∈ ({v.1,v.2.1.1,v.2.1.2,v.2.2} : Set Curve), halfChord c) →
    v.localView 0 T.view ∈ T.accept → T.regular b L a v

def shown (T : BandTests) (p : Profile) (k : ℝ) (e : End) (L D : ℝ) (s : Site) (X : Chain) :=
  (X.visible p k s.1).localView (e.sign * (D+s.2*L)) T.view ∈ T.accept

/-- Enforce the single stage even halfway back towards the fixed part. -/
def missing (p : Profile) (k : ℝ) (e : End) (L D : ℝ) (s : Site) (X : Chain) : Prop :=
  ¬ X.hidden p k s.1 e ((D+s.2*L)/2)

def bad (T : BandTests) (p : Profile) (k : ℝ) (e : End) (L D : ℝ) (s : Site) (X : Chain) :=
  ¬ T.shown p k e L D s X ∨ missing p k e L D s X

def works (T : BandTests) (p : Profile) (k : ℝ) (e : End) (L q : ℝ) : Prop :=
  ∃ C c D₀ : ℝ, 0 < C ∧ 0 < c ∧ 2*T.view < D₀ ∧
  ∀ D : ℝ, D₀ ≤ D → ∀ P, StripChain p k P →
    Sparse P q (T.bad p k e L D) ∧
    ∀ i : Site, NullMeasurableSet {X | T.bad p k e L D i X} P ∧
      P.real {X | missing p k e L D i X} ≤ C * Real.exp (-c*(D+i.2*L))

end BandTests

/-- 10.9. Uniform in the starting level and the invariant law. The list
can in particular be a fixed list of multiples of the spacing. -/
theorem n10_9 (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k)
    (e : End) (b q : ℝ) (hb : 0 < b) (hq : 0 < q) (n : ℕ) (B : ℝ) (hB : 0 < B) :
    ∃ L₀ R : ℝ, 0 < L₀ ∧ 0 < R ∧ ∀ L : ℝ, L₀ ≤ L → ∀ a : Fin n → ℝ,
      (∀ i, |a i| ≤ B*L) → ∃ T : BandTests, T.view ≤ R*L ∧
        T.valid p e b L a ∧ T.works p k e L q := by
  sorry

end IGBlueprint
