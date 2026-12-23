import IGBlueprint.S62ReceiverData
import IGBlueprint.S36IncidentData
import IGBlueprint.Lib.N28_2FinRule
import IGBlueprint.Lib.N62_4GraphReference

/-!
# Node 62.8: the steps

The receiver may be chosen after the sample, so all almost sure facts are put on one Borel set of samples
(`Carrier`), and everything about the chart is deterministic after that.

* `RigidStep`: on one full Borel set of (word, path, field) the path is a function of the field in a way which can be
  compared through every real conformal germ (`Rigid`), and the field has its boundary heights (`Reads`).
* `StageStep`: the held stage: its restarts at landings lie in that set, its field has the boundary heights, its path has
  the flow line heights on both sides (`Banked`), it traces no real interval, and it misses a wall of weight at least `avoid k`.
* `PairStep`: at a contact of two rays of one field both are followed by rays for which the contact is fresh; these have
  the flow line heights, the local rule, and the boundary graph of node 36.1.
* `TestStep`: the set of `RigidStep` gives a test for node 36.1.
* `HeightStep`: deterministic. In the picture of a contact (`Picture`) the height difference of the two rays is the one of the
  weight at the wall. This replaces the use of 59.1 in the text.
* `MergeStep`: deterministic. The boundary graph of 36.1 and the restarted stage are compared in one half disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_4

abbrev Sample := Word × (Curve × HField)

/-- The field has the boundary heights of the word, read by all bounded families of tests at once. -/
def Reads (k : ℝ) (w : Word) (g : HField) : Prop :=
  ∀ s J q, OpenReading w s J q → boundaryValue g J (s.sign * lam k * (1 + q))

/-- A Borel set which has full measure for every ready word. -/
def Carrier (k : ℝ) (S : Set Sample) : Prop :=
  MeasurableSet S ∧ (∀ p ∈ S, p.1.ready) ∧ ∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, (w, z) ∈ S

/-- Any two samples with the same weights at the root, whose fields agree through a real conformal germ `G` at the
root, have paths which agree through `G` up to every radius `r < R`. -/
def Rigid (k : ℝ) (S : Set Sample) : Prop :=
  ∀ (w₁ w₂ : Word) (c₁ c₂ : Curve) (g₁ g₂ : HField), (w₁, (c₁, g₁)) ∈ S → (w₂, (c₂, g₂)) ∈ S →
    openingWord w₁ = openingWord w₂ →
    ∀ (G ϑ : ℂ → ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ G (ball 0 R) → InjOn G (ball 0 R) → G 0 = 0 →
      MapsTo G (halfDisk R) H → DifferentiableOn ℂ ϑ (ball 0 R) →
      (∀ z ∈ ball (0 : ℂ) R, Complex.exp (ϑ z) = deriv G z) →
      (∀ x : ℝ, |x| < R → (G x).im = 0 ∧ (ϑ x).im = 0) →
      (∀ s, ∀ y ∈ w₁.sites s, |y| < R → y = 0) →
      (∀ s, ∀ y ∈ w₂.sites s, ∀ u : ℝ, |u| < R → y = (G u).re → y = 0) →
      restrictField (hCap R) g₁ = coordField (hCap R) G (fun z => (ϑ z).im) (chi k) g₂ →
      ∀ r ∈ Ioo 0 R, ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ ContinuousOn σ (Icc 0 t₁) ∧
        StrictMonoOn σ (Icc 0 t₁) ∧ MapsTo σ (Icc 0 t₁) (Ico 0 1) ∧
        (∀ u ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < R ∧ c₁.run u = pt z ∧ c₂.run (σ u) = pt (G z)) ∧
        ∃ z : ℂ, c₁.run t₁ = pt z ∧ r ≤ ‖z‖

/-- **Step 1.** -/
def RigidStep (k : ℝ) : Prop :=
  ∃ S : Set Sample, Carrier k S ∧ Rigid k S ∧ ∀ p ∈ S, Reads k p.1 p.2.2

/-- The half disc with its real points. -/
def base (r : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ < r}

/-- A conformal half disc on the side `σ` of the passage `c` at the time `τ`. The left side is seen with the
passage running to the right, the right side with the passage running to the left. -/
structure SideChart (c : Passage) (σ : Side) (τ r : ℝ) (Φ : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (α : ℂ → ℝ)
    (ρ : ℝ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn Φ (base r)
  inj : InjOn Φ (base r)
  diff : DifferentiableOn ℂ Φ (halfDisk r)
  pair : PairLift (base r) Φ L
  diag : ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))
  at_ : ρ 0 = τ
  time : ContinuousOn ρ (Ioo (-r) r)
  mono : StrictMonoOn (fun x => σ.opp.sign * ρ x) (Ioo (-r) r)
  mem : ∀ x ∈ Ioo (-r) r, ρ x ∈ c.I ∧ Φ x = c.pos (ρ x)

/-- The height of a flow line on its side `σ`, read in a side chart. -/
def bankHeight (k : ℝ) (c : Passage) (σ : Side) (L : ℂ → ℂ → ℝ) (ρ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  σ.sign * lam k + c.offset +
    chi k * (c.arg (min (ρ x) (ρ y)) (max (ρ x) (ρ y)) - L x y - σ.select 0 π)

/-- Near the time `τ` the field has the flow line heights on both sides of `c`, in all side charts at once. -/
def Banked (k : ℝ) {U : Window} (h : Fld U) (c : Passage) (τ : ℝ) : Prop :=
  ∀ σ r Φ L α ρ, SideChart c σ τ r Φ L α ρ → MapsTo Φ (halfDisk r) (points U) →
    ∃ r' ∈ Ioc 0 r, ∀ x ∈ Ioo (-r') r', ∀ y ∈ Ioo (-r') r', x < y →
      boundaryValue (coordField (hCap r') Φ α (chi k) h) (Ioo (-r') r') (bankHeight k c σ L ρ x y)

/-- What is used of the sample of the held stage. -/
structure StageGood (k : ℝ) (S : Set Sample) (w : Word) (X : Stage) (g : HField) : Prop where
  ready : w.ready
  gen : X.generated
  simple : SimpleStage X
  life : 0 < X.life
  zero : X.W 0 = 0
  contW : Continuous X.W
  start : X.path.start = pt 0
  upper : X.path.trace ⊆ closure half
  finite : ∀ t ∈ Ico (0 : ℝ) 1, X.path.run t ≠ pole
  inj : InjOn X.path.run (Ico 0 1)
  leaves : ∀ s t : ℝ, 0 ≤ s → s < t → t < 1 → ∃ r ∈ Ioo s t, X.path.run r ∈ half
  reads : Reads k w g
  banked : ∀ r ∈ Ioo (0 : ℝ) 1, X.path.run r ∈ half → Banked k g (boundaryPassage k 0 X.path) r
  landing : ∀ s v t, X.landingEnd w s v t → (X.reword w t, (X.liftedFuture t, X.active k g t)) ∈ S
  misses : ∀ s J q, OpenReading w s J q → avoid k ≤ q → ∀ t ∈ Ioo (0 : ℝ) 1, X.path.run t ∉ realPt '' J

/-- **Step 2.** The set is Borel in the word and the sample, so it can be used in the conditional law. -/
def StageStep (k : ℝ) : Prop :=
  ∀ S : Set Sample, Carrier k S → ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    (∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) ∧
    ∀ p ∈ E, StageGood k S p.1 p.2.1 p.2.2

/-- **Step 3.** Two rays of one field at a contact without a common incoming arc. -/
def PairStep (k : ℝ) : Prop :=
  ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray), SameField B k P z θ h γ → ∀ T : GraphTest, usualGraph k T →
    ∀ᵐ x ∂P, ∀ i j,
      let a := Passage.ray B.U (z i) (γ x i) k (θ i)
      let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      IsPath a ∧ IsPath b ∧ ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → ¬ a.sameIn b s t →
        ∃ (A C : Passage) (s' t' : ℝ) (O : Window), O ≤ B.U ∧ a.pos s ∈ points O ∧
          Twin a A s s' ∧ Twin b C t t' ∧ A.freshAt C s' t' ∧ A.rule C k s' t' ∧
          Banked k (h x) A s' ∧ (∀ᶠ r in 𝓝 t', Banked k (h x) C r) ∧
          ∀ e, A.onSide C s' t' e → atOpenBank k T (restrictField O (h x)) A C s' t' e

/-- The local pairs of the samples in `S`. -/
def testOf (S : Set Sample) : GraphTest := fun w =>
  {y | ∃ c g, (w, (c, g)) ∈ S ∧ y = (c.through (outerCircle 1), restrictField (hCap 2) g)}

/-- **Step 4.** -/
def TestStep (k : ℝ) : Prop := ∀ S : Set Sample, Carrier k S → usualGraph k (testOf S)

/-- On `[s, t]` the receiver carries the curve `c` onto the passage `C`, read at the time `σ`. -/
structure Carried (d : Receiver) (c : Curve) (C : Passage) (s t : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc s t)
  mono : StrictMonoOn σ (Icc s t)
  mem : ∀ r ∈ Icc s t, c.run r ∈ d.rim ∧ σ r ∈ C.I ∧ d.F (c.run r) = pt (C.pos (σ r))

/-- The picture at one contact: the receiver `d` carries the real point `x₀`, the visit of the stage at the time `t`, to the
visit `s'` of the wall `A` and the visit `t'` of `C`, and it carries an incoming arc of the stage to `C`. -/
structure Picture (k θ : ℝ) {U : Window} (h : Fld U) (w : Word) (X : Stage) (g : HField) (d : Receiver)
    (q : ℝ) (A C : Passage) (t x₀ s' t' : ℝ) : Prop where
  pos : 0 < d.radius
  read : OpenReading w d.s d.base q
  cont : ContinuousOn d.F d.rim
  inj : InjOn d.F d.rim
  diff : DifferentiableOn ℂ (localCoord d.F) (points d.cap)
  lift : Lift (points d.cap) (localCoord d.F) d.arg
  maps : MapsTo d.F d.rim (onSphere U)
  field : restrictField d.cap g = coordField d.cap (localCoord d.F) d.arg (chi k) (shift h (θ * chi k))
  time : t ∈ Ioo (0 : ℝ) 1
  base : x₀ ∈ d.base
  at_ : X.path.run t = realPt x₀
  wall : ∃ ε > 0, ∃ ρ : ℝ → ℝ, ρ x₀ = s' ∧ Icc (x₀ - ε) (x₀ + ε) ⊆ d.base ∧
    ContinuousOn ρ (Icc (x₀ - ε) (x₀ + ε)) ∧
    StrictMonoOn (fun x => d.s.sign * ρ x) (Icc (x₀ - ε) (x₀ + ε)) ∧
    ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), ρ x ∈ A.I ∧ d.F (realPt x) = pt (A.pos (ρ x))
  incoming : ∃ s ∈ Ico 0 t, ∃ σ, σ t = t' ∧ Carried d X.path C s t σ
  pathA : IsPath A
  pathC : IsPath C
  offset : C.offset = -(θ * chi k)
  fresh : A.freshAt C s' t'

/-- **Step 5.** The stage arrives on the side `d.s.opp` of the wall with the height of the weight `q`. -/
def HeightStep (k : ℝ) : Prop :=
  ∀ {U : Window} (S : Set Sample) (θ q t x₀ s' t' : ℝ) (h : Fld U) (w : Word) (X : Stage) (g : HField)
    (d : Receiver) (A C : Passage), StageGood k S w X g → Picture k θ h w X g d q A C t x₀ s' t' →
    A.rule C k s' t' → Banked k h A s' → (∀ᶠ r in 𝓝 t', Banked k h C r) →
    ∃ D, A.signed C k s' t' d.s.opp D ∧ d.s.opp.sign * D = lam k * (q + 2)

/-- **Step 6.** The boundary graph at the contact is the restarted stage. -/
def MergeStep (k : ℝ) : Prop :=
  ∀ {U O : Window} (S : Set Sample) (θ q t x₀ s' t' : ℝ) (h : Fld U) (w : Word) (X : Stage) (g : HField)
    (d : Receiver) (A C : Passage), Rigid k S → (∀ p ∈ S, Reads k p.1 p.2.2) → StageGood k S w X g →
    Picture k θ h w X g d q A C t x₀ s' t' → -2 < q → O ≤ U → A.pos s' ∈ points O →
    (∀ V ≤ O, A.clearSide s' d.s.opp V → ∃ R : RecordCap, R.incident V A C s' t' d.s.opp ∧
      (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q)) →
    ∃ r ∈ Ioo t 1, ∃ σ, σ t = t' ∧ Carried d X.path C t r σ

end IGBlueprint.Lib.N62_8Fin
