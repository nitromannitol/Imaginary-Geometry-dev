import IGBlueprint.S42FirstData
import IGBlueprint.Lib.N40_1Fin
import IGBlueprint.Lib.N15_1Range

/-!
# Node 42.3: the steps

Of the frozen file only the definitions `fixedStart`, `firstExhaustion`, `extraStarts` are read, not the theorem. The input
42.2 is not used: the restart at a tip of one flow line of constant angle is a theorem of the first paper.

`root w ℓ f` is a state in its own half-plane: the word `w`, the last angle `ℓ`, the field `f` without the height of the last
angle. `Tips k A T c` are the tips after nonempty programs of constant times from `T` with angles in `A`, launched from `c`.
`Rng W` is the completed range of the counterflow with the driver `W` (first paper).

* `ChordStep`: the chord of the word is the counterflow of the outward field.
* `SchedStep`: a program of constant times is a schedule of the first paper.
* `ConeStep`: the light cone from a root in terms of tips (from `SchedStep`).
* `SlitStep`: the chord before it meets the first piece of angle `φ` is covered by the programs that go on from its tip.
* `SmallStep`: the first pieces are arbitrarily small.
* `AllStep`, `FirstStep`: from the dictionary to constant times and back, with the first angle fixed.
* `ExtraStep`: the extra programs of the first paper stay on the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib.N40_1Fin

/-! ### States and tips -/

/-- A state in its own half-plane. -/
def root (w : Word) (ℓ : ℝ) (f : HField) : SwitchState := ⟨⟨id, w, f, .const (pt 0), false⟩, ℓ, []⟩

/-- The boundary data of the field of `root w ℓ f`. -/
def dat (k : ℝ) (w : Word) (ℓ : ℝ) : Steps := (w.wallData k).withHeight (-ℓ * chi k)

/-- The field `f` has the boundary data `b`. -/
abbrev HasData {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → HField) (b : Steps) : Prop :=
  InteractingSLE.IsGFFWithBoundaryData P f b.value b.changes

/-- Tips after nonempty programs of constant times. -/
def Tips (k : ℝ) (A : Set ℝ) (T : Set ℝ≥0) (c : SwitchState) : Set Sph :=
  {z | ∃ l : List (ℝ × ℝ≥0), l ≠ [] ∧ (∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ T) ∧ Al k c (cs l) ∧ z = tip (c.run k (cs l))}

/-- Tips after programs of constant times with the first angle `φ`. -/
def Tips₁ (k : ℝ) (A : Set ℝ) (T : Set ℝ≥0) (φ : ℝ) (c : SwitchState) : Set Sph :=
  {z | ∃ (s : ℝ≥0) (l : List (ℝ × ℝ≥0)), (∀ i ∈ (φ, s) :: l, i.1 ∈ A ∧ i.2 ∈ T) ∧ Al k c (cs ((φ, s) :: l)) ∧
    z = tip (c.run k (cs ((φ, s) :: l)))}

/-- The positive rational times. -/
def ratT : Set ℝ≥0 := {t | 0 < t ∧ ∃ r : ℚ, (t : ℝ) = r}

/-- The completed range of a counterflow on the sphere. -/
def Rng (W : ℝ≥0 → ℝ) : Set Sph := pt '' InteractingSLE.counterflowCompletedRange W

/-- The chord of the statement. -/
def chord (K : ℝ) (w : Word) (h : HField) : Curve := (graphPath K w (signedIn (dual K) h)).map exchange

/-- The initial state of the statement. -/
def st (K : ℝ) (w : Word) (h : HField) : SwitchState := SwitchState.start (dual K) (w.outerSteps K) 0 h

/-! ### The steps -/

/-- **The chord is the counterflow of the outward field.** -/
def ChordStep : Prop := ∀ (K : ℝ) (w : Word), 4 < K → w.legal →
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField),
    HasData P h (w.outerSteps K) → ∃ (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      InteractingSLE.IsCenteredCounterflowDriver (dual K) P h W ζ ∧ (∀ᵐ x ∂P, ζ x = ⊤) ∧
      ∀ᵐ x ∂P, (chord K w (h x)).trace = insert pole (Rng fun t => W t x)

/-- The durations of a schedule. -/
def durs : ℝ≥0 → List (ℝ × ℝ≥0) → List (ℝ × ℝ≥0)
  | _, [] => []
  | s, (θ, t) :: l => (θ, t - s) :: durs t l

/-- The physical set of a schedule of the first paper. -/
def schedSet (k : ℝ) (b : Steps) (l : List (ℝ × ℝ≥0)) {Ω : Type} (E : History Ω) (x : Ω) : Set Sph :=
  pt '' InteractingSLE.ExplState.physSet k b.value b.changes (0, true, InteractingSLE.scheduleProgram 0 l)
    (fun n => E (0, true, InteractingSLE.scheduleProgram 0 l) n x)

/-- **A program of constant times is a schedule of the first paper.** The second half is for rational times. -/
def SchedStep : Prop := ∀ (k : ℝ) (w : Word) (ℓ : ℝ), flowing k → w.ordered →
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → HField)
    (E : History Ω), HasData P f (dat k w ℓ) → IGHistories k (dat k w ℓ) P f E →
    ∀ l : List (ℝ × ℝ≥0), l ≠ [] → (∀ i ∈ l, i.1 ∈ ordinaryAngles ∧ 0 < i.2) → l.Pairwise (fun p q => p.2 < q.2) →
      ∀ᵐ x ∂P, let c := root w ℓ (f x)
        (Al k c (cs (durs 0 l)) → tip (c.run k (cs (durs 0 l))) ∈ schedSet k (dat k w ℓ) l E x) ∧
        ((∀ i ∈ l, i.2 ∈ ratT) →
          schedSet k (dat k w ℓ) l E x ⊆ closure (insert (pt 0) (Tips k {θ | ∃ i ∈ l, i.1 = θ} ratT c)))

/-- **The light cone from a root in terms of tips.** The second part is for data without a forced arc to the right of `0`. -/
def ConeStep : Prop := ∀ (k : ℝ) (w : Word) (ℓ : ℝ), flowing k → w.ordered →
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → HField)
    (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞), HasData P f (dat k w ℓ) →
    InteractingSLE.IsCenteredCounterflowDriver k P f W ζ → (∀ᵐ x ∂P, ζ x = ⊤) →
    (∀ l : List (ℝ × ℝ≥0), l ≠ [] → (∀ i ∈ l, i.1 ∈ ordinaryAngles) →
      ∀ᵐ x ∂P, let c := root w ℓ (f x)
        Al k c (cs l) → tip (c.run k (cs l)) ∈ Rng fun t => W t x) ∧
    (InteractingSLE.lowerArcRoots k (dat k w ℓ).value (dat k w ℓ).changes = ∅ →
      ∀ A : Set ℝ, A.Countable → A ⊆ ordinaryAngles → ordinaryAngles ⊆ closure A →
        ∀ᵐ x ∂P, (Rng fun t => W t x) ⊆ closure (insert (pt 0) (Tips k A ratT (root w ℓ (f x)))))

/-- **The chord before it meets the first piece.** -/
def SlitStep : Prop := ∀ (K : ℝ) (w : Word) (A : Set ℝ) (φ : ℝ) (s : ℝ≥0), 4 < K → w.legal → A.Countable →
  A ⊆ ordinaryAngles → ordinaryAngles ⊆ closure A → φ ∈ A → s ∈ ratT →
    ∀ᵐ h ∂(w.outerSteps K).law, Al (dual K) (st K w h) (cs [(φ, s)]) → ∀ u ∈ Ico (0 : ℝ) 1,
      Disjoint ((chord K w h).run '' Icc 0 u) ((st K w h).run (dual K) (cs [(φ, s)])).past.trace →
        (chord K w h).run u ∈ closure (Tips₁ (dual K) A ratT φ (st K w h))

/-- **The first pieces are arbitrarily small.** -/
def SmallStep : Prop := ∀ (K : ℝ) (w : Word) (φ : ℝ), 4 < K → w.legal → φ ∈ ordinaryAngles →
  ((w.outerSteps K).word (dual K) 0 φ).ready →
    ∀ᵐ h ∂(w.outerSteps K).law, ∀ u ∈ Ico (0 : ℝ) 1, ∃ s ∈ ratT, Al (dual K) (st K w h) (cs [(φ, s)]) ∧
      Disjoint ((chord K w h).run '' Icc 0 u) ((st K w h).run (dual K) (cs [(φ, s)])).past.trace

/-- **The ranges of the dictionary are covered by tips after constant times.** -/
def AllStep : Prop := ∀ (k : ℝ) (b : Steps) (A : Set ℝ) (D : ChordDictionary), flowing k → b.valid → A.Countable →
  A ⊆ ordinaryAngles → D.valid A → ∃ T : Set ℝ≥0, T.Countable ∧
    ∀ᵐ h ∂b.law, ordinaryRanges (SwitchState.start k b 0 h) k (D.programs A) ⊆
      closure (insert (pt 0) (Tips k A T (SwitchState.start k b 0 h)))

/-- **Tips after constant times are covered by the dictionary, with the same first angle.** -/
def FirstStep : Prop := ∀ (k : ℝ) (b : Steps) (A : Set ℝ) (D : ChordDictionary) (φ : ℝ), flowing k → b.valid →
  A.Countable → A ⊆ ordinaryAngles → D.valid A → φ ∈ A →
  (∀ᵐ h ∂b.law, D.dense (SwitchState.start k b 0 h) k A) →
    ∀ᵐ h ∂b.law, Tips₁ k A ratT φ (SwitchState.start k b 0 h) ⊆
      ordinaryRanges (SwitchState.start k b 0 h) k (fixedStart D A φ)

/-- **The extra programs stay on the chord.** -/
def ExtraStep : Prop := ∀ (K : ℝ) (w : Word), 4 < K → w.legal →
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → HField) (E : History Ω), HasLawOn P h (w.outerSteps K).law → IGHistories (dual K) (w.outerSteps K) P h E →
    ∀ p : List InteractingSLE.Instr, InteractingSLE.IsBoundaryContinuedProgram p →
      ∀ᵐ x ∂P, pt '' InteractingSLE.ExplState.physSet (dual K) (w.outerSteps K).value (w.outerSteps K).changes (0, false, p)
        (fun n => E (0, false, p) n x) ⊆ (chord K w (h x)).trace

end IGBlueprint.Lib.N42_3Fin
