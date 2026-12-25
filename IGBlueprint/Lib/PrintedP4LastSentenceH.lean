import IGBlueprint.Lib.PrintedP4Commutation
import IGBlueprint.Lib.PrintedP4LastSentence
import IGBlueprint.Lib.PrintedP4TipLine

/-! IG IV Theorem 1.8, last sentence, in the upper half plane, behind the quantifiers of
`CommutationHalfPlane`. `PrintedP4LastSentence` is the file of the path-by-path statements, of which
only `SameUpTo` is used here; `PrintedP4TipLine` is the statement of `UnionBdryTipGermFull`.
A flow line of the conditional field from the tip of a line starts as the germ at the tip (`tipGerm`
for a line from inside, `bdryTipGerm` for a line from the real line) and later is locally run by
helper rays. The hypotheses are those of `CommutationHalfPlane`, copied, with one added line
`Gap p x φ`. Statements only. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib

/-- A line from the real line as a passage, in capacity time. Only `I` and `pos` are used. -/
def linePassage (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : Passage :=
  { I := {v | 0 ≤ v ∧ (v.toNNReal : ℝ≥0∞) < ζ}, pos := fun v => η v.toNNReal,
    arg := fun _ _ => 0, offset := 0 }

/-- Around the time `v`, after the tip time `s`, the curve `B`, off `T`, is run by a helper ray which
joins it from `Z`. -/
def Goes (A : ℕ → Passage) (Z : Set ℂ) (B : Passage) (T : Set ℂ) (s v : ℝ) : Prop :=
  ∃ n a c, s < a ∧ a < v ∧ v < c ∧ Icc a c ⊆ B.I ∧ (∀ u ∈ Icc a c, B.pos u ∉ T) ∧
    joinedBy (A n) Z (B.piece a c)

/-! Lines from inside. -/

/-- `Y`, from the tip of the ray `γ` at time `s` up to time `t`, is a flow line of the conditional
field from that tip. -/
structure FromTipRay (k θ : ℝ) (z : ℂ) (h : HField) (A : ℕ → Passage) (T Z : Set ℂ) (γ Y : Ray)
    (s t : ℝ) : Prop where
  lt : s < t
  regular : IGBlueprint.Lib.N25_1Fin.Rg (.flow k 0 0) (around hWin z) Y
  past : ∀ v ≤ s, Ray.atClock (around hWin z) Y v = Ray.atClock (around hWin z) γ v
  free : ∀ v ∈ Icc s t, v ∈ (Passage.ray hWin z Y k θ).I ∧ (Passage.ray hWin z Y k θ).pos v ∉ T
  start : tipGerm z Y k θ h T Z s
  goes : ∀ v, s < v → v < t → Goes A Z (Passage.ray hWin z Y k θ) T s v

/-- The ray is such a flow line from its tip, and every such flow line is the same curve as the ray
up to the first contact of either. -/
def OnlyRay (k θ : ℝ) (z : ℂ) (h : HField) (A : ℕ → Passage) (T Z : Set ℂ) (γ : Ray) (s : ℝ) :
    Prop :=
  let B := Passage.ray hWin z γ k θ
  (∀ t, s < t → (∀ v ∈ Icc s t, v ∈ B.I ∧ B.pos v ∉ T) → FromTipRay k θ z h A T Z γ γ s t) ∧
  ∀ (Y : Ray) (t t₁ : ℝ), FromTipRay k θ z h A T Z γ Y s t → s < t₁ →
    (∀ v ∈ Icc s t₁, v ∈ B.I ∧ B.pos v ∉ T) →
    SameUpTo (fun u => B.piece s u) (fun u => (Passage.ray hWin z Y k θ).piece s u) s t₁ t

/-! Lines from the real line. -/

/-- `Y`, with driver `W'` and lifetime `ζ'`, from the tip of the line `η` (driver `W`) at capacity
time `s` up to time `t`, is a flow line of the conditional field from that tip. -/
structure FromTipLine (k x : ℝ) (h' : HField) (A : ℕ → Passage) (T Z : Set ℂ) (W W' : ℝ≥0 → ℝ)
    (η Y : ℝ≥0 → ℂ) (ζ' : ℝ≥0∞) (s t : ℝ≥0) : Prop where
  lt : s < t
  regular : Continuous W' ∧ W' 0 = 0 ∧ (bdryStage W' Y ζ' x).generated
  -- without this the germ speaks of a chosen value that nothing determines
  lifted : ∃ c : Curve, c.start = pt 0 ∧ c.trace ⊆ closure half ∧
    c.map ((bdryStage W' Y ζ' x).zipChart s) = (bdryStage W' Y ζ' x).future s
  past : (∀ u ≤ s, Y u = η u) ∧ ∀ u ≤ s, W' u = W u
  free : ∀ v ∈ Icc s t, (v : ℝ≥0∞) < ζ' ∧ Y v ∈ H ∧ Y v ∉ T
  start : bdryTipGerm k (bdryStage W' Y ζ' x) x h' (H \ T) s
  goes : ∀ v : ℝ, (s : ℝ) < v → v < t → Goes A Z (linePassage Y ζ') T s v

/-- The line is such a flow line from its tip, and every such flow line is the same curve as the
line up to the first contact of either. -/
def OnlyLine (k x : ℝ) (h' : HField) (A : ℕ → Passage) (T Z : Set ℂ) (W : ℝ≥0 → ℝ)
    (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (s : ℝ≥0) : Prop :=
  let free := fun t : ℝ≥0 => ∀ v ∈ Icc s t, (v : ℝ≥0∞) < ζ ∧ η v ∈ H ∧ η v ∉ T
  (∀ t, s < t → free t → FromTipLine k x h' A T Z W W η η ζ s t) ∧
  ∀ (W' : ℝ≥0 → ℝ) (Y : ℝ≥0 → ℂ) (ζ' : ℝ≥0∞) (t t₁ : ℝ≥0),
    FromTipLine k x h' A T Z W W' η Y ζ' s t → s < t₁ → free t₁ →
    SameUpTo (fun u => (linePassage η ζ).piece s u) (fun u => (linePassage Y ζ').piece s u)
      s t₁ t

/-- **The last sentence of Theorem 1.8 in H**, for the lines from the real line and from inside, at
the last stop of each, when the tip is in `H` and off the other lines. `Gap` restricts the angles of
the lines from the real line. The field `h'` and the driver `W` are those of
`UnionBdryTipGermFull`. -/
def LastSentenceHalfPlaneUnder (Gap : ∀ p : ℕ, (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
    Gap p x φ →
  ∀ (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j)
    let before : (j : Fin N) → Ω → {l : Fin N // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- each stop is a stopping time of its line together with the pieces already drawn
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  -- helpers: flow lines from a dense list of points, one family for each angle
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let rest : Ω → Set ℂ := fun ω => H \ ⋃ j, seen j ω
    let others : Fin N → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    (∀ᵐ ω ∂P, ∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
        let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
        ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ others j ω →
          OnlyRay k (θ i) (z i) (h ω) (fun n => Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i))
            (others j ω) (rest ω) (γ i ω) (ρ j ω)) ∧
    ∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → l ≤ j) →
      ∃ (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ),
        (∀ ω, InteractingSLE.IsTranslateAddConst (x i) (φ i * chi k) (h ω) (h' ω)) ∧
        (∀ᵐ ω ∂P, Continuous (W ω) ∧ W ω 0 = 0 ∧
          InteractingSLE.IsGeneratingTrace (W ω) (ζ i ω) (fun t => η i ω t - x i)) ∧
        ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) = σ j ω → (s : ℝ≥0∞) < ζ i ω → η i ω s ∈ H →
          η i ω s ∉ others j ω →
            OnlyLine k (x i) (h' ω) (fun n => Passage.ray hWin (zs n) (C (ξ j) n ω) k (φ i))
              (others j ω) (rest ω) (W ω) (η i ω) (ζ i ω) s

/-- With the angles free, as `CommutationHalfPlane`. -/
def LastSentenceHalfPlane : Prop := LastSentenceHalfPlaneUnder fun _ _ _ => True

/-- Under the narrow gaps of `CommutationHalfPlaneNarrow`, the form which is assembled. -/
def LastSentenceHalfPlaneNarrow : Prop :=
  LastSentenceHalfPlaneUnder fun _ x φ => BoundaryNarrow x φ

/-- A line passage has the pieces of the line. -/
theorem linePassage_piece (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (a c : ℝ≥0) :
    (linePassage η ζ).piece a c = linePiece η a c := rfl

/-! Added: lines without a stop, the continuation as a function of the pieces and the field, the
statement at the first contact, and flow line boundary values of the continuation. -/

/-! Interior lines without a stop: from every rational time before its first contact the line is the
one flow line from its tip. -/

/-- The last sentence for an interior line with no stop (`tᵢ = 0`). -/
def LinesWithoutStop (Gap : ∀ p : ℕ, (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
    Gap p x φ →
  ∀ (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j)
    let before : (j : Fin N) → Ω → {l : Fin N // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- each stop is a stopping time of its line together with the pieces already drawn
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  -- helpers: flow lines from a dense list of points, one family for each angle
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let rest : Ω → Set ℂ := fun ω => H \ ⋃ j, seen j ω
    let others : Fin N → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    ∀ᵐ ω ∂P, ∀ i : Fin q, (∀ j, ξ j ≠ .inr i) →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      let T : Set ℂ := ⋃ j, seen j ω
      (z i ∉ T → ∃ s : ℚ, ∀ v : ℝ, v ≤ s → v ∈ A.I ∧ A.pos v ∉ T) ∧
      ∀ s : ℚ, (∀ v : ℝ, v ≤ s → v ∈ A.I ∧ A.pos v ∉ T) →
        OnlyRay k (θ i) (z i) (h ω) (fun n => Passage.ray hWin (zs n) (C (.inr i) n ω) k (θ i))
          T (rest ω) (γ i ω) s

/-- **The continuation is a function of the pieces and the field in the rest.** -/
def ContinuationDeterminedH (Gap : ∀ p : ℕ, (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
    Gap p x φ →
  ∀ (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j)
    let before : (j : Fin N) → Ω → {l : Fin N // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- each stop is a stopping time of its line together with the pieces already drawn
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  -- helpers: flow lines from a dense list of points, one family for each angle
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let rest : Ω → Set ℂ := fun ω => H \ ⋃ j, seen j ω
    let others : Fin N → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    (∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
      ∀ u : ℚ, 0 < u → ∀ B : Set ℂ, MeasurableSet B →
        Known P (restSigma P record h rest)
          {ω | (∀ v ∈ Icc (ρ j ω) (ρ j ω + u),
              v ∈ (Passage.ray hWin (z i) (γ i ω) k (θ i)).I ∧
                (Passage.ray hWin (z i) (γ i ω) k (θ i)).pos v ∉ others j ω) ∧
            (Passage.ray hWin (z i) (γ i ω) k (θ i)).pos (ρ j ω + u) ∈ B}) ∧
    ∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → l ≤ j) →
      ∀ u : ℚ≥0, 0 < u → ∀ B : Set ℂ, MeasurableSet B →
        Known P (restSigma P record h rest)
          {ω | ∃ s : ℝ≥0, (s : ℝ≥0∞) = σ j ω ∧
            (∀ v ∈ Icc s (s + (u : ℝ≥0)), (v : ℝ≥0∞) < ζ i ω ∧ η i ω v ∈ H ∧ η i ω v ∉ others j ω) ∧
            η i ω (s + (u : ℝ≥0)) ∈ B}

/-! At the first contact. -/

/-- `B` is in `H` and off `T` from `s` until it reaches, at time `τ`, the point `w` of `T` or of the
boundary. -/
def Contacts (B : Passage) (T : Set ℂ) (s τ : ℝ) (w : ℂ) : Prop :=
  s < τ ∧ (∀ v ∈ Ico s τ, v ∈ B.I ∧ B.pos v ∈ H ∧ B.pos v ∉ T) ∧
    Tendsto B.pos (𝓝[<] τ) (𝓝 w) ∧ (w ∈ T ∨ w ∉ H)

/-- The two passages have the same initial pieces from `s` up to `τ` and `τ'`. -/
def SameToContact (B C : Passage) (s τ τ' : ℝ) : Prop :=
  (∀ u ∈ Ioo s τ, ∃ u' ∈ Ioo s τ', B.piece s u = C.piece s u') ∧
    ∀ u' ∈ Ioo s τ', ∃ u ∈ Ioo s τ, B.piece s u = C.piece s u'

/-- **Corollary at the first contact**, interior lines: a flow line from the tip up to its own first
contact makes contact at the same point, and is the same curve up to it. -/
def RayToContact : Prop :=
  ∀ (k θ : ℝ) (z : ℂ) (h : HField) (A : ℕ → Passage) (T Z : Set ℂ) (γ : Ray) (s : ℝ), flowing k →
    OnlyRay k θ z h A T Z γ s →
  ∀ (Y : Ray) (τ τ' : ℝ) (w w' : ℂ),
    Contacts (Passage.ray hWin z γ k θ) T s τ w → Contacts (Passage.ray hWin z Y k θ) T s τ' w' →
    (∀ t ∈ Ioo s τ', FromTipRay k θ z h A T Z γ Y s t) →
    w = w' ∧ SameToContact (Passage.ray hWin z γ k θ) (Passage.ray hWin z Y k θ) s τ τ'

/-- **Corollary at the first contact**, lines from the real line. -/
def LineToContact : Prop :=
  ∀ (k x : ℝ) (h' : HField) (A : ℕ → Passage) (T Z : Set ℂ) (W : ℝ≥0 → ℝ) (η : ℝ≥0 → ℂ)
    (ζ : ℝ≥0∞) (s : ℝ≥0), flowing k → OnlyLine k x h' A T Z W η ζ s →
  ∀ (W' : ℝ≥0 → ℝ) (Y : ℝ≥0 → ℂ) (ζ' : ℝ≥0∞) (τ τ' : ℝ) (w w' : ℂ),
    Contacts (linePassage η ζ) T s τ w → Contacts (linePassage Y ζ') T s τ' w' →
    (∀ t : ℝ≥0, s < t → (t : ℝ) < τ' → FromTipLine k x h' A T Z W W' η Y ζ' s t) →
    w = w' ∧ SameToContact (linePassage η ζ) (linePassage Y ζ') s τ τ'

/-- **Flow line boundary values of the continuation**: the commutation statement with one more
stop, the last one on the line which is continued. Given the pieces, the line up to the further stop
has flow line boundary values in the field `M`. -/
theorem continuation_values_halfPlane (hyp : CommutationHalfPlane) :
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
  ∀ (N : ℕ) (ξ : Fin (N + 1) → Fin p ⊕ Fin q) (σ : Fin (N + 1) → Ω → ℝ≥0∞) (ρ : Fin (N + 1) → Ω → ℝ),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin (N + 1) → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j)
    let before : (j : Fin (N + 1)) → Ω → {l : Fin (N + 1) // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- each stop is a stopping time of its line together with the pieces already drawn
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  -- helpers: flow lines from a dense list of points, one family for each angle
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    let seen : Fin (N + 1) → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let rest : Ω → Set ℂ := fun ω => H \ ⋃ j, seen j ω
    let others : Fin (N + 1) → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P record) h M rest ∧
      ∀ᵐ ω ∂P,
        (∀ i, ξ (Fin.last N) = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, u < ρ (Fin.last N) ω → BankedIn k (M ω) A (rest ω) u) ∧
        (∀ i, ξ (Fin.last N) = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ (Fin.last N) ω} →
            BankedIn k (M ω) B (rest ω) u) := by
  intro Ω _ P _ k b h hk hb hG hL p q x φ z θ η ζ γ hη hγ hI N ξ σ ρ hm hz ho rec₁ before hs1 hs2
    zs C hzs hC record seen rest others
  obtain ⟨-, M, h1, h2, h3⟩ := hyp Ω P k b h hk hb hG hL p q x φ z θ η ζ γ hη hγ hI (N + 1) ξ σ ρ
    hm hz ho hs1 hs2 zs C hzs hC
  exact ⟨M, h1, h2, h3.mono fun ω hω =>
    ⟨fun i hi => hω.1 (Fin.last N) i hi, fun i hi => hω.2.1 (Fin.last N) i hi⟩⟩

/-- The same from `CommutationHalfPlaneNarrow`, the form which is proved: at most one boundary line,
or gaps under π between boundary lines. -/
theorem continuation_values_halfPlane_narrow (hyp : CommutationHalfPlaneNarrow) :
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
    BoundaryNarrow x φ →
  ∀ (N : ℕ) (ξ : Fin (N + 1) → Fin p ⊕ Fin q) (σ : Fin (N + 1) → Ω → ℝ≥0∞) (ρ : Fin (N + 1) → Ω → ℝ),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin (N + 1) → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j)
    let before : (j : Fin (N + 1)) → Ω → {l : Fin (N + 1) // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- each stop is a stopping time of its line together with the pieces already drawn
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  -- helpers: flow lines from a dense list of points, one family for each angle
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    let seen : Fin (N + 1) → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let rest : Ω → Set ℂ := fun ω => H \ ⋃ j, seen j ω
    let others : Fin (N + 1) → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P record) h M rest ∧
      ∀ᵐ ω ∂P,
        (∀ i, ξ (Fin.last N) = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, u < ρ (Fin.last N) ω → BankedIn k (M ω) A (rest ω) u) ∧
        (∀ i, ξ (Fin.last N) = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ (Fin.last N) ω} →
            BankedIn k (M ω) B (rest ω) u) := by
  intro Ω _ P _ k b h hk hb hG hL p q x φ z θ η ζ γ hη hγ hI hn N ξ σ ρ hm hz ho rec₁ before hs1 hs2
    zs C hzs hC record seen rest others
  obtain ⟨-, M, h1, h2, h3⟩ := hyp Ω P k b h hk hb hG hL p q x φ z θ η ζ γ hη hγ hI hn (N + 1) ξ σ ρ
    hm hz ho hs1 hs2 zs C hzs hC
  exact ⟨M, h1, h2, h3.mono fun ω hω =>
    ⟨fun i hi => hω.1 (Fin.last N) i hi, fun i hi => hω.2.1 (Fin.last N) i hi⟩⟩

end IGBlueprint.PrintedIV
