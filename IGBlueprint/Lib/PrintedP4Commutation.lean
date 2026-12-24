import IGBlueprint.Lib.PrintedP4UnionFree
import IGBlueprint.Lib.PrintedP4BankedIn
import IGBlueprint.Lib.PrintedIV1_8Tip
import IGBlueprint.S30Observation
import IGBlueprint.Capacity
import IGBlueprint.GateLines
import IGBlueprint.Arrivals

/-! IG IV Theorem 1.8 as one statement, for interior starts and for starts on the real line.
Statements only.

The assembly proves the interior case and reduces `CommutationHalfPlaneNarrow`: two boundary lines
with a gap of π or more are not covered. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

/-! Interior starts, in the plane or in a domain with harmonic boundary data: any finite list of
lines, any finite list of stops in an adapted order. -/

/-- Theorem 1.8 when every line starts inside the domain. The second conjunct says how a line
starts and how it goes on up to its first contact, also when other lines are drawn completely. -/
def CommutationInterior : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
    (r : SurveyRun d m Ω), r.legal P → r.escapes P →
    (∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧
      (d.b.U ≠ ⊤ → ∀ᵐ x ∂P.restrict r.positive, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ) (closure (Schedule.union d.b.U d.z (r.γ x) (r.s x))) →
        dirichletMember (r.complement x) (fun z => χ z * (hvalue (M x) z - d.b.m z)))) ∧
    (d.ordinary → r.resumes P) ∧
    (r.compact P → d.ordinary →
      ∀ᵐ x ∂P, ∀ i s, tipFree r x i s → (r.current x i s ∨ ∃ q : ℚ, s = q) →
        outgoingFree r x i s ∧
        ∀ t, s < t → (∀ v ∈ Icc s t, tipFree r x i v) → followsNear r x i s t)

/-! Starts on the real line and inside: the upper half plane, `p` lines from the real line and `q`
lines from inside. Stop `j` belongs to the line `ξ j`; `σ j` is its time if that line starts on the
real line (capacity time), `ρ j` if it starts inside (ray time). -/

/-- **The boundary lines have narrow gaps**: for every pair of starts on the real line, the angle of
the line from the right start minus the angle of the line from the left start is less than π. Equal
starts carry no condition. This is `NarrowGap` of the statement of Theorem 1.9 for every pair. -/
def BoundaryNarrow {p : ℕ} (x φ : Fin p → ℝ) : Prop :=
  ∀ i i' : Fin p, (x i' < x i → φ i < φ i' + Real.pi) ∧ (x i < x i' → φ i' < φ i + Real.pi)

/-- Theorem 1.8 in the upper half plane, with starts of both kinds. The record holds the lifted
logarithm of each interior line, which fixes the multiple of `2πχ`: given this record the field has
one Gaussian law. Given the paths alone it is a mixture over these multiples for an interior line
which has met neither the real line nor a boundary line; that mixture is not stated here. -/
def CommutationHalfPlane : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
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
    AEMeasurable record P ∧
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P record) h M rest ∧
      ∀ᵐ ω ∂P,
        -- flow line boundary values on every piece, and the given ones on the real line
        (∀ j i, ξ j = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, u < ρ j ω → BankedIn k (M ω) A (rest ω) u) ∧
        (∀ j i, ξ j = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
            BankedIn k (M ω) B (rest ω) u) ∧
        (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen j ω) → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) ∧
        -- continuation from the tip at the last stop of a line
        (∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ others j ω →
            tipGerm (z i) (γ i ω) k (θ i) (h ω) (others j ω) (rest ω) (ρ j ω) ∧
            ∀ t, ρ j ω < t → (∀ v ∈ Ioc (ρ j ω) t, v ∈ A.I ∧ A.pos v ∉ others j ω) →
              ∃ n a c, ρ j ω < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
                (∀ v ∈ Icc a c, A.pos v ∉ others j ω) ∧
                joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i)) (rest ω)
                  (A.piece a c)) ∧
        (∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → l ≤ j) →
          ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
            (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ others j ω) →
            ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
              (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ others j ω) ∧
              joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (φ i)) (rest ω)
                (linePiece (η i ω) a c))

/-- `CommutationHalfPlane` under `BoundaryNarrow`, which is no condition when there is at most one
boundary line. This is the form which is assembled: the gaps of π and more between two boundary
lines are not covered. -/
def CommutationHalfPlaneNarrow : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
    BoundaryNarrow x φ →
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
    AEMeasurable record P ∧
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P record) h M rest ∧
      ∀ᵐ ω ∂P,
        -- flow line boundary values on every piece, and the given ones on the real line
        (∀ j i, ξ j = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, u < ρ j ω → BankedIn k (M ω) A (rest ω) u) ∧
        (∀ j i, ξ j = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
            BankedIn k (M ω) B (rest ω) u) ∧
        (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen j ω) → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) ∧
        -- continuation from the tip at the last stop of a line
        (∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ others j ω →
            tipGerm (z i) (γ i ω) k (θ i) (h ω) (others j ω) (rest ω) (ρ j ω) ∧
            ∀ t, ρ j ω < t → (∀ v ∈ Ioc (ρ j ω) t, v ∈ A.I ∧ A.pos v ∉ others j ω) →
              ∃ n a c, ρ j ω < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
                (∀ v ∈ Icc a c, A.pos v ∉ others j ω) ∧
                joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i)) (rest ω)
                  (A.piece a c)) ∧
        (∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → l ≤ j) →
          ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
            (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ others j ω) →
            ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
              (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ others j ω) ∧
              joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (φ i)) (rest ω)
                (linePiece (η i ω) a c))

end IGBlueprint.PrintedIV
