import IGBlueprint.Lib.PrintedP4Commutation
import IGBlueprint.Lib.PrintedP4FullDefs

/-! IG IV Theorem 1.8 in the upper half plane, full form, version 3 (the names keep the 2). Statement only.

The ray time of an interior stop `ρ j` takes values in the extended reals: these are the print's stops
in `[0, ∞]`, since ray time is the logarithm of a clock and is negative near the start. `⊤` means the
whole line; `⊥` is the print's time 0, nothing of the line is drawn. Either may happen on a part of the
space only. Whether `ρ j = ⊥` is known to the earlier pieces alone, as it is for a stopping time.
An interior line ends at its first hit of the boundary: that is the definition in the print (Theorem
1.1, IV l.486, "stopped when it first hits the boundary").

`CommutationHalfPlaneFull2For` repeats the clauses of `CommutationHalfPlane` and adds:

1. **Whole interior lines**: where `ρ j ω = ⊤` the record is the lifted logarithm at all live
   rational times and the trace is that of the whole line.
2. An interior line of which **nothing is drawn** (no stop, or all its stops `⊥`): if its start is off the given traces, it starts as the graph of
   the field in small travel disks, and up to its first contact with the given traces it is joined by
   flow lines from the dense points that run inside the complement. (A boundary line with no stop is
   covered by adding the stop `σ = 0`.)
3. The mean is a function of the record: each number `M ω χ` is a.s. a measurable function of it.
4. The **mixture**: given the positions alone (not the lifted logarithms), the mean takes countably
   many values, indexed by integers, and the conditional law of the field is the mixture of the
   Gaussian laws with these means.

Not said, as before: an equality of two curves up to the first contact. A whole line is not assumed to
leave every compact set, as `SurveyRun.escapes` does for interior starts in a domain. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

/-- Theorem 1.8 in the upper half plane with full interior lines, unstopped interior lines and the
mixture given the positions; interior stops in `(-∞, ∞]`. `Gap` is a condition on the boundary lines. -/
def CommutationHalfPlaneFull2For (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
    Gap p x φ →
  ∀ (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (ρ j ω, if ρ j ω = ⊤ then rayWhole (z i) (γ i) k (θ i) ω
          else if ρ j ω = ⊥ then 0
          else rayPast (z i) (γ i) k (θ i) (ρ j ω).toReal ω)) (ξ j)
    let before : (j : Fin N) → Ω → {l : Fin N // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- whether nothing of an interior line is drawn is known to the earlier pieces
    (∀ j i, ξ j = .inr i → Known P (observed (before j)) {ω | ρ j ω = ⊥}) →
    -- each stop is a stopping time of its line together with the earlier pieces
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ (t : EReal)}) →
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    -- the positions alone
    let geo := fun ω j => Sum.map id (Prod.map id (fun f q => Complex.exp (f q))) (rec₁ j ω)
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => if ρ j ω = ⊤ then rayAll (z i) (γ i) k (θ i) ω
          else if ρ j ω = ⊥ then ∅
          else raySeen (z i) (γ i) k (θ i) (fun ω => (ρ j ω).toReal) ω) (ξ j)
    let all : Ω → Set ℂ := fun ω => ⋃ j, seen j ω
    let rest : Ω → Set ℂ := fun ω => H \ all ω
    let others : Fin N → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    AEMeasurable record P ∧
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P record) h M rest ∧
      -- the mean is a function of the record
      (∀ χ : HTest, ∃ F : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) → ℝ,
        Measurable F ∧ ∀ᵐ ω ∂P, M ω χ = F (record ω)) ∧
      (∀ᵐ ω ∂P,
        (∀ j i, ξ j = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, (u : EReal) < ρ j ω → BankedIn k (M ω) A (rest ω) u) ∧
        (∀ j i, ξ j = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
            BankedIn k (M ω) B (rest ω) u) ∧
        (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen j ω) → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) ∧
        (∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ s : ℝ, ρ j ω = (s : EReal) → s ∈ A.I → A.pos s ∉ others j ω →
            tipGerm (z i) (γ i ω) k (θ i) (h ω) (others j ω) (rest ω) s ∧
            ∀ t, s < t → (∀ v ∈ Ioc s t, v ∈ A.I ∧ A.pos v ∉ others j ω) →
              ∃ n a c, s < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
                (∀ v ∈ Icc a c, A.pos v ∉ others j ω) ∧
                joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i)) (rest ω)
                  (A.piece a c)) ∧
        (∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → l ≤ j) →
          ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
            (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ others j ω) →
            ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
              (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ others j ω) ∧
              joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (φ i)) (rest ω)
                (linePiece (η i ω) a c)) ∧
        -- an interior line of which nothing is drawn, from its start up to its first contact
        (∀ i : Fin q, (∀ j, ξ j = .inr i → ρ j ω = ⊥) → z i ∉ all ω →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          let pr : Seed := .flow k 0 0
          (∀ᶠ m : ℕ in atTop,
            let D : TravelDisk := ⟨z i, (1/2 : ℝ)^m⟩
            let g := moveField (around D.collar (z i)) (z i) (θ i * pr.σ) (h ω)
            let c := D.graph pr.q (z i) (reduceField (Seed.flow pr.q 0 0).r g)
            insideCompactly D.outer hWin ∧ Disjoint (points D.outer) (all ω) ∧
              ∃ t, Ray.live (around hWin (z i)) (γ i ω) t ∧
                Ray.front hWin (z i) (γ i ω) t = c.map (translate (z i))) ∧
          ∀ t ∈ A.I, (∀ v ∈ A.I, v ≤ t → A.pos v ∉ all ω) →
            ∃ n a c, a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧ (∀ v ∈ Icc a c, A.pos v ∉ all ω) ∧
              joinedBy (Passage.ray hWin (zs n) (C (.inr i) n ω) k (θ i)) (rest ω)
                (A.piece a c))) ∧
      -- given the positions alone, the law is a mixture over the integers
      ∃ (J : Ω → (Fin N → ℤ))
        (K : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) → Measure (Fin N → ℤ))
        (Mv : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (EReal × (ℚ → ℂ))) × (Fin N → ℤ) → HField),
        Given P geo J K ∧ Measurable Mv ∧ (∀ᵐ ω ∂P, M ω = Mv (geo ω, J ω)) ∧
        ∀ ψ : HTest, condExp (readSigma P geo) P (fun ω => cis (h ω ψ)) =ᵐ[P]
          fun ω => ∑' a : Fin N → ℤ,
            ((K (geo ω) {a}).toReal : ℂ) *
              charGaussian (Mv (geo ω, a) ψ) (greenCov (rest ω) ψ ψ)

/-- All boundary lines. A definition without claim: only the narrow form below is to be proved. -/
def CommutationHalfPlaneFull2 : Prop := CommutationHalfPlaneFull2For fun _ _ _ => True

/-- Boundary lines with gaps below π, the case which is assembled. -/
def CommutationHalfPlaneFull2Narrow : Prop := CommutationHalfPlaneFull2For fun _ x φ => BoundaryNarrow x φ

end IGBlueprint.PrintedIV
