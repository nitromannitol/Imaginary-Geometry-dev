import IGBlueprint.Lib.PrintedP4Commutation

/-! IG IV Theorem 1.8 in the upper half plane: what `CommutationHalfPlane` (P4-18-whole) does not
say. Statement only. The words `lineSeen`, `raySeen`, `tipGerm`, `joinedBy`, `linePiece`, `BankedIn`,
`linePast`, `rayPast`, `BoundaryNarrow`, `CommutationHalfPlane` and `CommutationHalfPlaneNarrow` are
those of the library.

`CommutationHalfPlaneFullFor` repeats the clauses of `CommutationHalfPlane` and adds:

1. A stop may be **full** (`w j = true`): the whole interior line is given. Its record is the lifted
   logarithm at all live rational times and its trace is that of the whole line. No stopping time is
   asked of it. Later stops of the same line are full too. (A whole boundary line needs no label: it
   is the stop `σ = ζ`.)
2. An interior line with **no stop**: if its start is off the given traces, it starts as the graph of
   the field in small travel disks, and up to its first contact with the given traces it is joined by
   flow lines from the dense points that run inside the complement. (A boundary line with no stop is
   covered by adding the stop `σ = 0`.)
3. The **mixture**: given the positions alone (not the lifted logarithms), the mean takes countably
   many values, indexed by integers, and the conditional law of the field is the mixture of the
   Gaussian laws with these means.

Not said, as before: an equality of two curves up to the first contact. A full line is not assumed to
leave every compact set, as `SurveyRun.escapes` does for interior starts in a domain. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

/-- The whole interior line: its lifted logarithm at all live rational times. -/
def rayWhole {Ω : Type} (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω) : ℚ → ℂ := fun q =>
  if (q : ℝ) ∈ (Passage.ray hWin z (γ ω) k θ).I
  then Ray.logPath (around hWin z) (γ ω) q else 0

/-- The closed trace of the whole interior line. -/
def rayAll {Ω : Type} (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω) : Set ℂ :=
  let A := Passage.ray hWin z (γ ω) k θ
  closure (A.pos '' A.I)

/-- Theorem 1.8 in the upper half plane with full interior lines, unstopped interior lines and the
mixture given the positions. `Gap` is a condition on the boundary lines. -/
def CommutationHalfPlaneFullFor (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
    IndependentOver P h (fun ω i => γ i ω) →
    Gap p x φ →
  ∀ (N : ℕ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (w : Fin N → Bool),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    -- only interior lines are labelled full, and a full line stays full
    (∀ j i, ξ j = .inl i → w j = false) →
    (∀ j l, j < l → ξ j = ξ l → w j = true → w l = true) →
    (∀ j l, j < l → ξ j = ξ l → w l = false → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
    let rec₁ : Fin N → Ω → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun j ω =>
      Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
        (fun i => .inr (if w j then (0, rayWhole (z i) (γ i) k (θ i) ω)
          else (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω))) (ξ j)
    let before : (j : Fin N) → Ω → {l : Fin N // l < j} →
        (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) := fun _ ω l => rec₁ l.1 ω
    -- each stop which is not full is a stopping time of its line together with the earlier pieces
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (before j ω, linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → w j = false → ∀ t : ℝ, Known P
      (observed (fun ω => (before j ω, rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  ∀ (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray), denseList hWin zs →
    (∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) →
    let record := fun ω j => rec₁ j ω
    -- the positions alone
    let geo := fun ω j => Sum.map id (Prod.map id (fun f q => Complex.exp (f q))) (rec₁ j ω)
    let seen : Fin N → Ω → Set ℂ := fun j ω =>
      Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => if w j then rayAll (z i) (γ i) k (θ i) ω
          else raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)
    let all : Ω → Set ℂ := fun ω => ⋃ j, seen j ω
    let rest : Ω → Set ℂ := fun ω => H \ all ω
    let others : Fin N → Ω → Set ℂ := fun j ω => ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
    AEMeasurable record P ∧
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P record) h M rest ∧
      (∀ᵐ ω ∂P,
        (∀ j i, ξ j = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, (w j = false → u < ρ j ω) → BankedIn k (M ω) A (rest ω) u) ∧
        (∀ j i, ξ j = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
            BankedIn k (M ω) B (rest ω) u) ∧
        (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen j ω) → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) ∧
        (∀ j i, ξ j = .inr i → w j = false → (∀ l, ξ l = ξ j → l ≤ j) →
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
                (linePiece (η i ω) a c)) ∧
        -- an interior line with no stop, from its start up to its first contact
        (∀ i : Fin q, (∀ j, ξ j ≠ .inr i) → z i ∉ all ω →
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
        (K : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) → Measure (Fin N → ℤ))
        (Mv : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (Fin N → ℤ) → HField),
        Given P geo J K ∧ Measurable Mv ∧ (∀ᵐ ω ∂P, M ω = Mv (geo ω, J ω)) ∧
        ∀ ψ : HTest, condExp (readSigma P geo) P (fun ω => cis (h ω ψ)) =ᵐ[P]
          fun ω => ∑' a : Fin N → ℤ,
            ((K (geo ω) {a}).toReal : ℂ) *
              charGaussian (Mv (geo ω, a) ψ) (greenCov (rest ω) ψ ψ)

/-- All boundary lines. A definition without claim: only the narrow form below is to be proved. -/
def CommutationHalfPlaneFull : Prop := CommutationHalfPlaneFullFor fun _ _ _ => True

/-- Boundary lines with gaps below π, the case which is assembled. -/
def CommutationHalfPlaneFullNarrow : Prop := CommutationHalfPlaneFullFor fun _ x φ => BoundaryNarrow x φ

/-- With no stop labelled full, the statement contains `CommutationHalfPlane`. -/
theorem commutationHalfPlane_of_full : CommutationHalfPlaneFull → CommutationHalfPlane := by
  intro H' Ω _ P _ k b h hk hb hG hlaw p q x φ z θ η ζ γ hη hγ hind N ξ σ ρ hm hζ hmono
  intro rec₁ before hsl hsr zs C hz hC record seen rest others
  have key := H' Ω P k b h hk hb hG hlaw p q x φ z θ η ζ γ hη hγ hind trivial N ξ σ ρ
    (fun _ => false) hm hζ (fun _ _ _ => rfl) (fun _ _ _ _ h => h)
    (fun j l hjl he _ => hmono j l hjl he) hsl (fun j i hj _ t => hsr j i hj t) zs C hz hC
  obtain ⟨hae, M, h1, h2, h3, -⟩ := key
  refine ⟨hae, M, h1, h2, h3.mono fun ω H3 => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := H3
  exact ⟨fun j i hj u hu hlt => c1 j i hj u hu (fun _ => hlt), c2, c3,
    fun j i hj hlast => c4 j i hj rfl hlast, c5⟩

/-- The same for the narrow forms. -/
theorem commutationHalfPlaneNarrow_of_full :
    CommutationHalfPlaneFullNarrow → CommutationHalfPlaneNarrow := by
  intro H' Ω _ P _ k b h hk hb hG hlaw p q x φ z θ η ζ γ hη hγ hind hgap N ξ σ ρ hm hζ hmono
  intro rec₁ before hsl hsr zs C hz hC record seen rest others
  have key := H' Ω P k b h hk hb hG hlaw p q x φ z θ η ζ γ hη hγ hind hgap N ξ σ ρ
    (fun _ => false) hm hζ (fun _ _ _ => rfl) (fun _ _ _ _ h => h)
    (fun j l hjl he _ => hmono j l hjl he) hsl (fun j i hj _ t => hsr j i hj t) zs C hz hC
  obtain ⟨hae, M, h1, h2, h3, -⟩ := key
  refine ⟨hae, M, h1, h2, h3.mono fun ω H3 => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := H3
  exact ⟨fun j i hj u hu hlt => c1 j i hj u hu (fun _ => hlt), c2, c3,
    fun j i hj hlast => c4 j i hj rfl hlast, c5⟩

end IGBlueprint.PrintedIV
