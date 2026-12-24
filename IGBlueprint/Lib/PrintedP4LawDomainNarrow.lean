import IGBlueprint.Lib.PrintedP4LawDomain

/-!
# IG IV, Theorem 1.8 in a simply connected domain, from the narrow half-plane statement

`CommutationDomainNarrow` is `CommutationDomain` with the one condition `BoundaryNarrow x φ`, and
`commutation_domain_narrow` derives it from `CommutationHalfPlaneNarrow`.

What the condition means for a domain. It is read in the chart `c`. The `x i` are the points of the real line which
`c.f` sends to the starts on the boundary of `D`, and the `φ i` are the angles of the flow lines of the field
`c.pull k h₀` on the upper half plane. For two starts the angle at the right one minus the angle at the left one is
less than π. Right and left are the order on the real line, that is, the order along the boundary of `D` cut at the
image of `∞`. So the condition, like the angles and the order, depends on the chart; nothing is claimed here about
two charts which send `∞` to different boundary points. With at most one boundary start the condition is empty.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV.Domain

/-- `CommutationDomain` with `BoundaryNarrow`, read in the chart. -/
def CommutationDomainNarrow : Prop :=
  ∀ (c : Chart), c.good → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h₀ : Ω → Fld c.D), flowing k → b.valid →
    Measurable h₀ → HasLawOn P h₀ (gffLaw c.D (c.mean k b)) →
    let h : Ω → HField := fun ω => c.pull k (h₀ ω)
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
    ∃ M : Ω → Fld c.D,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (c.f '' rest ω)) ∧
      GreenGiven P (readSigma P record) h₀ M (fun ω => c.f '' rest ω) ∧
      ∀ᵐ ω ∂P,
        -- flow line boundary values on every piece, and the given ones on the real line
        (∀ j i, ξ j = .inr i →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ u ∈ A.I, u < ρ j ω → BankedIn k (c.pull k (M ω)) A (rest ω) u) ∧
        (∀ j i, ξ j = .inl i →
          let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
          ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
            BankedIn k (c.pull k (M ω)) B (rest ω) u) ∧
        (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen j ω) → y ∉ b.changes →
          Tendsto (hvalue (c.pull k (M ω))) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) ∧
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

/-- **Theorem 1.8 in the domain, narrow gaps**, follows from the half-plane statement for narrow gaps. -/
theorem commutation_domain_narrow (hH : CommutationHalfPlaneNarrow) : CommutationDomainNarrow := by
  intro c hc Ω _ P _ k b h₀ hk hb hm hlaw h p q x φ z θ η ζ γ hη hγ hind hnar N ξ σ ρ hσ hζ hmono
    rec₁ before hs1 hs2 zs C hzs hC record seen rest others
  obtain ⟨hlaw', hh⟩ := chart_field c hc k b hb P h₀ hm hlaw
  obtain ⟨hrec, M, hharm, hgreen, hbank⟩ := hH Ω P k b h hk hb hh hlaw' p q x φ z θ η ζ γ hη hγ
    hind hnar N ξ σ ρ hσ hζ hmono hs1 hs2 zs C hzs hC
  have hopen : ∀ ω, IsOpen (rest ω) := by
    intro ω
    have hcl : ∀ j, IsClosed (seen j ω) := by
      intro j
      show IsClosed (Sum.elim (fun i => lineSeen (η i) (σ j) ω)
        (fun i => raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j))
      cases ξ j with
      | inl i => exact isClosed_closure
      | inr i => exact isClosed_closure
    exact hWin.isOpen.sdiff (isClosed_iUnion_of_finite hcl)
  have hsub : ∀ ω, rest ω ⊆ points hWin := fun ω => sdiff_subset
  refine ⟨hrec, fun ω => moved c k (M ω), ?_, green_moved hc k hopen hsub hgreen, ?_⟩
  · filter_upwards [hharm] with ω hω
    exact harmonic_moved hc k (hopen ω) (hsub ω) hω
  · filter_upwards [hbank] with ω hω
    simp only [pull_moved hc]
    exact hω

end IGBlueprint.PrintedIV.Domain
