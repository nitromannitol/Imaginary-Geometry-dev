import IGBlueprint.Lib.PrintedP4Full2

/-! IG IV Theorem 1.8 in the upper half plane, stops in any order. A companion of version 3
(`PrintedP4Full2`), which is not changed and which follows from it (`full2For_of_anyOrder`).

The text of version 3 with these changes only.

1. The stops of one line are not asked to be in time order. Where version 3 takes the last piece of a line in the list,
   this takes a piece with the latest stop. All stops are in the given data, so the latest one decides what is drawn.
2. A clause added to the mixture: every mean which has positive weight has the flow line heights of the drawn
   pieces up to `2πχ n i` on the interior line `i`, with one integer `n i` for all pieces of that line, and has exactly
   the heights of the boundary lines and the data on the real line. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

/-- `BankedIn` with the number `d` added to all heights. -/
def BankedShift (k : ℝ) {U : Window} (h : Fld U) (c : Passage) (V : Set ℂ) (τ d : ℝ) : Prop :=
  ∀ σ r Φ L α ρ, SideChart c σ τ r Φ L α ρ → MapsTo Φ (halfDisk r) V →
    ∃ r' ∈ Ioc 0 r, ∀ x ∈ Ioo (-r') r', ∀ y ∈ Ioo (-r') r', x < y →
      boundaryValue (coordField (hCap r') Φ α (chi k) h) (Ioo (-r') r') (bankHeight k c σ L ρ x y + d)

/-- Version 3 with the stops of one line in any order and the integers of the mixture. -/
def CommutationHalfPlaneAnyOrderFor (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop) : Prop :=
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
        (∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → ρ l ω ≤ ρ j ω) →
          let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
          ∀ s : ℝ, ρ j ω = (s : EReal) → s ∈ A.I → A.pos s ∉ others j ω →
            tipGerm (z i) (γ i ω) k (θ i) (h ω) (others j ω) (rest ω) s ∧
            ∀ t, s < t → (∀ v ∈ Ioc s t, v ∈ A.I ∧ A.pos v ∉ others j ω) →
              ∃ n a c, s < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
                (∀ v ∈ Icc a c, A.pos v ∉ others j ω) ∧
                joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i)) (rest ω)
                  (A.piece a c)) ∧
        (∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → σ l ω ≤ σ j ω) →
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
        (∀ ψ : HTest, condExp (readSigma P geo) P (fun ω => cis (h ω ψ)) =ᵐ[P]
          fun ω => ∑' a : Fin N → ℤ,
            ((K (geo ω) {a}).toReal : ℂ) *
              charGaussian (Mv (geo ω, a) ψ) (greenCov (rest ω) ψ ψ)) ∧
        -- the means of the mixture differ by the branch of each interior line
        ∀ᵐ ω ∂P, ∀ a : Fin N → ℤ, K (geo ω) {a} ≠ 0 →
          ∃ n : Fin q → ℤ,
            HarmonicDist (Mv (geo ω, a)) (rest ω) ∧
            (∀ j i, ξ j = .inr i →
              let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
              ∀ u ∈ A.I, (u : EReal) < ρ j ω →
                BankedShift k (Mv (geo ω, a)) A (rest ω) u (2 * π * chi k * n i)) ∧
            (∀ j i, ξ j = .inl i →
              let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
              ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
                BankedIn k (Mv (geo ω, a)) B (rest ω) u) ∧
            (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen j ω) → y ∉ b.changes →
              Tendsto (hvalue (Mv (geo ω, a))) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y)))

/-- Boundary lines with gaps below π, stops in any order. -/
def CommutationHalfPlaneAnyOrderNarrow : Prop :=
  CommutationHalfPlaneAnyOrderFor fun _ x φ => BoundaryNarrow x φ

/-- Version 3 follows. -/
theorem full2For_of_anyOrder (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop)
    (H₀ : CommutationHalfPlaneAnyOrderFor Gap) : CommutationHalfPlaneFull2For Gap := by
  intro Ω _ P _ k b h hk hb hh hlaw p q x φ z θ η ζ γ hη hγ hind hgap N ξ σ ρ hm hζ hord
    rec₁ before h1 h2 h3 zs C hzs hC record geo seen all rest others
  obtain ⟨hrec, M, hharm, hgreen, hfun, hcl, J, K, Mv, hgiven, hMv, hM, hlaw', -⟩ :=
    H₀ Ω P k b h hk hb hh hlaw p q x φ z θ η ζ γ hη hγ hind hgap N ξ σ ρ hm hζ h1 h2 h3 zs C hzs hC
  have hlast : ∀ᵐ ω ∂P, ∀ j l : Fin N, j < l → ξ j = ξ l → σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases h : j < l ∧ ξ j = ξ l
    · exact (hord j l h.1 h.2).mono fun ω hω _ _ => hω
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  refine ⟨hrec, M, hharm, hgreen, hfun, ?_, J, K, Mv, hgiven, hMv, hM, hlaw'⟩
  filter_upwards [hcl, hlast] with ω hω ho
  have hle : ∀ j : Fin N, (∀ l, ξ l = ξ j → l ≤ j) → ∀ l, ξ l = ξ j → σ l ω ≤ σ j ω ∧ ρ l ω ≤ ρ j ω := by
    intro j hj l hl
    rcases (hj l hl).lt_or_eq with h | h
    · exact ho l j h hl
    · rw [h]
      exact ⟨le_rfl, le_rfl⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hω
  exact ⟨c1, c2, c3, fun j i hj hl => c4 j i hj fun l h => (hle j hl l h).2,
    fun j i hj hl => c5 j i hj fun l h => (hle j hl l h).1, c6⟩

end IGBlueprint.PrintedIV
