import IGBlueprint.Lib.PrintedP4Commutation
import IGBlueprint.Lib.PrintedP4UnionValuesMany

/-!
# The statements from which the commutation theorem is assembled

Each is the type of a theorem about flow lines, written as a `Prop` so that the assembly can be
checked before the theorem is proved. `UnionRunRayMany` and `UnionRunLineMany` are the forms for
several lines of `union_follows_ray` and `union_follows_line`.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

/-- The pieces of all stops. -/
abbrev StopRecord (N : ℕ) : Type :=
  Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))

/-- Law of the union of several stopped lines, given the pieces and the mean (`union_law_many`). -/
def UnionLawMany : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hord : AdaptedStops P η ζ z γ k θ ξ σ ρ),
    AEMeasurable (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) P ∧
      ∃ M : Ω → HField, AEMeasurable M P ∧
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (manyRest η z γ k θ ξ σ ρ ω)) ∧
        GreenGiven P (readSigma P (fun ω => (fun j => stopRec η ζ z γ k θ ξ σ ρ j ω, M ω))) h M
          (manyRest η z γ k θ ξ σ ρ)

/-- Values of the mean on every side chart (`union_values_many`). -/
def UnionValuesMany : Prop :=
  ∀ {p q N : ℕ} {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hGm : G ≤ mΩ)
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (X : Fin p → Ω → Curve) (hXm : ∀ i, AEMeasurable (X i) P)
    (hX : ∀ i, ∀ᵐ ω ∂P, X i ω = completedTrace (η i ω) (ζ i ω))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hrec : AEMeasurable (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) P)
    (hG : readSigma P (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) ≤ G)
    (M : Ω → HField)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (manyRest η z γ k θ ξ σ ρ ω))
    (hmean : GreenGiven P G h M (manyRest η z γ k θ ξ σ ρ)),
    ∀ᵐ ω ∂P,
      let V := manyRest η z γ k θ ξ σ ρ ω
      (∀ j i, ξ j = .inr i →
        let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
        ∀ r ∈ A.I, r < ρ j ω → BankedIn k (M ω) A V r) ∧
      (∀ j i, ξ j = .inl i →
        let B := boundaryPassage k (φ i) (X i ω)
        ∀ r ∈ B.I, B.pos r ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} → BankedIn k (M ω) B V r) ∧
      (∀ y : ℝ, (∀ j, (y : ℂ) ∉ stopTrace η z γ k θ ξ σ ρ j ω) → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[V] (y : ℂ)) (𝓝 (b.value y)))

/-- The mean is known to the record (`union_mean_known`). -/
def UnionMeanKnown : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hord : AdaptedStops P η ζ z γ k θ ξ σ ρ)
    (M : Ω → HField) (hM : AEMeasurable M P)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (manyRest η z γ k θ ξ σ ρ ω))
    (hgreen : GreenGiven P
      (readSigma P (fun ω => (fun j => stopRec η ζ z γ k θ ξ σ ρ j ω, M ω))) h M
      (manyRest η z γ k θ ξ σ ρ)),
    ∀ χ : HTest, ∃ F : StopRecord N → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, M ω χ = F (fun j => stopRec η ζ z γ k θ ξ σ ρ j ω)

/-- A field whose pairing with each test function is a.s. a measurable function of the record adds
nothing to the record. The function may depend on the test function. -/
theorem readSigma_record_pair {Ω : Type} [MeasurableSpace Ω] {C : Type} [MeasurableSpace C]
    (P : Measure Ω) (R : Ω → C) (M : Ω → HField)
    (hM : ∀ φ : HTest, ∃ F : C → ℝ, Measurable F ∧ ∀ᵐ ω ∂P, M ω φ = F (R ω)) :
    readSigma P (fun ω => (R ω, M ω)) = readSigma P R := by
  -- the events which are a.s. events of the record
  let m' : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => Known P (observed R) A
      measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω (observed R), by simp⟩
      measurableSet_compl := fun A ⟨B, hB, hAB⟩ =>
        ⟨Bᶜ, @MeasurableSet.compl Ω B (observed R) hB, hAB.mono fun ω h => not_congr h⟩
      measurableSet_iUnion := fun A hA => by
        choose B hB hAB using hA
        refine ⟨⋃ n, B n, @MeasurableSet.iUnion Ω ℕ (observed R) _ B hB, ?_⟩
        filter_upwards [ae_all_iff.2 hAB] with ω h
        simp only [mem_iUnion]
        exact exists_congr h }
  have hRm : @Measurable Ω C m' _ R := fun S hS => ⟨R ⁻¹' S, ⟨S, hS, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩
  have hMm : @Measurable Ω HField m' _ M := by
    refine measurable_comap_iff.2 (measurable_pi_iff.2 fun φ => fun T hT => ?_)
    obtain ⟨F, hF, hMF⟩ := hM φ
    refine ⟨R ⁻¹' (F ⁻¹' T), ⟨_, hF hT, rfl⟩, ?_⟩
    filter_upwards [hMF] with ω h
    show M ω φ ∈ T ↔ F (R ω) ∈ T
    rw [h]
  refine le_antisymm (MeasurableSpace.generateFrom_mono ?_) (MeasurableSpace.generateFrom_mono ?_)
  · rintro A ⟨hA, B, ⟨S, hS, rfl⟩, hAB⟩
    obtain ⟨B', hB', hBB'⟩ := (hRm.prodMk hMm) hS
    exact ⟨hA, B', hB', by
      filter_upwards [hAB, hBB'] with ω h1 h2
      exact h1.trans h2⟩
  · rintro A ⟨hA, B, ⟨S, hS, rfl⟩, hAB⟩
    exact ⟨hA, (fun ω => (R ω, M ω)) ⁻¹' (Prod.fst ⁻¹' S), ⟨_, measurable_fst hS, rfl⟩, hAB⟩

/-- The closed traces drawn by the stops of all lines other than the interior line `i`. -/
def otherSeen {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ} (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (i : Fin q) (ω : Ω) : Set ℂ :=
  ⋃ (l : Fin N) (_ : ξ l ≠ .inr i), stopTrace η z γ k θ ξ σ ρ l ω

/-- An interior line at its free tip (`union_free_tip_germ_many`). -/
def UnionTipGermMany : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hord : AdaptedStops P η ζ z γ k θ ξ σ ρ)
    (hmono : ∀ j l : Fin N, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, ρ j ω ≤ ρ l ω)
    (j : Fin N) (i : Fin q) (hj : ξ j = .inr i) (hlast : ∀ l : Fin N, j < l → ξ l ≠ .inr i),
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ otherSeen η z γ k θ ξ σ ρ i ω →
        tipGerm (z i) (γ i ω) k (θ i) (h ω) (otherSeen η z γ k θ ξ σ ρ i ω)
          (manyRest η z γ k θ ξ σ ρ ω) (ρ j ω)

/-- **An interior line after its last stop, among several flow lines.** -/
def UnionRunRayMany : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q N : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
  ∀ (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    AdaptedStops P η ζ z γ k θ ξ σ ρ →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
  ∀ (j : Fin N) (i : Fin q), ξ j = .inr i → (∀ l, j < l → ξ l ≠ .inr i) →
  ∀ (zs : ℕ → ℂ) (C : ℕ → Ω → Ray), denseList hWin zs →
    (∀ n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (θ i) h (C n)) →
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      let T := ⋃ (l : Fin N) (_ : ξ l ≠ .inr i), stopTrace η z γ k θ ξ σ ρ l ω
      ∀ t, ρ j ω < t → (∀ v ∈ Ioc (ρ j ω) t, v ∈ A.I ∧ A.pos v ∉ T) →
        ∃ n a c, ρ j ω < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧ (∀ v ∈ Icc a c, A.pos v ∉ T) ∧
          joinedBy (Passage.ray hWin (zs n) (C n ω) k (θ i)) (manyRest η z γ k θ ξ σ ρ ω)
            (A.piece a c)

/-- **A boundary line after its last stop, among several flow lines**, as long as it stays in `H`. -/
def UnionRunLineMany : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (b : Steps) (h : Ω → HField), flowing k → b.valid →
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
  ∀ (p q N : ℕ) (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
  ∀ (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ),
    (∀ j, AEMeasurable (σ j) P ∧ AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    AdaptedStops P η ζ z γ k θ ξ σ ρ →
    (∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ j ω ≤ σ l ω ∧ ρ j ω ≤ ρ l ω) →
  ∀ (j : Fin N) (i : Fin p), ξ j = .inl i → (∀ l, j < l → ξ l ≠ .inl i) →
  ∀ (zs : ℕ → ℂ) (C : ℕ → Ω → Ray), denseList hWin zs →
    (∀ n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (φ i) h (C n)) →
    ∀ᵐ ω ∂P,
      let T := ⋃ (l : Fin N) (_ : ξ l ≠ .inl i), stopTrace η z γ k θ ξ σ ρ l ω
      ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
        (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ T) →
        ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
          (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ T) ∧
          joinedBy (Passage.ray hWin (zs n) (C n ω) k (φ i)) (manyRest η z γ k θ ξ σ ρ ω)
            (linePiece (η i ω) a c)

end IGBlueprint.PrintedIV
