import IGBlueprint.Boundary
import LQGMetric.Field.StandardBorelRange
import IGBlueprint.SurveyKernels
import InteractingSLE.GFF.LocalSets.Prop38
import InteractingSLE.GFF.LocalSets.SubdomainLaw
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.ChartChoice
import InteractingSLE.GFF.LocalSets.Unions
import InteractingSLE.Spec.Sec6.Prop61BGlobal

/-!
# The union mean of two boundary flow lines is a function of the two lines: the statements, second version

The dimension of a line (`line_dim`) replaces the area of its neighbourhoods, and `readable_of_dim` removes the
restriction to tests which miss the lines.  The case of tests which miss the lines is cut into: the mean given one line
(`line_off_readable`); the boundary values of the difference of the two means (`union_boundaryZero`); a uniqueness
statement for harmonic functions (`harmonic_zero_of_ends`); the finiteness of the exceptional ends
(`ends_between_lines`, from the theorems on two flow lines); a measurable record which determines the union mean off
the lines (`union_record`); and a general fact on conditional laws (`comp_of_section_value`).

Lines are ordered, or cross with an angle gap below `π`.  Lines in the wrong order with an angle gap of `π` or more are
not covered.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.LocalSets
open scoped NNReal ENNReal Real Classical

open SupercriticalConformalCovariance (IsConformalBijection)
open Metric

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- A boundary flow line has Hausdorff dimension at most `1 + k / 8` in the upper half plane. -/
theorem line_dim (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X) :
    ∀ᵐ ω ∂P, dimH ((X ω).finiteTrace ∩ QuantumZipper.H) ≤ ENNReal.ofReal (1 + k / 8) := by
  sorry

/-- A local set of dimension below `7 / 4` carries no mass of its mean: if the pairings of the mean with the tests
which miss the set are functions of `Z`, and so is the set, then all pairings are. -/
theorem readable_of_dim (P : Measure Ω) [IsProbabilityMeasure P]
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (A : Ω → Set ℂ) (hA : Measurable[mΩ, hittingSigma] A)
    (g : Ω → HField) (hg : IsLocalSetMean A h₀ P g)
    {α : Type} [MeasurableSpace α] (Z : Ω → α) (hZ : AEMeasurable Z P)
    (AZ : α → Set ℂ) (hAZ : Measurable[_, hittingSigma] AZ) (hAAZ : ∀ᵐ ω ∂P, A ω = AZ (Z ω))
    (d : ℝ) (hd : d < 7 / 4)
    (hdim : ∀ᵐ ω ∂P, dimH (closure (A ω) ∩ QuantumZipper.H) ≤ ENNReal.ofReal d)
    (hoff : ∀ ψ : HTest, ∃ Ψ : α → ℝ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, Disjoint (tsupport ψ) (A ω) → g ω ψ = Ψ (Z ω))
    (ψ : HTest) :
    ∃ Ψ : α → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, g ω ψ = Ψ (Z ω) := by
  sorry

/-- `w` has boundary value zero on the component `V` at the trace `A` and at the real line: on every closed disc where
the trace `B`, as far as it lies in the closure of `V`, is inside `A`, `w` tends to zero uniformly on `V` near `A` and
the real line. -/
def BoundaryZero (A B V : Set ℂ) (w : ℂ → ℝ) : Prop :=
  ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → B ∩ closure V ∩ closedBall c ρ ⊆ A → ∀ ε > 0, ∃ δ > 0,
    ∀ z ∈ V, z ∈ closedBall c (ρ / 2) → infDist z (A ∪ {p : ℂ | p.im = 0}) < δ → |w z| < ε

/-- Every component of the complement of the two traces which is not a component of the complement of one of them is a
conformal image of the disc with finitely many exceptional boundary points: at every other point the map has a limit,
near which one of the traces, as far as it lies in the closure of the component, is inside the other one.  (With the
whole traces the statement looks false for lines which cross and then bounce off each other.) -/
def EndsBetween (A B : Set ℂ) : Prop :=
  ∀ z₀ ∈ QuantumZipper.H \ (A ∪ B),
    connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀ ≠ connectedComponentIn (QuantumZipper.H \ A) z₀ →
    connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀ ≠ connectedComponentIn (QuantumZipper.H \ B) z₀ →
    ∃ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) (connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀) ∧
      ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
        ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
          ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧
              ∃ r > 0, A ∩ closure (connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀) ∩ ball p r ⊆ B) ∨
            (p ∈ A ∪ {z : ℂ | z.im = 0} ∧
              ∃ r > 0, B ∩ closure (connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀) ∩ ball p r ⊆ A))

/-- One boundary flow line: for a test which misses the line, the mean of the zero-boundary part given the line is a
measurable function of the line. -/
theorem line_off_readable (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX : Ω → Set ℂ) (hAX : Measurable[mΩ, hittingSigma] AX)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (g : Ω → HField) (hg : IsLocalSetMean AX h₀ P g) (ψ : HTest) :
    ∃ Ψ : Curve → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, Disjoint (tsupport ψ) (AX ω) → g ω ψ = Ψ (X ω) := by
  sorry

/-- On every component off the two lines, the union mean minus the mean given the first line has boundary value zero
on the first line and on the real line, away from the second line.  No assumption on the angles. -/
theorem union_boundaryZero (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (g gX : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g)
    (hgX : IsLocalSetMean AX h₀ P gX) :
    ∀ᵐ ω ∂P, ∀ v vX : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd v (QuantumZipper.H \ (AX ω ∪ AY ω)) →
      (∀ φ' : HTest, tsupport φ' ⊆ QuantumZipper.H \ (AX ω ∪ AY ω) → g ω φ' = ∫ z, v z * φ' z) →
      InnerProductSpace.HarmonicOnNhd vX (QuantumZipper.H \ AX ω) →
      (∀ φ' : HTest, tsupport φ' ⊆ QuantumZipper.H \ AX ω → gX ω φ' = ∫ z, vX z * φ' z) →
      ∀ z₀ ∈ QuantumZipper.H \ (AX ω ∪ AY ω), BoundaryZero (AX ω) (AY ω)
        (connectedComponentIn (QuantumZipper.H \ (AX ω ∪ AY ω)) z₀) (fun z => v z - vX z) := by
  sorry

/-- A harmonic function of logarithmic growth on a component between two traces, with finitely many exceptional ends
and boundary value zero on both traces, vanishes. -/
theorem harmonic_zero_of_ends (A B V : Set ℂ) (hVo : IsOpen V) (hV : V ⊆ QuantumZipper.H \ (A ∪ B))
    (f : ℂ → ℂ) (hf : IsConformalBijection f (ball 0 1) V) (E : Set ℂ) (hE : E.Finite)
    (hends : ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
        ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, A ∩ closure V ∩ ball p r ⊆ B) ∨
          (p ∈ A ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, B ∩ closure V ∩ ball p r ⊆ A)))
    (w : ℂ → ℝ) (hw : InnerProductSpace.HarmonicOnNhd w V) (K : ℝ)
    (hgrowth : ∀ z ∈ V, |w z| ≤ K * (1 + Real.log (1 + ‖z‖) + Real.log (1 + (infDist z Vᶜ)⁻¹)))
    (hA : BoundaryZero A B V w) (hB : BoundaryZero B A V w) : EqOn w 0 V := by
  sorry

/-- The finiteness of the exceptional ends for two boundary flow lines which are ordered, or cross with an angle gap
below `π`.  It joins two results proved elsewhere: `two_lines_finite_exceptional_ends` for ordered lines, and
`crossing_lines_finite_exceptional_ends`, in the same form as here, for lines which cross.  The second is not to be
proved again here. -/
theorem ends_between_lines (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (hgap : (y < x → θ < φ + Real.pi) ∧ (x < y → φ < θ + Real.pi)) :
    ∀ᵐ ω ∂P, EndsBetween ((X ω).finiteTrace ∩ QuantumZipper.H) ((Y ω).finiteTrace ∩ QuantumZipper.H) := by
  sorry

/-- There is a measurable set of records `(the two lines, a field)` which contains the lines with the union mean, and
on which the lines determine the field on the tests which miss them. -/
theorem union_record (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (hends : ∀ᵐ ω ∂P, EndsBetween (AX ω) (AY ω))
    (g : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g) :
    ∃ S : Set ((Curve × Curve) × HField), MeasurableSet S ∧ (∀ᵐ ω ∂P, ((X ω, Y ω), g ω) ∈ S) ∧
      ∀ᵐ ω ∂P, ∀ c c' : HField, ((X ω, Y ω), c) ∈ S → ((X ω, Y ω), c') ∈ S →
        ∀ ψ : HTest, Disjoint (tsupport ψ) (AX ω ∪ AY ω) → c ψ = c' ψ := by
  sorry

/-- If almost surely `(Z, C)` lies in a measurable set on whose section over `Z` the function `F` takes one value, then
`F (Z, C)` is a measurable function of `Z`. -/
theorem comp_of_section_value {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → α) (C : Ω → β)
    (hZ : AEMeasurable Z P) (hC : AEMeasurable C P) (S : Set (α × β)) (hS : MeasurableSet S)
    (F : α × β → ℝ) (hF : Measurable F) (hmem : ∀ᵐ ω ∂P, (Z ω, C ω) ∈ S)
    (huniq : ∀ᵐ ω ∂P, ∀ c c', (Z ω, c) ∈ S → (Z ω, c') ∈ S → F (Z ω, c) = F (Z ω, c')) :
    ∃ Φ : α → ℝ, Measurable Φ ∧ ∀ᵐ ω ∂P, F (Z ω, C ω) = Φ (Z ω) := by
  sorry

/-- The set of the two traces is a measurable function of the two lines. -/
theorem measurable_two_traces :
    Measurable[_, hittingSigma] fun c : Curve × Curve =>
      (c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H := by
  have h1 : Measurable[_, hittingSigma] fun c : Curve × Curve => c.1.finiteTrace ∪ c.2.finiteTrace := by
    exact measurable_union_hitting (IGBlueprint.Lib.N4_5M.measurable_finiteTrace.comp measurable_fst)
      (IGBlueprint.Lib.N4_5M.measurable_finiteTrace.comp measurable_snd)
  have h2 : Measurable[hittingSigma, hittingSigma] fun S : Set ℂ => S ∩ QuantumZipper.H := by
    refine @measurable_generateFrom (Set ℂ) (Set ℂ) hittingSigma _ _ ?_
    rintro _ ⟨U, hU, hUH, rfl⟩
    have e : (fun S : Set ℂ => S ∩ QuantumZipper.H) ⁻¹' {A | (A ∩ U).Nonempty}
        = {A | (A ∩ U).Nonempty} := by
      ext S
      show ((S ∩ QuantumZipper.H) ∩ U).Nonempty ↔ (S ∩ U).Nonempty
      rw [inter_assoc, inter_eq_right.2 hUH]
    rw [e]
    exact MeasurableSpace.measurableSet_generateFrom ⟨U, hU, hUH, rfl⟩
  exact h2.comp h1

/-- The tests off the lines, for two lines ordered or with an angle gap below `π`. -/
theorem union_off_readable_narrow (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (hgap : (y < x → θ < φ + Real.pi) ∧ (x < y → φ < θ + Real.pi))
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (g : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g)
    (ψ : HTest) :
    ∃ Ψ : Curve × Curve → ℝ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, Disjoint (tsupport ψ) (AX ω ∪ AY ω) → g ω ψ = Ψ (X ω, Y ω) := by
  have hA : Measurable[mΩ, hittingSigma] fun ω => AX ω ∪ AY ω := measurable_union_hitting hAX hAY
  have hends : ∀ᵐ ω ∂P, EndsBetween (AX ω) (AY ω) := by
    filter_upwards [hAXX, hAYY, ends_between_lines P k x y θ φ hk b hb h hh X Y hX hY hgap] with ω h1 h2 h3
    rw [h1, h2]
    exact h3
  obtain ⟨S, hS, hmem, huniq⟩ :=
    union_record P k x y θ φ hk b hb h hh X Y hX hY F hF h₀ hh₀ hsplit AX AY hAX hAY hAXX hAYY hends g hg
  -- the lines which the test misses
  set G : Set (Curve × Curve) :=
    {c | Disjoint (tsupport ψ) ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H)} with hG
  have hGm : MeasurableSet G := by
    have e : G = (fun c : Curve × Curve => (c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H) ⁻¹'
        {T | Disjoint (tsupport ψ) (relClosureH T)} := by
      ext c
      have ho : IsOpen (QuantumZipper.H \ ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H)) := by
        rw [sdiff_inter_self_eq_sdiff]
        exact QuantumZipper.isOpen_H.sdiff ((IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c.1).union
          (IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c.2))
      show Disjoint (tsupport ψ) ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H) ↔
        Disjoint (tsupport ψ) (relClosureH ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H))
      rw [relClosureH_eq inter_subset_right ho]
    rw [e]
    exact measurable_two_traces (measurableSet_disjoint_relClosureH ψ.hasCompactSupport ψ.tsupport_subset)
  have hZ : AEMeasurable (fun ω => (X ω, Y ω)) P := hX.1.prodMk hY.1
  have hGX : ∀ᵐ ω ∂P, ((X ω, Y ω) ∈ G ↔ Disjoint (tsupport ψ) (AX ω ∪ AY ω)) := by
    filter_upwards [hAXX, hAYY] with ω h1 h2
    rw [h1, h2, ← union_inter_distrib_right]
    rfl
  set Fψ : (Curve × Curve) × HField → ℝ :=
    (Prod.fst ⁻¹' G).indicator (fun q : (Curve × Curve) × HField => q.2 ψ) with hFψ
  have hFm : Measurable Fψ :=
    ((LQGMetric.measurable_distOn_apply ψ).comp measurable_snd).indicator (measurable_fst hGm)
  have hgm : AEMeasurable g P := (hg.1.mono (germSigma_le hA hh₀.measurable) le_rfl).aemeasurable
  have hon : ∀ (z : Curve × Curve) (c : HField), z ∈ G → Fψ (z, c) = c ψ := fun z c hz =>
    indicator_of_mem (show (z, c) ∈ Prod.fst ⁻¹' G from hz) _
  have hoff : ∀ (z : Curve × Curve) (c : HField), z ∉ G → Fψ (z, c) = 0 := fun z c hz =>
    indicator_of_notMem (show (z, c) ∉ Prod.fst ⁻¹' G from hz) _
  have hu : ∀ᵐ ω ∂P, ∀ c c' : HField, ((X ω, Y ω), c) ∈ S → ((X ω, Y ω), c') ∈ S →
      Fψ ((X ω, Y ω), c) = Fψ ((X ω, Y ω), c') := by
    filter_upwards [huniq, hGX] with ω h1 h2 c c' hc hc'
    by_cases hg' : (X ω, Y ω) ∈ G
    · rw [hon _ c hg', hon _ c' hg']
      exact h1 c c' hc hc' ψ (h2.1 hg')
    · rw [hoff _ c hg', hoff _ c' hg']
  obtain ⟨Ψ, hΨ, he⟩ := comp_of_section_value P (fun ω => (X ω, Y ω)) g hZ hgm S hS Fψ hFm hmem hu
  refine ⟨Ψ, hΨ, ?_⟩
  filter_upwards [he, hGX] with ω h1 h2 h3
  exact (hon _ (g ω) (h2.2 h3)).symm.trans h1

end IGBlueprint.PrintedIV
