import IGBlueprint.S28Graph
import IGBlueprint.S29Three
import IGBlueprint.S29Off
import IGBlueprint.S43Landing
import IGBlueprint.S27Arrival
import IGBlueprint.GateLines
import IGBlueprint.Arrivals
import IGBlueprint.DiskMean
import IGBlueprint.Lib.PrintedP11Apex
import IGBlueprint.Lib.PrintedCrossSwap
import IGBlueprint.Lib.PrintedIV19Same
import IGBlueprint.Lib.PrintedP4K5Mixed
import IGBlueprint.Lib.PrintedR6

/-!
# Theorem 1.9 of Imaginary Geometry IV: assembly

The clauses for starts inside the domain and for the field with a conical singularity are
proved.  The clause with one start on the real line is proved from `CoverShared`, which is the
one hypothesis of `theorem_1_9_of`.  The clause with both starts on the real line is proved for
(angle at the right start) < (angle at the left start) + π only.  A difference of exactly π is a
separate statement, and larger differences are not covered.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV
open scoped Classical

/-- Ordinary field, both starts inside the domain: at most one crossing, and in the plane, for
equal angles, merging for different starts and equality for equal starts. -/
theorem theorem_1_9_inside (k : ℝ)
    (b : Background) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray)
    (hf : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
      (A.crossPairs B).encard ≤ 1 ∧
      (b.U = ⊤ → θ 0 = θ 1 → z 0 ≠ z 1 →
        coalesce k (θ 0) (z 0) (z 1) (γ x 0) (γ x 1)) ∧
      (b.U = ⊤ → θ 0 = θ 1 → z 0 = z 1 → γ x 0 = γ x 1) := by
  have hsame : ∀ᵐ x ∂P, b.U = ⊤ → θ 0 = θ 1 → z 0 = z 1 → γ x 0 = γ x 1 := by
    by_cases hc : b.U = ⊤ ∧ θ 0 = θ 1 ∧ z 0 = z 1
    · filter_upwards [theorem_1_9_same_start b k P z θ h γ hf hc.1 hc.2.1 hc.2.2] with x hx _ _ _
      exact hx
    · exact Eventually.of_forall fun x h1 h2 h3 => (hc ⟨h1, h2, h3⟩).elim
  have hmerge : ∀ᵐ x ∂P, b.U = ⊤ → θ 0 = θ 1 → z 0 ≠ z 1 →
      coalesce k (θ 0) (z 0) (z 1) (γ x 0) (γ x 1) := by
    by_cases hc : b.U = ⊤ ∧ θ 0 = θ 1
    · have hθ : θ = fun _ => θ 0 := by
        funext i
        fin_cases i
        · rfl
        · exact hc.2.symm
      have hf' : SameField b k P z (fun _ => θ 0) h γ := hθ ▸ hf
      filter_upwards [((n28_4 k (θ 0) b P z h γ hf').2 hc.1).1] with x hx _ _ hz
      exact hx 0 1 hz
    · exact Eventually.of_forall fun x h1 h2 => (hc ⟨h1, h2⟩).elim
  filter_upwards [n29_11 b k P z θ h γ hf, hmerge, hsame] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The field with a conical singularity: the first line starts at the singularity, the second
inside the domain or at the singularity as well.  The constant depends on `k` and `α` only. -/
theorem theorem_1_9_cone (k : ℝ) (hk : flowing k) :
    ∀ α : ℝ, -chi k < α → ∃ C : ℕ,
      ∀ (β : ℝ) (b : Background), b.fits (Seed.flow k α β) → 0 ∈ points b.U →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → Fld b.U) (θ₁ : ℝ) (γ₁ : Ω → Ray),
      HasLawOn P h b.law → RaySample b (Seed.flow k α β) P 0 θ₁ h γ₁ →
        (∀ (u : ℂ) (θ₂ : ℝ), Complex.exp u ∈ points b.U →
          let p := Seed.flow k α β
          let F := offGraph b p u (θ₂ * chi k)
          OffGraph b p u (θ₂ * chi k) F ∧
          ∀ᵐ x ∂P,
            let a := Passage.fromRay b.U 0 (γ₁ x) p θ₁
            let c := (F (h x)).passage
            a.selfCrossings = ∅ ∧ c.selfCrossings.encard ≤ (C : ℕ∞) ∧
            (a.crossPairs c).encard ≤ (C : ℕ∞) ∧ (c.crossPairs a).encard ≤ (C : ℕ∞)) ∧
        (∀ (θ₂ : ℝ) (γ₂ : Ω → Ray), RaySample b (Seed.flow k α β) P 0 θ₂ h γ₂ →
          ∀ᵐ x ∂P,
            let a := Passage.fromRay b.U 0 (γ₁ x) (Seed.flow k α β) θ₁
            let c := Passage.fromRay b.U 0 (γ₂ x) (Seed.flow k α β) θ₂
            a.selfCrossings = ∅ ∧ c.selfCrossings = ∅ ∧
            (a.crossPairs c).encard ≤ (C : ℕ∞)) := by
  intro α ha
  obtain ⟨C₀, hapex⟩ := crossing_cone_apex k α hk ha
  refine ⟨max (max (2 + ⌈period (Seed.flow k α 0).q / (Seed.flow k α 0).r⌉₊) (crossingBound k α))
    C₀, ?_⟩
  intro β b hb h₀ Ω _ P _ h θ₁ γ₁ hh hs
  have hp : (Seed.flow k α β).good := (IGBlueprint.n28_3 k α β hk ha).1
  have hq : (Seed.flow k α β).q < 4 := hk.2
  have hC : (2 + ⌈period (Seed.flow k α β).q / (Seed.flow k α β).r⌉₊) =
      2 + ⌈period (Seed.flow k α 0).q / (Seed.flow k α 0).r⌉₊ := rfl
  constructor
  · intro u θ₂ hu
    obtain ⟨hF, -, hcount⟩ :=
      n29_12 b (Seed.flow k α β) u (θ₂ * chi k) hp hq hb h₀ hu
    refine ⟨hF, ?_⟩
    have hself : ∀ᵐ x ∂P,
        (offGraph b (Seed.flow k α β) u (θ₂ * chi k)
          (h x)).passage.selfCrossings.encard ≤ (crossingBound k α : ℕ∞) := by
      have h1 := n29_13 k α hk ha β b u (θ₂ * chi k) hb h₀ hu
      rw [← hh.2] at h1
      exact ae_of_ae_map hh.1 h1
    filter_upwards [hcount P h θ₁ γ₁ inferInstance hh hs, hself] with x hx hx'
    intro a c
    have hswap : (c.crossPairs a).encard = (a.crossPairs c).encard := by
      rw [crossPairs_swap a c, ← Set.image_swap_eq_preimage_swap,
        Prod.swap_injective.encard_image]
    have hcross : (a.crossPairs c).encard ≤
        ((max (max (2 + ⌈period (Seed.flow k α 0).q / (Seed.flow k α 0).r⌉₊)
          (crossingBound k α)) C₀ : ℕ) : ℕ∞) :=
      hx.2.trans (by rw [hC]; exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
    exact ⟨hx.1, hx'.trans (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)),
      hcross, hswap ▸ hcross⟩
  · intro θ₂ γ₂ hs₂
    obtain ⟨u, hu⟩ : ∃ u : ℂ, Complex.exp u ∈ points b.U := by
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 b.U.2 0 h₀
      refine ⟨(Real.log (ε / 2) : ℂ), hsub ?_⟩
      rw [← Complex.ofReal_exp, Real.exp_log (by linarith), mem_ball_zero_iff,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨-, -, hcount⟩ := n29_12 b (Seed.flow k α β) u 0 hp hq hb h₀ hu
    filter_upwards [hcount P h θ₁ γ₁ inferInstance hh hs,
      hcount P h θ₂ γ₂ inferInstance hh hs₂,
      hapex β b hb h₀ P h θ₁ θ₂ γ₁ γ₂ inferInstance hh hs hs₂] with x h1 h2 h3
    exact ⟨h1.1, h2.1, h3.trans (by exact_mod_cast le_max_right _ _)⟩

/-- A line from inside the upper half plane and a line from the real line cross at most
once, counted from either line. -/
def MixedCrossOnce (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x θ φ : ℝ) (z : ℂ) (b : Steps), b.valid →
  ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
  HasLawOn P h b.law → ∀ (γ : Ω → Ray),
  RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ →
  ∀ (X : Ω → Curve), BoundaryLine k b x φ P h X →
  ∀ᵐ ω ∂P,
    let A := Passage.ray hWin z (γ ω) k θ
    let B := boundaryPassage k φ (X ω)
    (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1

/-- Lines from the points `x`, `y` of the real line with angles `θ`, `φ`: the angle of the line
from the right start minus the angle of the line from the left start is less than π.  Equal
starts carry no condition. -/
def NarrowGap (x y θ φ : ℝ) : Prop :=
  (y < x → θ < φ + Real.pi) ∧ (x < y → φ < θ + Real.pi)

/-- Two lines from the real line cross at most once, in the case (angle at the right start) <
(angle at the left start) + π.  The difference π is a separate statement; larger differences
are not covered.  Equal starts carry no condition. -/
def BoundaryCrossOnce (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x y θ φ : ℝ) (b : Steps), b.valid →
  ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
  NarrowGap x y θ φ →
  ∀ (X Y : Ω → Curve), BoundaryLine k b x θ P h X → BoundaryLine k b y φ P h Y →
  ∀ᵐ ω ∂P, ((boundaryPassage k θ (X ω)).crossPairs
    (boundaryPassage k φ (Y ω))).encard ≤ 1

/-- The clause with one start inside and one on the real line, from the covering of a line from
the real line by rays. -/
theorem mixedCrossOnce_of (k : ℝ) (hk : flowing k) (hcov : CoverShared) : MixedCrossOnce k := by
  intro Ω _ P _ x θ φ z b hb h hh hlaw γ hγ X hX
  exact mixed_cross_once hcov P k x θ φ z hk b hb h hh hlaw γ hγ X hX

/-- The clause with both starts on the real line, for an angle gap below π. -/
theorem boundaryCrossOnce (k : ℝ) (hk : flowing k) : BoundaryCrossOnce k := by
  intro Ω _ P _ x y θ φ b hb h hh hgap X Y hX hY
  filter_upwards [two_boundary_lines_near k hk P b hb x y θ φ hgap h hh X Y hX hY] with ω hω
  exact hω.1

/-- **Theorem 1.9**, from `CoverShared`. -/
theorem theorem_1_9_of (k : ℝ) (hk : flowing k) (hcov : CoverShared) :
    -- (1) ordinary field, both starts inside D
    (∀ (b : Background) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      SameField b k P z θ h γ →
      ∀ᵐ x ∂P,
        let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
        let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
        (A.crossPairs B).encard ≤ 1 ∧
        (b.U = ⊤ → θ 0 = θ 1 → z 0 ≠ z 1 →
          coalesce k (θ 0) (z 0) (z 1) (γ x 0) (γ x 1)) ∧
        (b.U = ⊤ → θ 0 = θ 1 → z 0 = z 1 → γ x 0 = γ x 1)) ∧
    -- (2) D = H, one start inside, one on R
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (x θ φ : ℝ) (z : ℂ) (b : Steps), b.valid →
      ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
      HasLawOn P h b.law → ∀ (γ : Ω → Ray),
      RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ →
      ∀ (X : Ω → Curve), BoundaryLine k b x φ P h X →
      ∀ᵐ ω ∂P,
        let A := Passage.ray hWin z (γ ω) k θ
        let B := boundaryPassage k φ (X ω)
        (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1) ∧
    -- (3) D = H, both starts on R
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (x y θ φ : ℝ) (b : Steps), b.valid →
      ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
      NarrowGap x y θ φ →
      ∀ (X Y : Ω → Curve), BoundaryLine k b x θ P h X → BoundaryLine k b y φ P h Y →
      ∀ᵐ ω ∂P, ((boundaryPassage k θ (X ω)).crossPairs
        (boundaryPassage k φ (Y ω))).encard ≤ 1) ∧
    -- (4) h - α arg - β log, first line from 0, second start inside D
    (∀ α : ℝ, -chi k < α → ∃ C : ℕ,
      ∀ (β : ℝ) (b : Background), b.fits (Seed.flow k α β) → 0 ∈ points b.U →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → Fld b.U) (θ₁ : ℝ) (γ₁ : Ω → Ray),
      HasLawOn P h b.law → RaySample b (Seed.flow k α β) P 0 θ₁ h γ₁ →
        -- (4a) second start z₂ = exp u, not 0
        (∀ (u : ℂ) (θ₂ : ℝ), Complex.exp u ∈ points b.U →
          let p := Seed.flow k α β
          let F := offGraph b p u (θ₂ * chi k)
          OffGraph b p u (θ₂ * chi k) F ∧
          ∀ᵐ x ∂P,
            let a := Passage.fromRay b.U 0 (γ₁ x) p θ₁
            let c := (F (h x)).passage
            a.selfCrossings = ∅ ∧ c.selfCrossings.encard ≤ (C : ℕ∞) ∧
            (a.crossPairs c).encard ≤ (C : ℕ∞) ∧ (c.crossPairs a).encard ≤ (C : ℕ∞)) ∧
        -- (4b) second start 0
        (∀ (θ₂ : ℝ) (γ₂ : Ω → Ray), RaySample b (Seed.flow k α β) P 0 θ₂ h γ₂ →
          ∀ᵐ x ∂P,
            let a := Passage.fromRay b.U 0 (γ₁ x) (Seed.flow k α β) θ₁
            let c := Passage.fromRay b.U 0 (γ₂ x) (Seed.flow k α β) θ₂
            a.selfCrossings = ∅ ∧ c.selfCrossings = ∅ ∧
            (a.crossPairs c).encard ≤ (C : ℕ∞))) :=
  ⟨fun b {_} _ P z θ h γ hf => theorem_1_9_inside k b P z θ h γ hf,
    mixedCrossOnce_of k hk hcov, boundaryCrossOnce k hk, theorem_1_9_cone k hk⟩

end IGBlueprint.PrintedIV
