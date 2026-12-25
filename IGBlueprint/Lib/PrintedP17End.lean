import IGBlueprint.Lib.PrintedP4Every
import IGBlueprint.Lib.PrintedP11
import IGBlueprint.Lib.PrintedWall
import IGBlueprint.Lib.PrintedIV19Domain

/-!
IG IV (arXiv 1302.4738), Theorem 1.7, the interaction of flow lines, as one statement over named premises.
Plain flow lines only (no singularity). The conditional law of the field and the common points of two
lines on the boundary of the domain are not in this file. Hits of a segment of the boundary are at the end.

Proved here: the statement follows from the premises and from theorems already in the library. The
premises are not proved here.

Left out of one clause: for two starts on the real line, "at most one crossing" is stated only when the angle
at the right start exceeds the angle at the left start by less than `π` (`NarrowPair`). For a difference of
`π` or more no claim is made here. The other two clauses and the other pairs of starts have no condition. There
is no premise 2: the crossing clause under this condition is proved in the library.

Less than the print besides: "they do not separate" (`Follows`) is stated only while the first line stays in
`S`; a line from an interior point ends at its first landing on the boundary, so later contacts are not covered.

Not covered: a start on the boundary of a domain which is not simply connected.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.Domain

/-- What `A` does after a stretch it shares with `B`, while it stays in `S`, `B` does too. -/
def Follows (S : Set ℂ) (A B : Passage) : Prop :=
  ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ A.I → u₁ ∈ A.I → v₀ ∈ B.I → v₁ ∈ B.I →
    A.piece u₀ u₁ = B.piece v₀ v₁ → ∀ U ∈ A.I, u₁ < U → (∀ q ∈ Icc u₁ U, A.pos q ∈ S) →
    ∃ V ∈ B.I, v₁ < V ∧ A.piece u₀ U = B.piece v₀ V

/-- For two passages: the rule at every common point in `S`, at every pair of times; not crossing back, when
`narrow` holds; and not leaving a shared stretch, at any two angles. -/
def RuleAll (k : ℝ) (S : Set ℂ) (narrow : Prop) (A B : Passage) : Prop :=
  (∀ s ∈ A.I, ∀ t ∈ B.I, A.pos s = B.pos t → A.pos s ∈ S → Meets k A B s t) ∧
  (narrow → (A.crossPairs B).encard ≤ 1) ∧
  Follows S A B

/-! ### The premises -/

/-- Premise 1. A flow line from a point inside the half-plane has a local arc at every time. -/
def InteriorArcs : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ), flowing k →
    ∀ (b : Steps), b.valid → ∀ (h : Ω → HField), HasLawOn P h b.law →
    ∀ (z : ℂ) (θ : ℝ) (γ : Ω → Ray),
    RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ →
    ∀ᵐ ω ∂P, ∀ s ∈ (Passage.ray hWin z (γ ω) k θ).I, (Passage.ray hWin z (γ ω) k θ).localArc s

/-- Premise 3. Two flow lines from the real line, at any two angles, do not leave a shared stretch. -/
def BoundaryNoSeparate : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ), flowing k →
    ∀ (b : Steps), b.valid → ∀ (h : Ω → HField),
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
    ∀ (x y θ₁ θ₂ : ℝ) (A B : Ω → Passage),
    IsLine k b P h (.bdry x) θ₁ A → IsLine k b P h (.bdry y) θ₂ B →
    ∀ᵐ ω ∂P, ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ (A ω).I → u₁ ∈ (A ω).I →
      v₀ ∈ (B ω).I → v₁ ∈ (B ω).I → (A ω).piece u₀ u₁ = (B ω).piece v₀ v₁ →
      ∀ U ∈ (A ω).I, u₁ < U → (∀ q ∈ Icc u₁ U, (A ω).pos q ∈ H) →
      ∃ V ∈ (B ω).I, v₁ < V ∧ (A ω).piece u₀ U = (B ω).piece v₀ V

/-- Premise 4. Two lines from points inside any domain, or in the plane: local arcs at every time and
the rule at every common point. -/
def InteriorEveryPoint : Prop :=
  ∀ (b : Background) (k : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (z : Fin 2 → ℂ)
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray), SameField b k P z θ h γ →
    ∀ᵐ x ∂P,
      let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i)
      (∀ i, ∀ s ∈ (a i).I, (a i).localArc s) ∧
      ∀ i j : Fin 2, i ≠ j → ∀ s t, (a i).pairedAt (a j) s t → Meets k (a i) (a j) s t

/-- Premise 5. Two lines from points inside any domain, or in the plane, at any two angles, do not leave a
shared stretch. -/
def InteriorNoSeparate : Prop :=
  ∀ (b : Background) (k : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (z : Fin 2 → ℂ)
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray), SameField b k P z θ h γ →
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
      ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ A.I → u₁ ∈ A.I → v₀ ∈ B.I → v₁ ∈ B.I →
        A.piece u₀ u₁ = B.piece v₀ v₁ → ∀ U ∈ A.I, u₁ < U →
        ∃ V ∈ B.I, v₁ < V ∧ A.piece u₀ U = B.piece v₀ V

/-- Premise 6. A flow line from a point inside the half-plane and one from the real line, at any two angles:
neither leaves a stretch shared with the other. -/
def MixedNoSeparate : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ), flowing k →
    ∀ (b : Steps), b.valid → ∀ (h : Ω → HField),
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
    ∀ (z : ℂ) (x θ₁ θ₂ : ℝ) (A B : Ω → Passage),
    IsLine k b P h (.inner z) θ₁ A → IsLine k b P h (.bdry x) θ₂ B →
    ∀ᵐ ω ∂P, Follows H (A ω) (B ω) ∧ Follows H (B ω) (A ω)

/-! ### The end statements -/

/-- Any two starts in the half-plane or on the real line. -/
def RuleEndHalfPlane : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ), flowing k →
    ∀ (b : Steps), b.valid → ∀ (h : Ω → HField),
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
    ∀ (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage),
    IsLine k b P h s₁ θ₁ A → IsLine k b P h s₂ θ₂ B →
    ∀ᵐ ω ∂P, RuleAll k H (NarrowPair s₁ s₂ θ₁ θ₂) (A ω) (B ω)

/-- Any two starts in a simply connected domain given by a chart, read in the chart. -/
def RuleEndDomain : Prop :=
  ∀ (c : Chart), c.good → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ), flowing k → ∀ (b : Steps), b.valid → ∀ (h : Ω → Fld c.D), Measurable h →
    HasLawOn P h (gffLaw c.D (c.mean k b)) →
    ∀ (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage),
    IsLine k b P (fun ω => c.pull k (h ω)) s₁ θ₁ A → IsLine k b P (fun ω => c.pull k (h ω)) s₂ θ₂ B →
    ∀ᵐ ω ∂P, RuleAll k H (NarrowPair s₁ s₂ θ₁ θ₂) (A ω) (B ω)

/-- Two starts inside any domain, or in the plane. -/
def RuleEndFree : Prop :=
  ∀ (b : Background) (k : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (z : Fin 2 → ℂ)
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray), SameField b k P z θ h γ →
    ∀ᵐ x ∂P, RuleAll k univ True (Passage.ray b.U (z 0) (γ x 0) k (θ 0))
      (Passage.ray b.U (z 1) (γ x 1) k (θ 1))

/-! ### The join -/

theorem ruleEnd_halfPlane (arcs : InteriorArcs)
    (sep : BoundaryNoSeparate) (sepU : InteriorNoSeparate) (mixed : MixedNoSeparate) :
    RuleEndHalfPlane := by
  intro Ω _ P _ k hk b hb h hh hlaw s₁ s₂ θ₁ θ₂ A B hA hB
  have harc : ∀ (s : Start) (θ : ℝ) (C : Ω → Passage), IsLine k b P h s θ C →
      ∀ᵐ ω ∂P, ∀ t ∈ (C ω).I, (C ω).localArc t := by
    intro s θ C hC
    cases s with
    | inner z =>
      obtain ⟨γ, hγ, rfl⟩ := hC
      exact arcs Ω P k hk b hb h hlaw z θ γ hγ
    | bdry x =>
      filter_upwards [ae_boundary_line_fresh P k hk b hb h hlaw x θ C hC] with ω h1 t ht
      exact (h1.2.2.2 t ht).1
  have half := Assembly.flow_line_interaction_halfPlane P k hk b hb h hh hlaw s₁ s₂ θ₁ θ₂ A B hA hB
  have every := interaction_every_halfPlane P k hk b hb h hh hlaw s₁ s₂ θ₁ θ₂ A B hA hB
  have meets : ∀ᵐ ω ∂P, ∀ s ∈ (A ω).I, ∀ t ∈ (B ω).I, (A ω).pos s = (B ω).pos t → (A ω).pos s ∈ H →
      Meets k (A ω) (B ω) s t := by
    filter_upwards [every, harc _ _ _ hA, harc _ _ _ hB] with ω h1 ha hb' s hs t ht he hS
    exact h1 s t ⟨ha s hs, hb' t ht, he⟩ hS
  have once : NarrowPair s₁ s₂ θ₁ θ₂ → ∀ᵐ ω ∂P, ((A ω).crossPairs (B ω)).encard ≤ 1 := by
    intro hn
    by_cases hin : s₁.isInner ∨ s₂.isInner
    · filter_upwards [half] with ω hh'
      exact hh'.2.2.2.1 hin
    · cases s₁ with
      | inner z => exact absurd (Or.inl trivial) hin
      | bdry x =>
        cases s₂ with
        | inner w => exact absurd (Or.inr trivial) hin
        | bdry y =>
          obtain ⟨-, X, hX, rfl⟩ := hA
          obtain ⟨-, Y, hY, rfl⟩ := hB
          exact IGBlueprint.PrintedIV.boundaryCrossOnce k hk P x y θ₁ θ₂ b hb h hh hn X Y hX hY
  have once' : ∀ᵐ ω ∂P, NarrowPair s₁ s₂ θ₁ θ₂ → ((A ω).crossPairs (B ω)).encard ≤ 1 := by
    by_cases hn : NarrowPair s₁ s₂ θ₁ θ₂
    · filter_upwards [once hn] with ω hc _
      exact hc
    · exact Eventually.of_forall fun _ h => absurd h hn
  have stay : ∀ᵐ ω ∂P, Follows H (A ω) (B ω) := by
    cases s₁ with
    | inner z₁ =>
      cases s₂ with
      | inner z₂ =>
        obtain ⟨γ₁, hγ₁, rfl⟩ := hA
        obtain ⟨γ₂, hγ₂, rfl⟩ := hB
        have hl : (Background.proper hWin b.mean).law = b.law :=
          ite_eq_right IGBlueprint.Lib.N43_1Fin.half_greenian.2.1
        have hg : SameField (Background.proper hWin b.mean) k P ![z₁, z₂] ![θ₁, θ₂] h
            (fun ω => ![γ₁ ω, γ₂ ω]) := by
          refine ⟨hk, IGBlueprint.Lib.N43_1Fin.half_fits hb, inferInstance, ?_, fun i => ?_⟩
          · rw [hl]; exact hlaw
          · fin_cases i
            exacts [hγ₁, hγ₂]
        filter_upwards [sepU (Background.proper hWin b.mean) k Ω P ![z₁, z₂] ![θ₁, θ₂] h
          (fun ω => ![γ₁ ω, γ₂ ω]) hg] with ω hs
        intro u₀ u₁ v₀ v₁ hu hv h0 h1 h2 h3 he U hU hlt _
        exact hs u₀ u₁ v₀ v₁ hu hv h0 h1 h2 h3 he U hU hlt
      | bdry x =>
        filter_upwards [mixed Ω P k hk b hb h hh hlaw z₁ x θ₁ θ₂ A B hA hB] with ω hm
        exact hm.1
    | bdry x =>
      cases s₂ with
      | inner z =>
        filter_upwards [mixed Ω P k hk b hb h hh hlaw z x θ₂ θ₁ B A hB hA] with ω hm
        exact hm.2
      | bdry y => exact sep Ω P k hk b hb h hh hlaw x y θ₁ θ₂ A B hA hB
  filter_upwards [meets, once', stay] with ω hm hc hs
  exact ⟨hm, hc, hs⟩

theorem ruleEnd_domain (arcs : InteriorArcs)
    (sep : BoundaryNoSeparate) (sepU : InteriorNoSeparate) (mixed : MixedNoSeparate) :
    RuleEndDomain := by
  intro c hc Ω _ P _ k hk b hb h hm hlaw s₁ s₂ θ₁ θ₂ A B hA hB
  obtain ⟨hlaw', hh⟩ := chart_field c hc k b hb P h hm hlaw
  exact ruleEnd_halfPlane arcs sep sepU mixed Ω P k hk b hb _ hh hlaw' s₁ s₂ θ₁ θ₂ A B hA hB

theorem ruleEnd_free (every : InteriorEveryPoint) (sep : InteriorNoSeparate) : RuleEndFree := by
  intro b k Ω _ P z θ h γ hg
  have h1 := every b k Ω P z θ h γ hg
  have h2 := interaction_interior b k P z θ h γ hg
  have meets : ∀ᵐ x ∂P,
      let A := Passage.ray b.U (z 0) (γ x 0) k (θ 0)
      let B := Passage.ray b.U (z 1) (γ x 1) k (θ 1)
      (∀ s ∈ A.I, ∀ t ∈ B.I, A.pos s = B.pos t → Meets k A B s t) ∧ (A.crossPairs B).encard ≤ 1 := by
    filter_upwards [h1, h2] with x a c
    refine ⟨fun s hs t ht he => ?_, c.2.2.1⟩
    exact a.2 0 1 (by decide) s t ⟨a.1 0 s hs, a.1 1 t ht, he⟩
  filter_upwards [meets, sep b k Ω P z θ h γ hg] with x m s
  exact ⟨fun a ha t ht he _ => m.1 a ha t ht he, fun _ => m.2,
    fun u₀ u₁ v₀ v₁ hu hv h0 h3 h4 h5 he U hU hlt _ => s u₀ u₁ v₀ v₁ hu hv h0 h3 h4 h5 he U hU hlt⟩

/-! ### A segment of the boundary in place of the second line

The print, last sentence of Theorem 1.7: "Finally, the same result applies if we replace η₂ with a segment of
the domain boundary except that in the case that either (i) or (ii) occurs, we have that η₂ terminates upon
hitting the boundary." The line which can end there is η₁; it is read so here.

What the print has beyond the two statements below:
* a hit at a jump of the data (`y ∈ b.changes` is left out);
* for a line from the real line, the side of the hit point which is towards its start (only `e` with
  `0 < e.sign * (x - y)` is treated);
* a line from inside after a hit of height difference in the bouncing range: the lines here end at their first
  landing;
* domains which are not simply connected, and data which are not piecewise constant. -/

/-- A segment of the real line, for a line from inside (range of the height difference at the landing, and the
law of the field and the line near the landing point) and for a line from the real line (range, and it ends there
exactly if the height difference is not positive). -/
def SegmentEndHalfPlane : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k θ : ℝ) (z : ℂ),
    flowing k → ∀ (b : Steps), b.valid → ∀ (h : Ω → HField) (γ : Ω → Ray),
    RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ →
    (∀ᵐ ω ∂P, ∀ y : ℝ, y ∉ b.changes → Ray.lands hWin z (γ ω) (realPt y) →
      let A := Passage.ray hWin z (γ ω) k θ
      ∀ e : Side, (∃ d, A.wallGap k y (b.value y) e d) ∧
        ∀ d, A.wallGap k y (b.value y) e d → e.sign * d ∈ Ioo (-Real.pi * chi k) (2 * lam k - Real.pi * chi k)) ∧
    ∀ y r : ℝ, 0 < r → r ≤ z.im → Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ) →
      let V := around hWin z
      (flatCollar k θ b z y r).good (.flow k 0 0) V (fun w => b.mean (w + z) + θ * chi k) ∧
      Conditional P γ (fun ω => moveField V z (θ * chi k) (h ω))
        ((flatCollar k θ b z y r).landingRule (.flow k 0 0))) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k x θ : ℝ),
    flowing k → ∀ (b : Steps), b.valid → ∀ (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
    InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ →
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (y : ℝ), 0 < t → (t : ℝ≥0∞) ≤ ζ ω → y ∉ b.changes → η ω t = y →
      ∀ e : Side, 0 < e.sign * (x - y) →
        let Δ := lam k - e.sign * (b.value y + θ * chi k)
        Δ ∈ Ioo (-Real.pi * chi k) (2 * lam k - Real.pi * chi k) ∧ (Δ ≤ 0 ↔ (t : ℝ≥0∞) = ζ ω))

/-- The same in a simply connected domain given by a chart, read in the chart. -/
def SegmentEndDomain : Prop :=
  ∀ (c : Chart), c.good → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ), flowing k → ∀ (b : Steps), b.valid → ∀ (h : Ω → Fld c.D), Measurable h →
    HasLawOn P h (gffLaw c.D (c.mean k b)) →
    (∀ (θ : ℝ) (z : ℂ) (γ : Ω → Ray),
      RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ (fun ω => c.pull k (h ω)) γ →
      (∀ᵐ ω ∂P, ∀ y : ℝ, y ∉ b.changes → Ray.lands hWin z (γ ω) (realPt y) →
        let A := Passage.ray hWin z (γ ω) k θ
        ∀ e : Side, (∃ d, A.wallGap k y (b.value y) e d) ∧
          ∀ d, A.wallGap k y (b.value y) e d →
            e.sign * d ∈ Ioo (-Real.pi * chi k) (2 * lam k - Real.pi * chi k)) ∧
      ∀ y r : ℝ, 0 < r → r ≤ z.im → Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ) →
        let V := around hWin z
        (flatCollar k θ b z y r).good (.flow k 0 0) V (fun w => b.mean (w + z) + θ * chi k) ∧
        Conditional P γ (fun ω => moveField V z (θ * chi k) (c.pull k (h ω)))
          ((flatCollar k θ b z y r).landingRule (.flow k 0 0))) ∧
    (∀ (x θ : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      InteractingSLE.IsFlowLine k b.value b.changes x θ P (fun ω => c.pull k (h ω)) η ζ →
      ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (y : ℝ), 0 < t → (t : ℝ≥0∞) ≤ ζ ω → y ∉ b.changes → η ω t = y →
        ∀ e : Side, 0 < e.sign * (x - y) →
          let Δ := lam k - e.sign * (b.value y + θ * chi k)
          Δ ∈ Ioo (-Real.pi * chi k) (2 * lam k - Real.pi * chi k) ∧ (Δ ≤ 0 ↔ (t : ℝ≥0∞) = ζ ω))

theorem segmentEnd_halfPlane : SegmentEndHalfPlane := by
  refine ⟨fun Ω _ P _ k θ z hk b hb h γ hγ => ⟨?_, fun y r hr hrz hy => ?_⟩,
    fun Ω _ P _ k x θ hk b hb h η ζ hη => ?_⟩
  · exact wall_range_interior P k θ z hk b hb h γ hγ
  · exact wall_rule_interior P k θ z hk b hb h γ hγ y r hr hrz hy
  · exact wall_rule_boundary P k x θ hk b hb h η ζ hη

theorem segmentEnd_domain : SegmentEndDomain := by
  intro c _ Ω _ P _ k hk b hb h _ _
  exact ⟨fun θ z γ hγ => ⟨wall_range_interior P k θ z hk b hb _ γ hγ,
      fun y r hr hrz hy => wall_rule_interior P k θ z hk b hb _ γ hγ y r hr hrz hy⟩,
    fun x θ η ζ hη => wall_rule_boundary P k x θ hk b hb _ η ζ hη⟩

/-- **The interaction part of Theorem 1.7 over its premises.** -/
theorem flow_line_interaction_end (arcs : InteriorArcs)
    (sep : BoundaryNoSeparate) (every : InteriorEveryPoint) (sepU : InteriorNoSeparate)
    (mixed : MixedNoSeparate) :
    RuleEndHalfPlane ∧ RuleEndDomain ∧ RuleEndFree ∧ SegmentEndHalfPlane ∧ SegmentEndDomain :=
  ⟨ruleEnd_halfPlane arcs sep sepU mixed, ruleEnd_domain arcs sep sepU mixed, ruleEnd_free every sepU,
    segmentEnd_halfPlane, segmentEnd_domain⟩

end IGBlueprint.PrintedIV.Domain
