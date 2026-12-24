import IGBlueprint.Lib.PrintedP4Parts
import IGBlueprint.Lib.PrintedP4UnionFreeManyAll
import IGBlueprint.Lib.PrintedP7Outer
import IGBlueprint.Lib.N6_3Line

/-!
# IG IV, Theorem 1.8, from the statements about the lines

`commutationInterior` is the case of interior starts, proved. `theorem_1_8_of` gives both cases,
the second from four statements of `PrintedP4Parts` (the law of the union and the free tip are proved
and used) and only under `BoundaryNarrow`: for two or more
boundary lines the gap of the angles is less than π for every pair. Nothing is claimed here for
wider gaps; `CommutationHalfPlane` as typed, for all angles, is not proved.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω]

/-- **IG IV, Theorem 1.8 for interior starts**: the lines, the field off them, the boundary values,
resumption and the continuation from a free tip. -/
theorem commutationInterior : CommutationInterior := by
  intro n m Ω _ d P r hr
  refine ⟨?_, fun hord => ((n30_5 P r hr (escapes_of_legal P r hr)).2 hord).1,
    fun hc hord => free_tip_print P r hr hc hord⟩
  by_cases hU : d.b.U = ⊤
  · obtain ⟨M, h1, h2, h3⟩ := complete_lines P r hr
    exact ⟨M, h1, h2, h3, fun h => absurd hU h⟩
  · obtain ⟨M, h1, h2, h3, h4⟩ := complete_lines_outer P r hr hU
    exact ⟨M, h1, h2, h3, fun _ => h4⟩

/-- The case of starts on the real line and inside. -/
theorem commutationHalfPlane_of (hLaw : UnionLawMany) (hMean : UnionMeanKnown)
    (hVal : UnionValuesMany) (hTip : UnionTipGermMany)
    (hRay : UnionRunRayMany) (hLine : UnionRunLineMany) : CommutationHalfPlaneNarrow := by
  intro Ω _ P _ k b h hk hb hh hlaw p q x φ z θ η ζ γ hη hγ _ hgap N ξ σ ρ hm hσζ hmono rec₁ before
    hσst hρst zs C hzs hC record seen rest others
  have hord : AdaptedStops P η ζ z γ k θ ξ σ ρ := ⟨hσst, hρst⟩
  have hσ : ∀ j, AEMeasurable (σ j) P := fun j => (hm j).1
  have hρ : ∀ j, AEMeasurable (ρ j) P := fun j => (hm j).2
  obtain ⟨hR, M, hM, hharm, hgreen⟩ := hLaw P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ
    ξ σ ρ hσ hρ hσζ hord
  have hF := hMean P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ hord M hM hharm hgreen hgap
  rw [readSigma_record_pair P (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) M hF] at hgreen
  have hvals := hVal (readSigma P (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω)) P
    (MeasurableSpace.generateFrom_le fun _ hA => hA.1) k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ
    (fun i ω => completedTrace (η i ω) (ζ i ω))
    (fun i => IGBlueprint.Lib.N6_3Line.aemeasurable_completed hk.1 (hη i))
    (fun _ => ae_of_all _ fun _ => rfl) ξ σ ρ hσ hρ hσζ hR le_rfl M hharm hgreen
  -- past the last stop of an interior line
  have hray : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ others j ω →
        tipGerm (z i) (γ i ω) k (θ i) (h ω) (others j ω) (rest ω) (ρ j ω) ∧
        ∀ t, ρ j ω < t → (∀ v ∈ Ioc (ρ j ω) t, v ∈ A.I ∧ A.pos v ∉ others j ω) →
          ∃ n a c, ρ j ω < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧
            (∀ v ∈ Icc a c, A.pos v ∉ others j ω) ∧
            joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i)) (rest ω) (A.piece a c) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    by_cases hc : ξ j = .inr i ∧ ∀ l, ξ l = ξ j → l ≤ j
    swap
    · exact ae_of_all _ fun ω hj hl => absurd ⟨hj, hl⟩ hc
    obtain ⟨hj, hl⟩ := hc
    have hlast : ∀ l, j < l → ξ l ≠ .inr i := fun l hjl e =>
      absurd (hl l (e.trans hj.symm)) (not_le.2 hjl)
    have h1 := hTip P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ hord
      (fun a c hac e => (hmono a c hac e).mono fun _ h => h.2) j i hj hlast
    have h2 := hRay Ω P k b h hk hb hh hlaw p q N x φ z θ η ζ γ hη hγ ξ σ ρ hm hσζ hord hmono
      j i hj hlast zs (C (.inr i)) hzs (fun n => hC (.inr i) n)
    filter_upwards [h1, h2] with ω h1 h2 _ _
    intro A hI hoff
    have ho : others j ω = otherSeen η z γ k θ ξ σ ρ i ω := by
      show (⋃ (l) (_ : ξ l ≠ ξ j), seen l ω) = _
      rw [hj]
      rfl
    rw [ho] at hoff ⊢
    rw [hj]
    exact ⟨h1 hI hoff, h2⟩
  -- past the last stop of a boundary line
  have hline : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → (∀ l, ξ l = ξ j → l ≤ j) →
      ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
        (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ others j ω) →
        ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
          (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ others j ω) ∧
          joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (φ i)) (rest ω)
            (linePiece (η i ω) a c) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    by_cases hc : ξ j = .inl i ∧ ∀ l, ξ l = ξ j → l ≤ j
    swap
    · exact ae_of_all _ fun ω hj hl => absurd ⟨hj, hl⟩ hc
    obtain ⟨hj, hl⟩ := hc
    have hlast : ∀ l, j < l → ξ l ≠ .inl i := fun l hjl e =>
      absurd (hl l (e.trans hj.symm)) (not_le.2 hjl)
    have h2 := hLine Ω P k b h hk hb hh hlaw p q N x φ z θ η ζ γ hη hγ ξ σ ρ hm hσζ hord hmono
      j i hj hlast zs (C (.inl i)) hzs (fun n => hC (.inl i) n)
    filter_upwards [h2] with ω h2 _ _
    have ho : others j ω = ⋃ (l) (_ : ξ l ≠ .inl i), stopTrace η z γ k θ ξ σ ρ l ω := by
      show (⋃ (l) (_ : ξ l ≠ ξ j), seen l ω) = _
      rw [hj]
      rfl
    rw [ho, hj]
    exact h2
  refine ⟨hR, M, hharm, hgreen, ?_⟩
  filter_upwards [hvals, hray, hline] with ω hv h1 h2
  exact ⟨hv.1, hv.2.1, hv.2.2, h1, h2⟩

/-- **IG IV, Theorem 1.8**: interior starts are proved; the case of starts on the real line and
inside, with narrow gaps between boundary lines, follows from the four statements taken as hypotheses. -/
theorem theorem_1_8_of (hMean : UnionMeanKnown) (hVal : UnionValuesMany)
    (hRay : UnionRunRayMany) (hLine : UnionRunLineMany) :
    CommutationInterior ∧ CommutationHalfPlaneNarrow :=
  ⟨commutationInterior,
    commutationHalfPlane_of @union_law_many hMean hVal @union_free_tip_germ_many hRay hLine⟩

end IGBlueprint.PrintedIV
