import IGBlueprint.Lib.PrintedP4UnionRuns
import IGBlueprint.Lib.PrintedP4CoverHolds

/-!
# IG IV, Theorem 1.8 with whole lines: the joining clauses

The pieces given are any closed sets `seen j`, so some may be whole interior lines. `union_follows_ray`
and `union_follows_line` are the joining clauses past the last stop of an interior and of a boundary
line. `union_follows_unstopped` is the joining clause for an interior line with no stop.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-- The other traces and the last trace of a line make up all the traces. -/
private theorem others_union_own {α : Type} (ξ : Fin N → α) (S : Fin N → Set ℂ) (j : Fin N)
    (h : ∀ l, ξ l = ξ j → S l ⊆ S j) : (⋃ (l) (_ : ξ l ≠ ξ j), S l) ∪ S j = ⋃ l, S l := by
  refine Subset.antisymm (union_subset (iUnion₂_subset fun l _ => subset_iUnion S l)
    (subset_iUnion S j)) (iUnion_subset fun l => ?_)
  by_cases hl : ξ l = ξ j
  · exact subset_union_of_subset_right (h l hl) _
  · exact subset_union_of_subset_left (fun x hx => mem_iUnion₂.2 ⟨l, hl, hx⟩) _

/-- **An interior line past its last stop**, beside closed traces. -/
theorem full_follows_ray (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (b : Steps)
    (h : Ω → HField) (hk : flowing k) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ) (γ : Fin q → Ω → Ray)
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (ρ : Fin N → Ω → ℝ)
    (seen : Fin N → Ω → Set ℂ) (hcl : ∀ j ω, IsClosed (seen j ω))
    (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray) (hzs : denseList hWin zs)
    (hC : ∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) :
    ∀ᵐ ω ∂P, ∀ j i, ξ j = .inr i → seen j ω = raySeen (z i) (γ i) k (θ i) (ρ j) ω →
      (∀ l, ξ l = ξ j → seen l ω ⊆ seen j ω) →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      let others := ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
      ∀ t, ρ j ω < t → (∀ v ∈ Ioc (ρ j ω) t, v ∈ A.I ∧ A.pos v ∉ others) →
        ∃ n a c, ρ j ω < a ∧ a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧ (∀ v ∈ Icc a c, A.pos v ∉ others) ∧
          joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (θ i)) (H \ ⋃ l, seen l ω)
            (A.piece a c) := by
  have key := ae_all_iff.2 fun i => union_follows_ray_closed P k b h hk hb hgff hlaw (z i) (θ i)
    (γ i) (hγ i) zs (C (.inr i)) hzs (fun n => hC (.inr i) n)
  filter_upwards [key] with ω hω j i hj hown hsub
  intro A others t hρt hoff
  have hF : IsClosed others := isClosed_iUnion_of_finite fun l =>
    isClosed_iUnion_of_finite fun _ => hcl l ω
  have hrest : H \ ⋃ l, seen l ω = H \ (others ∪ closure (A.pos '' (A.I ∩ Iic (ρ j ω)))) := by
    rw [← others_union_own ξ (fun l => seen l ω) j hsub, hown]
    rfl
  rw [hrest, hj]
  exact hω i (ρ j ω) others hF t hρt hoff

/-- **A boundary line past its last stop**, beside closed traces. -/
theorem full_follows_line (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (b : Steps)
    (h : Ω → HField) (hk : flowing k) (hb : b.valid) (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (θ : Fin q → ℝ) (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞)
    (seen : Fin N → Ω → Set ℂ) (hcl : ∀ j ω, IsClosed (seen j ω))
    (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray) (hzs : denseList hWin zs)
    (hC : ∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) :
    ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → seen j ω = lineSeen (η i) (σ j) ω →
      (∀ l, ξ l = ξ j → seen l ω ⊆ seen j ω) →
      let others := ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
      ∀ t : ℝ≥0, σ j ω < t → (t : ℝ≥0∞) < ζ i ω →
        (∀ v : ℝ≥0, σ j ω < v → v ≤ t → η i ω v ∈ H ∧ η i ω v ∉ others) →
        ∃ n, ∃ a c : ℝ≥0, σ j ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
          (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ others) ∧
          joinedBy (Passage.ray hWin (zs n) (C (ξ j) n ω) k (φ i)) (H \ ⋃ l, seen l ω)
            (linePiece (η i ω) a c) := by
  have key := ae_all_iff.2 fun i => union_follows_line_closed_of coverShared_holds P k b h hk hb
    hlaw (x i) (φ i) (η i) (ζ i) (hη i) zs (C (.inl i)) hzs (fun n => hC (.inl i) n)
  filter_upwards [key] with ω hω j i hj hown hsub
  intro others t hσt htζ hoff
  have hF : IsClosed others := isClosed_iUnion_of_finite fun l =>
    isClosed_iUnion_of_finite fun _ => hcl l ω
  have hrest : H \ ⋃ l, seen l ω
      = H \ (others ∪ closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω})) := by
    rw [← others_union_own ξ (fun l => seen l ω) j hsub, hown]
    rfl
  rw [hrest, hj]
  exact hω i (σ j ω) others hF t hσt htζ hoff

/-- **An interior line up to its first contact** with closed traces. It applies to every line, with a
stop or without. -/
theorem full_follows_unstopped (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (b : Steps)
    (h : Ω → HField) (hk : flowing k) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ) (γ : Fin q → Ω → Ray)
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (seen : Fin N → Ω → Set ℂ) (hcl : ∀ j ω, IsClosed (seen j ω))
    (zs : ℕ → ℂ) (C : Fin p ⊕ Fin q → ℕ → Ω → Ray) (hzs : denseList hWin zs)
    (hC : ∀ l n, RaySample (.proper hWin b.mean) (.flow k 0 0) P (zs n) (Sum.elim φ θ l) h (C l n)) :
    ∀ᵐ ω ∂P, ∀ i : Fin q,
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      let all := ⋃ j, seen j ω
      ∀ t ∈ A.I, (∀ v ∈ A.I, v ≤ t → A.pos v ∉ all) →
        ∃ n a c, a < t ∧ t < c ∧ Icc a c ⊆ A.I ∧ (∀ v ∈ Icc a c, A.pos v ∉ all) ∧
          joinedBy (Passage.ray hWin (zs n) (C (.inr i) n ω) k (θ i)) (H \ all) (A.piece a c) := by
  have key := ae_all_iff.2 fun i => union_follows_ray_closed P k b h hk hb hgff hlaw (z i) (θ i)
    (γ i) (hγ i) zs (C (.inr i)) hzs (fun n => hC (.inr i) n)
  filter_upwards [key] with ω hω i
  intro A all t ht hoff
  have hF : IsClosed all := isClosed_iUnion_of_finite fun j => hcl j ω
  have hdown : ∀ v ≤ t, v ∈ A.I := fun v hv => by
    obtain ⟨n, hn⟩ : Ray.live (around hWin (z i)) (γ i ω) t := ht
    exact ⟨n, le_trans hv hn⟩
  obtain ⟨n, a, c, -, hat, htc, hI, hoff', s, u, hsu, hsI, hsZ, hpiece⟩ :=
    hω i (t - 1) all hF t (by linarith)
      (fun v hv => ⟨hdown v hv.2, hoff v (hdown v hv.2) hv.2⟩)
  exact ⟨n, a, c, hat, htc, hI, hoff', s, u, hsu, hsI,
    fun v hv hvs => ⟨(hsZ v hv hvs).1, fun hm => (hsZ v hv hvs).2 (Or.inl hm)⟩, hpiece⟩

end IGBlueprint.PrintedIV
