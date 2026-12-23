import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Node 37.4: separation in an open set

`sep`: let `X` be a compact subset of the open set `U` and let `Z` be closed relative to `U`, with `X ∩ Z` connected. Two points which are
neither separated by `X` in the plane nor by `Z` in `U` are not separated by `X ∪ Z` in `U`. This is Janiszewski's theorem.
-/

set_option autoImplicit false

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N37_4Fin

/-- **Separation in an open set.** -/
theorem sep {U X Z : Set ℂ} (hX : IsCompact X) (hXU : X ⊆ U) (hZ : IsClosed (Uᶜ ∪ Z)) (hXZ : IsPreconnected (X ∩ Z)) {z w : ℂ}
    (h1 : w ∈ connectedComponentIn Xᶜ z) (h2 : w ∈ connectedComponentIn (U \ Z) z) :
    w ∈ connectedComponentIn (U \ (X ∪ Z)) z := by
  have e0 : (Uᶜ ∪ Z)ᶜ = U \ Z := by rw [compl_union, compl_compl, diff_eq]
  have hop : IsOpen (U \ Z) := e0 ▸ hZ.isOpen_compl
  have hz2 : z ∈ U \ Z := connectedComponentIn_nonempty_iff.1 ⟨w, h2⟩
  have hw2 : w ∈ U \ Z := connectedComponentIn_subset _ _ h2
  have hz1 : z ∈ Xᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, h1⟩
  have hw1 : w ∈ Xᶜ := connectedComponentIn_subset _ _ h1
  have hc : IsPathConnected (connectedComponentIn (U \ Z) z) :=
    (hop.connectedComponentIn.isConnected_iff_isPathConnected).1 (isConnected_connectedComponentIn_iff.2 hz2)
  obtain ⟨c, hcm⟩ := hc.joinedIn z (mem_connectedComponentIn hz2) w h2
  have hcU : range c ⊆ U \ Z := by
    rintro _ ⟨t, rfl⟩; exact connectedComponentIn_subset _ _ (hcm t)
  have hcc : IsCompact (range c) := isCompact_range c.continuous
  obtain ⟨R, hR⟩ := (hX.union hcc).isBounded.subset_ball 0
  set B : Set ℂ := closedBall 0 R ∩ (Uᶜ ∪ Z) ∪ sphere 0 R with hB
  have hBc : IsCompact B := ((isCompact_closedBall 0 R).inter_right hZ).union (isCompact_sphere 0 R)
  have hoff : ∀ y ∈ ball (0 : ℂ) R, y ∉ sphere (0 : ℂ) R := fun y hy h => (mem_ball.1 hy).ne (mem_sphere.1 h)
  have hXB : X ∩ B = X ∩ Z := by
    ext y
    constructor
    · rintro ⟨hy, ⟨-, h | h⟩ | h⟩
      · exact absurd (hXU hy) h
      · exact ⟨hy, h⟩
      · exact absurd h (hoff y (hR (Or.inl hy)))
    · rintro ⟨hy, h⟩
      exact ⟨hy, Or.inl ⟨ball_subset_closedBall (hR (Or.inl hy)), Or.inr h⟩⟩
  have hcB : range c ⊆ Bᶜ := by
    rintro y hy (⟨-, h | h⟩ | h)
    · exact h (hcU hy).1
    · exact (hcU hy).2 h
    · exact hoff y (hR (Or.inr hy)) h
  have hzc : z ∈ range c := ⟨0, c.source⟩
  have hwc : w ∈ range c := ⟨1, c.target⟩
  have h3 : w ∈ connectedComponentIn Bᶜ z :=
    (isPreconnected_range c.continuous).subset_connectedComponentIn hzc hcB hwc
  have h4 := QuantumZipper.CA.Topo.janiszewski hX hBc (hXB ▸ hXZ) (fun h => h.elim hz1 (hcB hzc)) (fun h => h.elim hw1 (hcB hwc)) h1 h3
  have h5 : connectedComponentIn (X ∪ B)ᶜ z ⊆ ball 0 R := by
    have hs : connectedComponentIn (X ∪ B)ᶜ z ⊆ ball (0 : ℂ) R ∪ (closedBall (0 : ℂ) R)ᶜ := by
      intro y hy
      have hy' := connectedComponentIn_subset _ _ hy
      rcases lt_trichotomy (dist y 0) R with h | h | h
      · exact Or.inl h
      · exact absurd (Or.inr (Or.inr h)) hy'
      · exact Or.inr fun h' => absurd (mem_closedBall.1 h') (not_le.2 h)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl ?_ hs
      ⟨z, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, h4⟩), hR (Or.inr hzc)⟩
    exact disjoint_left.2 fun y hy h => h (ball_subset_closedBall hy)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, h4⟩)) (fun y hy => ?_) h4
  have hy' := connectedComponentIn_subset _ _ hy
  have hyb := h5 hy
  have hyn : y ∉ Uᶜ ∪ Z := fun h => hy' (Or.inr (Or.inl ⟨ball_subset_closedBall hyb, h⟩))
  refine ⟨by_contra fun h => hyn (Or.inl h), ?_⟩
  rintro (h | h)
  · exact hy' (Or.inl h)
  · exact hyn (Or.inr h)

end IGBlueprint.Lib.N37_4Fin
