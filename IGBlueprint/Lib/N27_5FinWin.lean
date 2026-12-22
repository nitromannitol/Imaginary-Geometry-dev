import IGBlueprint.Lib.N27_5FinRegion
import IGBlueprint.Lib.N27_5FinLoc

/-!
# Node 27.5: countably many windows around arcs

`discs F`: a finite union of rational discs. Between a compact connected set and an open neighborhood there are
two of them, connected and one compactly inside the other (`exists_discs`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- A finite union of rational discs. -/
def discs (F : Finset ((ℚ × ℚ) × ℚ)) : Set ℂ := ⋃ c ∈ F, ball (ratC c.1) c.2

theorem isOpen_discs (F : Finset ((ℚ × ℚ) × ℚ)) : IsOpen (discs F) := isOpen_biUnion fun _ _ => isOpen_ball

theorem points_discs (F : Finset ((ℚ × ℚ) × ℚ)) : points (win (discs F)) = discs F := (isOpen_discs F).interior_eq

theorem bounded_discs (F : Finset ((ℚ × ℚ) × ℚ)) : Bornology.IsBounded (discs F) :=
  (Bornology.isBounded_biUnion_finset F).2 fun _ _ => isBounded_ball

theorem exists_discs_one {A U : Set ℂ} (hA : IsCompact A) (hAc : IsConnected A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ F, A ⊆ discs F ∧ IsConnected (discs F) ∧ closure (discs F) ⊆ U := by
  classical
  have h1 : ∀ x ∈ A, ∃ c : (ℚ × ℚ) × ℚ, closure (ball (ratC c.1) c.2) ⊆ U ∧ x ∈ ball (ratC c.1) c.2 := by
    intro x hx
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hU x (hAU hx)
    obtain ⟨q, ρ, -, h3, -, h4⟩ := exists_ratball (O := ball x (ε / 2)) isOpen_ball
      (mem_ball_self (by linarith)) (z := x + 1) (by simp)
    exact ⟨(q, ρ), (closure_mono h3).trans ((closure_ball_subset_closedBall).trans
      ((closedBall_subset_ball (by linarith)).trans h2)), h4⟩
  choose! c hc1 hc2 using h1
  obtain ⟨t, ht, htc⟩ := hA.elim_nhds_subcover (fun x => ball (ratC (c x).1) (c x).2)
    (fun x hx => isOpen_ball.mem_nhds (hc2 x hx))
  have hAd : A ⊆ discs (t.image c) := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htc hx)
    exact mem_iUnion₂.2 ⟨c y, Finset.mem_image_of_mem _ hy, hxy⟩
  have e : discs (t.image c) = ⋃ x : t, (A ∪ ball (ratC (c x).1) (c x).2) := by
    refine Subset.antisymm (iUnion₂_subset fun d hd => ?_) (iUnion_subset fun x => union_subset hAd ?_)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hd
      exact subset_iUnion_of_subset ⟨y, hy⟩ subset_union_right
    · exact fun w hw => mem_iUnion₂.2 ⟨c x, Finset.mem_image_of_mem _ x.2, hw⟩
  obtain ⟨a, ha⟩ := hAc.nonempty
  refine ⟨t.image c, hAd, ⟨⟨a, hAd ha⟩, ?_⟩, ?_⟩
  · rw [e]
    refine isPreconnected_iUnion ⟨a, mem_iInter.2 fun x => Or.inl ha⟩ fun x => ?_
    exact hAc.isPreconnected.union x.1 (ht x.1 x.2) (hc2 _ (ht x.1 x.2)) (convex_ball _ _).isPreconnected
  · unfold discs
    rw [Finset.closure_biUnion]
    refine iUnion₂_subset fun d hd => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hd
    exact hc1 y (ht y hy)

/-- A pair of windows for local readings. -/
structure Wpair (B O : Window) : Prop where
  conn : IsConnected (points B)
  inside : insideCompactly B O
  bdd : IsCompact (closure (points O))
  connO : IsConnected (points O)

theorem Wpair.obs {B O : Window} (h : Wpair B O) {z : ℂ} (hz : z ∈ points B) : Obs z B O :=
  ⟨hz, h.conn, h.inside, h.bdd, h.connO⟩

/-- **Windows around arcs.** -/
theorem exists_discs {A U : Set ℂ} (hA : IsCompact A) (hAc : IsConnected A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ F F', A ⊆ discs F ∧ Wpair (win (discs F)) (win (discs F')) ∧ closure (discs F') ⊆ U := by
  obtain ⟨F, h1, h2, h3⟩ := exists_discs_one hA hAc hU hAU
  have hc : ∀ F, IsCompact (closure (discs F)) := fun F => (bounded_discs F).isCompact_closure
  obtain ⟨F', h4, h5, h6⟩ := exists_discs_one (hc F) h2.closure hU h3
  refine ⟨F, F', h1, ⟨?_, ?_, ?_, ?_⟩, h6⟩
  · rwa [points_discs]
  · refine ⟨?_, ?_⟩
    · rw [points_discs]; exact hc F
    · rw [points_discs, points_discs]; exact h4
  · rw [points_discs]; exact hc F'
  · rwa [points_discs]

end IGBlueprint.Lib.N27_5Fin
