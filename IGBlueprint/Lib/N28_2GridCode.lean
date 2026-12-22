import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.RationalBallCover

/-! A compact part of a connected window lies in one of countably many observations. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

theorem grid_points (c : Code) : points (grid c) = N14_1.ballsU c := by
  have h1 : (⋃ t ∈ c, Metric.ball ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I) (t.2.2 : ℝ)) =
      N14_1.ballsU c := by
    simp only [N14_1.ballsU, N14_1.ctr, Complex.ofReal_ratCast]
  have h2 : IsOpen (N14_1.ballsU c) := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  show interior _ = _
  rw [h1, h2.interior_eq]

theorem compact_hull {K Ω : Set ℂ} (hK : IsCompact K) (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hKΩ : K ⊆ Ω) :
    ∃ K', K ⊆ K' ∧ IsCompact K' ∧ IsPreconnected K' ∧ K'.Nonempty ∧ K' ⊆ Ω := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  have hp := hΩ.isConnected_iff_isPathConnected.1 hc
  have key : ∀ w ∈ K, ∃ A : Set ℂ, A ∈ 𝓝 w ∧ IsCompact A ∧ IsPreconnected A ∧ x₀ ∈ A ∧
      A ⊆ Ω := by
    intro w hw
    have hj := hp.joinedIn x₀ hx₀ w (hKΩ hw)
    obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds (hKΩ hw))
    refine ⟨range hj.somePath ∪ Metric.closedBall w r,
      mem_of_superset (Metric.closedBall_mem_nhds w hr) subset_union_right,
      (isCompact_range hj.somePath.continuous).union (isCompact_closedBall w r), ?_,
      Or.inl ⟨0, hj.somePath.source⟩, union_subset ?_ hb⟩
    · exact IsPreconnected.union w ⟨1, hj.somePath.target⟩ (Metric.mem_closedBall_self hr.le)
        (isPreconnected_range hj.somePath.continuous) (convex_closedBall w r).isPreconnected
    · rintro _ ⟨t, rfl⟩
      exact hj.somePath_mem t
  choose! A hA using key
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover A fun w hw => (hA w hw).1
  refine ⟨{x₀} ∪ ⋃ w ∈ t, A w, ht.trans subset_union_right,
    isCompact_singleton.union (t.isCompact_biUnion fun w hw => (hA w (htK w hw)).2.1), ?_,
    ⟨x₀, Or.inl rfl⟩, union_subset (singleton_subset_iff.2 hx₀)
      (iUnion₂_subset fun w hw => (hA w (htK w hw)).2.2.2.2)⟩
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  rcases hy with hy | hy
  · exact ⟨{x₀}, subset_union_left, rfl, hy, isPreconnected_singleton⟩
  · obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hy
    have h := (hA w (htK w hw)).2.2
    exact ⟨A w, (subset_biUnion_of_mem (u := A) hw).trans subset_union_right, h.2.1, hyw, h.1⟩

theorem shrink {O : Window} {K : Set ℂ} (hO : IsConnected (points O)) (hK : IsCompact K)
    (hKO : K ⊆ points O) :
    ∃ c : Code, K ⊆ points (grid c) ∧ IsConnected (points (grid c)) ∧
      insideCompactly (grid c) O := by
  obtain ⟨K', hKK, hc, hp, hn, hO'⟩ := compact_hull hK O.isOpen hO hKO
  obtain ⟨c, h1, h2, h3⟩ := N14_1.exists_ballsU_cover hc hp hn O.isOpen hO'
  have hCc : IsCompact (⋃ b ∈ c, Metric.closedBall (N14_1.ctr b) (b.2.2 : ℝ)) :=
    c.isCompact_biUnion fun b _ => isCompact_closedBall _ _
  have hcl : closure (points (grid c)) ⊆
      ⋃ b ∈ c, Metric.closedBall (N14_1.ctr b) (b.2.2 : ℝ) := by
    rw [grid_points]
    exact closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall) hCc.isClosed
  refine ⟨c, ?_, ?_, hCc.of_isClosed_subset isClosed_closure hcl,
    hcl.trans (iUnion₂_subset h3)⟩
  · rw [grid_points]
    exact hKK.trans h1
  · rw [grid_points]
    exact ⟨hn.mono h1, h2⟩

end IGBlueprint.Lib.N28_2
