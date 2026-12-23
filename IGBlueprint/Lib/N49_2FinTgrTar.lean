import IGBlueprint.Lib.N49_2FinEnd
import IGBlueprint.Lib.N36_2FinTar

/-!
# Node 49.2, step `TargetR`: from a dense set of targets to each target

`branchR_end`: the branch of the root to a target ends there and is not there before (as `N36_2Fin.branch_end`, for the word of the root).
`targetR`: the deterministic part is `N36_2Fin.Setup.det`, which does not use the end of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (graph_end graph_end' radial_end inj_toHalf Prj Link Setup exists_link projects_iff)

variable {K : ℝ} {w : Word}

/-- **The branch to a target ends there** and is not there before. -/
theorem branchR_end (h : Open35_3) (hK : 4 < K) (hw : w.branching K) {v : Sph} (hv : v ∈ closure half) (hv0 : v ≠ pt 0) :
    ∀ᵐ g ∂w.field K, N36_2Fin.Ends (targetBranch K w v g) v := by
  have hK0 : 0 < K := by linarith
  obtain ⟨a1, a2, a3, -⟩ := h K w hK hw half (pt 0) pole id N17_2Close.stripChart_id
  by_cases hp : v = pole
  · subst hp
    filter_upwards [graph_end' hK0 hw.1 a1] with g hg
    unfold targetBranch
    rwa [ite_eq_right hv0, ite_eq_left rfl]
  by_cases hh : v ∈ half
  · obtain ⟨u, hu, rfl⟩ := hh
    obtain ⟨-, -, -, -, -, h1⟩ := (a2 u hu).1
    filter_upwards [h1] with g ⟨h2, h3, h4⟩
    unfold targetBranch
    rw [ite_eq_right hv0, ite_eq_right hp, ite_eq_left (show pt u ∈ half from ⟨u, hu, rfl⟩)]
    have h5 := (radial_end h2 h3 h4).map (N59_2Fin.continuous_diskToHalf u hu) (inj_toHalf hu)
    have h6 : diskToHalf u (pt 0) = pt u := by simp [diskToHalf, pt]
    rwa [h6] at h5
  · obtain ⟨z, rfl⟩ : ∃ z : ℂ, v = pt z := (OnePoint.ne_infty_iff_exists.1 hp).imp fun _ h => h.symm
    have hz : z.im = 0 := le_antisymm (not_lt.1 fun h' => hh ⟨z, h', rfl⟩) (N6_3Fin.closure_half_coe hv)
    set e := z.re with he
    have ez : pt z = realPt e := congrArg pt (Complex.ext (by simp [he]) (by simp [hz]))
    have he0 : e ≠ 0 := fun h' => hv0 (by rw [ez, h']; simp [realPt])
    obtain ⟨b1, b2, b3⟩ := a3 e he0
    have h1 := graph_end hK0 b1 b2
    have hc : Continuous (targetMap e) := N33_1Fin.continuous_targetMap he0
    have hi : Function.Injective (targetMap e) := by
      intro x y hxy
      have h2 := N33_1Fin.targetMap_inv (neg_ne_zero.2 he0)
      rw [neg_neg] at h2
      rw [← h2 x, ← h2 y, hxy]
    rw [← b3.2] at h1
    filter_upwards [ae_of_ae_map b3.1 h1] with g hg
    unfold targetBranch
    rw [ite_eq_right hv0, ite_eq_right hp, ite_eq_right hh]
    have h3 := N36_2Fin.Ends.map hg hc hi
    rw [ez]
    exact h3

/-- **The step `TargetR`.** -/
theorem targetR : TargetR := by
  intro h K s hK P φ hφ G hG S hSH hSc hS hp v hv
  set w := s.rootWord K
  have hw : w.branching K := (word_ok hK).1
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂w.field K, p g) → ∀ᵐ h ∂P, p (φ h) := fun {p} hp => by
    have h1 : ∀ᵐ g ∂P.map φ, p g := by rw [hφ.2]; exact hp
    exact ae_of_ae_map hφ.1 h1
  by_cases hv0 : v = pt 0
  · filter_upwards [hG] with g hg
    have e : targetBranch K w v (φ g) = Curve.const (pt 0) := by unfold targetBranch; rw [ite_eq_left hv0]
    rw [e, hv0]
    have h1 : pt 0 ∈ (G g).trace := by rw [hg.2.2.1, ← hv0]; exact hv
    refine ⟨h1, ?_⟩
    rw [ite_eq_left hg.1.symm]
  obtain ⟨-, -, -, a4⟩ := h K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id
  have hy0 : ∀ y ∈ S, pt y ≠ pt 0 := fun y hy e => by
    have h1 : (0 : ℝ) < y.im := hSH hy
    rw [OnePoint.coe_injective e] at h1; simp at h1
  have hyc : ∀ y ∈ S, pt y ∈ closure half := fun y hy => subset_closure ⟨y, hSH hy, rfl⟩
  by_cases hvS : ∃ y ∈ S, v = pt y
  · obtain ⟨y, hy, rfl⟩ := hvS
    filter_upwards [hp] with g hg using (hg y hy).1
  have hag : ∀ᵐ g ∂P, ∀ y ∈ S, (targetBranch K w v (φ g)).toSplit half v (pt y) =
      (targetBranch K w (pt y) (φ g)).toSplit half v (pt y) := by
    refine (ae_ball_iff hSc).2 fun y hy => ?_
    filter_upwards [pull (a4 v hv (pt y) (hyc y hy) fun e => hvS ⟨y, hy, e.symm⟩)] with g hg
    have h1 : (targetBranch K w v (φ g)).map id = _ := N1_1.map_id _
    have h2 : (targetBranch K w (pt y) (φ g)).map id = _ := N1_1.map_id _
    rw [h1, h2] at hg
    exact hg
  filter_upwards [hG, hp, hag, pull (branchR_end h hK.1 hw hv hv0)] with g ⟨g1, _, htr, h2⟩ h3 h4 h5
  have hst : (G g).run 0 = pt 0 := g1
  have hq : ∀ y, ∃ Q, y ∈ S → Prj (G g) (targetBranch K w (pt y) (φ g)) (pt y) ((G g).firstTime {pt y}) Q := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨Q, hQ⟩ := (projects_iff (by rw [htr]; exact hyc y hy) (by rw [g1]; exact hy0 y hy)).1 (h3 y hy).1
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hy⟩
  choose Qy hQy using hq
  have hl : ∀ y, ∃ σ σ', y ∈ S → Link (targetBranch K w v (φ g)) (targetBranch K w (pt y) (φ g)) v (pt y) σ σ' := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨σ, σ', hσ⟩ := exists_link (h4 y hy)
      exact ⟨σ, σ', fun _ => hσ⟩
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose σ σ' hσ using hl
  have hS' : Setup (G g) (targetBranch K w v (φ g)) (fun y => targetBranch K w (pt y) (φ g)) S v Qy σ σ' := by
    refine ⟨hst, htr, h2.2.trans (closure_mono ?_), hSH, hS, hv, hv0, hQy, hσ, h5.1, h5.2⟩
    rintro t ⟨w, hw, ht⟩
    have : t ∈ (G g).times (pt w) := by rw [ht]; rfl
    exact ⟨this.1, by rw [this.2]; exact ⟨w, hw, rfl⟩⟩
  exact (projects_iff (by rw [htr]; exact hv) (by rw [g1]; exact hv0)).2 hS'.det

end IGBlueprint.Lib.N49_2Fin
