import IGBlueprint.S22
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N22_1AdmissibleBall

/-! A measurable version of the exit path from a point of a small disc, from the plane graph property of the flow seed. -/

namespace IGBlueprint.Lib.N79_1RayMember
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N21_3
open scoped NNReal ENNReal Real Classical

/-- A disc, read in the coordinate centred at `z`. -/
theorem around_disc (c z : ℂ) (r : ℝ) : around (win (ball c r)) z = win (ball (c-z) r) := by
  have hp : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq
  have ht : win (ball c r) ≠ ⊤ := by
    intro h
    have h1 : points (win (ball c r)) = univ := by rw [h]; rfl
    rw [hp] at h1
    have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  rw [around, ite_eq_right ht, hp]
  congr 1
  ext w
  simp [mem_ball, dist_eq_norm, sub_sub_eq_add_sub]

theorem points_disc (c : ℂ) (r : ℝ) : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq

/-- Two discs about one point. -/
theorem disc_compactly (c : ℂ) {d e : ℝ} (hd : 0 < d) (h : d < e) :
    insideCompactly (win (ball c d)) (win (ball c e)) := by
  unfold insideCompactly
  rw [points_disc, points_disc, closure_ball c hd.ne']
  exact ⟨isCompact_closedBall c d, closedBall_subset_ball h⟩

theorem disc_exitWindow {c : ℂ} {d e : ℝ} (h0 : (0 : ℂ) ∈ ball c d) (h : d < e) :
    exitWindow (win (ball c d)) (win (ball c e)) := by
  have hd : 0 < d := pos_of_mem_ball h0
  refine ⟨by rw [points_disc]; exact h0, ?_, disc_compactly c hd h⟩
  rw [points_disc]
  exact (convex_ball c d).isConnected ⟨0,h0⟩

theorem disc_properData {c : ℂ} {r : ℝ} (h0 : (0 : ℂ) ∈ ball c r) :
    properData (win (ball c r)) (fun _ => 0) := by
  have hr : 0 < r := pos_of_mem_ball h0
  have hfar : Disjoint (points (win (ball c r))) (ball (c+((2*r+1 : ℝ) : ℂ)) 1) := by
    rw [points_disc]
    refine ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨⟨⟨0, by rw [points_disc]; exact h0⟩, IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball one_pos hfar⟩, ?_, ?_, ?_, ?_⟩
  · rw [points_disc]
    exact (convex_ball c r).isConnected ⟨0,h0⟩
  · rw [points_disc]
    exact h0
  · intro h
    have h1 : points (win (ball c r)) = univ := by rw [h]; rfl
    rw [points_disc] at h1
    have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  · exact fun x _ => ⟨contDiffAt_const, Eventually.of_forall fun _ => by simp⟩

/-- **A member, from 22.1.** `V`, `O`, `U` are discs about `c` with radii `d < e < ε`, and `z` lies in the smallest one.
The one hypothesis is the plane graph property of the flow seed. -/
theorem ray_member_of_planeGraph (q : ℝ) (hq : flowing q) (hg : PlaneGraph (.flow q 0 0)) (c z : ℂ) {d e ε : ℝ}
    (hz : z ∈ ball c d) (h1 : d < e) (h2 : e < ε) :
    let V := win (ball c d)
    let O := win (ball c e)
    let U := win (ball c ε)
    ∃ F : Fld (around O z) → Curve, Measurable F ∧ properData (around U z) (fun _ => 0) ∧
      ∀ᵐ x ∂exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z),
        F (restrictField (around O z) x.2) = x.1.exitPath (around V z) := by
  intro V O U
  have h0 : (0 : ℂ) ∈ ball (c-z) d := by
    rw [mem_ball, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hz
    rwa [zero_sub, neg_sub]
  have hd : 0 < d := pos_of_mem_ball h0
  have hV : around V z = win (ball (c-z) d) := around_disc c z d
  have hO : around O z = win (ball (c-z) e) := around_disc c z e
  have hU : around U z = win (ball (c-z) ε) := around_disc c z ε
  have hpr : properData (around U z) (fun _ => 0) := by
    rw [hU]
    exact disc_properData (ball_subset_ball (h1.trans h2).le h0)
  have hVU : exitWindow (around V z) (around U z) := by
    rw [hV, hU]; exact disc_exitWindow h0 (h1.trans h2)
  have hOU : exitWindow (around O z) (around U z) := by
    rw [hO, hU]; exact disc_exitWindow (ball_subset_ball h1.le h0) h2
  have hVO : insideCompactly (around V z) (around O z) := by
    rw [hV, hO]; exact disc_compactly _ hd h1
  obtain ⟨_, f, hf, hae⟩ :=
    (((n22_1 _ (around U z) (fun _ => 0) (IGBlueprint.Lib.PlaneTurn.flow_good hq) hpr).1 _ hVU).2.2
      _ hOU hVO).2 hg
  exact ⟨fun h => f (reduceField _ h), hf.comp (fun _ hs => hs), hpr, hae⟩

end
end IGBlueprint.Lib.N79_1RayMember
