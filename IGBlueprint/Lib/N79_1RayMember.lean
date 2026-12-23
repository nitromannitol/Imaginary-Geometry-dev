import IGBlueprint.S28Graph
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N22_1AdmissibleBall

/-!
The local ray of node 79.1 exists and is unique almost everywhere. A member is a measurable function of the field in a
middle disc which gives the ray from a point up to its first exit from a smaller disc, under the flow seed with the zero
mean on the larger disc. It comes from 22.1 and the plane graph property of 28.3. 28.3 is proved modulo named external
results (Yu, Proposition 2.1; Wang and Wu, two level lines), and so is `ray_member`. The statements are written in the coordinate centred at the
starting point, with the three discs centred at one point `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1

open IGBlueprint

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
  refine ⟨⟨⟨0, by rw [points_disc]; exact h0⟩, N22_1.zbAdmissible_of_disjoint_ball one_pos hfar⟩, ?_, ?_, ?_, ?_⟩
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

theorem flow_zero {q : ℝ} (hq : flowing q) : -chi q < (0 : ℝ) := by
  have h1 : 0 < Real.sqrt q := Real.sqrt_pos.2 hq.1
  have h2 : Real.sqrt q < 2 := by
    rw [Real.sqrt_lt' two_pos]
    linarith [hq.2]
  have h3 : 0 < chi q := by
    have h4 : Real.sqrt q / 2 < 2 / Real.sqrt q := by
      rw [div_lt_div_iff₀ two_pos h1]
      nlinarith
    change 0 < 2 / Real.sqrt q - Real.sqrt q / 2
    linarith
  linarith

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
    (((n22_1 _ (around U z) (fun _ => 0) (N28_3.flow_good q 0 0 hq (flow_zero hq)) hpr).1 _ hVU).2.2
      _ hOU hVO).2 hg
  exact ⟨fun h => f (reduceField _ h), hf.comp (fun _ hs => hs), hpr, hae⟩

/-- **A member.** The plane graph property is 28.3, so this rests on the external results which 28.3 cites. -/
theorem ray_member (q : ℝ) (hq : flowing q) (c z : ℂ) {d e ε : ℝ} (hz : z ∈ ball c d) (h1 : d < e) (h2 : e < ε) :
    let V := win (ball c d)
    let O := win (ball c e)
    let U := win (ball c ε)
    ∃ F : Fld (around O z) → Curve, Measurable F ∧ properData (around U z) (fun _ => 0) ∧
      ∀ᵐ x ∂exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z),
        F (restrictField (around O z) x.2) = x.1.exitPath (around V z) :=
  ray_member_of_planeGraph q hq (n28_3 q 0 0 hq (flow_zero hq)).2.2.1 c z hz h1 h2

/-- **Uniqueness.** Two members agree almost everywhere for the law of the data, and so for every law which is
absolutely continuous with respect to it. -/
theorem ray_unique {X : Type*} [MeasurableSpace X] (J : Measure X) (g : X → Curve) {Y : Type*} [MeasurableSpace Y]
    (R : X → Y) (hR : AEMeasurable R J) (F F' : Y → Curve) (hF : Measurable F) (hF' : Measurable F')
    (h : ∀ᵐ x ∂J, F (R x) = g x) (h' : ∀ᵐ x ∂J, F' (R x) = g x) (Q : Measure Y) (hQ : Q ≪ J.map R) :
    F =ᵐ[Q] F' := by
  refine hQ.ae_eq ?_
  change ∀ᵐ y ∂J.map R, F y = F' y
  rw [ae_map_iff hR (measurableSet_eq_fun hF hF')]
  filter_upwards [h, h'] with x hx hx'
  rw [hx, hx']

/-- The uniqueness for the local ray itself. -/
theorem ray_unique_disc (q : ℝ) (V O U : Window) (z : ℂ) (F F' : Fld (around O z) → Curve)
    (hR : AEMeasurable (fun x : ExitPair (around U z) => restrictField (around O z) x.2)
      (exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z)))
    (hF : Measurable F) (hF' : Measurable F')
    (h : ∀ᵐ x ∂exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z),
      F (restrictField (around O z) x.2) = x.1.exitPath (around V z))
    (h' : ∀ᵐ x ∂exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z),
      F' (restrictField (around O z) x.2) = x.1.exitPath (around V z))
    (Q : Measure (Fld (around O z)))
    (hQ : Q ≪ (exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z)).map
      (fun x => restrictField (around O z) x.2)) : F =ᵐ[Q] F' :=
  ray_unique _ _ _ hR F F' hF hF' h h' Q hQ

end IGBlueprint.Lib.N79_1
