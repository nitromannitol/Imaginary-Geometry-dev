import IGBlueprint.Lib.N28_2RecruitReference
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N25_2Harm

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Disks from any prescribed dense list and rational positive
radii form a buffered neighborhood basis in the physical window. -/
theorem exists_buffered_list_disk {U : Window} {z : ℕ → ℂ}
    (hz : denseList U z) {x : ℂ} (hx : x ∈ points U) {A : Set ℂ} (hA : A ∈ 𝓝 x) :
    ∃ i : ℕ, ∃ r : ℚ, 0 < r ∧ x ∈ ball (z i) (r : ℝ) ∧
      closedBall (z i) (r : ℝ) ⊆ A ∩ points U := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hA (U.isOpen.mem_nhds hx))
  have hx' := hz.2 hx
  obtain ⟨y,hy,⟨i,rfl⟩⟩ := mem_closure_iff.1 hx' (ball x (δ/4)) isOpen_ball (mem_ball_self (by positivity))
  obtain ⟨r,hr₀,hr₁⟩ := exists_rat_btwn (show δ/4 < δ/2 by linarith)
  have hr : 0 < (r : ℝ) := (by positivity : 0<δ/4).trans hr₀
  refine ⟨i,r,by exact_mod_cast hr,?_,?_⟩
  · rw [mem_ball,dist_comm]
    exact (mem_ball.1 hy).trans hr₀
  · intro w hw
    apply hball
    rw [mem_ball]
    exact (dist_triangle w (z i) x).trans_lt (by linarith [mem_closedBall.1 hw,mem_ball.1 hy])

/-- A pair of canonical logarithm sheets and the prescribed dense-list
disk basis give countably many deterministic marked observation
windows, sufficient at every nonzero lifted physical point. -/
theorem exists_countable_marked_window {U : Window} {z : ℕ → ℂ}
    (hz : denseList U z) {w : ℂ} (hw : Complex.exp w ∈ points U) :
    ∃ i : ℕ, ∃ r : ℚ, ∃ b : Fin 2, ∃ j : ℤ,
      let V := ballWin (z i) (r : ℝ)
      let l := N29_1.sheetAt b j
      0 < r ∧ Complex.exp w ∈ points V ∧ Greenian V ∧ IsConnected (points V) ∧
      insideCompactly V U ∧ l.z = 0 ∧ l.«over» V ∧ l.log (Complex.exp w) = w := by
  obtain ⟨b,j,hb,hlog⟩ := N29_1.exists_sheet (Complex.exp_ne_zero w)
  obtain ⟨i,r,hr,hmem,hsub⟩ := exists_buffered_list_disk hz hw
    ((N29_1.sheetWin b).isOpen.mem_nhds hb)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let V := ballWin (z i) (r : ℝ)
  have hV : points V = ball (z i) (r : ℝ) := N25_2.points_ballWin _ _
  have hvc : closure (points V) = closedBall (z i) (r : ℝ) := by rw [hV,closure_ball _ hr'.ne']
  have hVU : insideCompactly V U := ⟨hvc.symm ▸ isCompact_closedBall _ _,by rw [hvc]; exact hsub.trans inter_subset_right⟩
  have hVS : V ≤ N29_1.sheetWin b := fun x hx => (hsub (ball_subset_closedBall (hV ▸ hx))).1
  have hSheet := N29_1.sheetAt_over b j
  have hmemV : Complex.exp w ∈ points V := hV.symm ▸ hmem
  refine ⟨i,r,b,j,hr,hmemV,⟨⟨_,hmemV⟩,zbAdmissible_of_isBounded (hV.symm ▸ isBounded_ball)⟩,
    (hV.symm ▸ (convex_ball (z i) (r : ℝ)).isConnected ⟨z i,mem_ball_self hr'⟩),hVU,rfl,?_,hlog⟩
  exact ⟨hSheet.1.mono hVS,fun x hx => hSheet.2 x (hVS hx)⟩

end IGBlueprint.Lib.N28_2
