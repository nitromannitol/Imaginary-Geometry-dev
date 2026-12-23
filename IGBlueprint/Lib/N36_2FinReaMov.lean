import IGBlueprint.Lib.N36_2FinReaCel

/-!
# Node 36.2, step `RealizeStep`: from the chosen disk to each scaled disk

`uns_move`: the fields of two disks with the same window differ by a multiple of the period. `trv_move`: the contours are the same.
`launch_move`: the curve of a travel disk does not depend on the multiple. `reach_all`: the first clause of `Graft.realizes`.
`once_all`: a fixed point is visited once, in each disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical unitInterval

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 Open34_4)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)

section Det

variable {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ} {l l' : Lens}

/-- **The fields of two disks with the same window.** -/
theorem uns_move (hk : flowing k) (G : Geo k q L R c) (h : Fit k (L i) (R i) l) (h' : Fit k (L i) (R i) l')
    (hw : l.window (q i) = l'.window (q i)) (s : PlaneField) : fieldCongr (sd k).r (l'.unsigned k (q i) s) (l.unsigned k (q i) s) := by
  obtain ⟨h1, -, n, hn⟩ := lens_same G h h' hw
  have hv' := fit_valid h'
  have hr : (sd k).r = chi k * (2 * π) := by
    have h2 := (N34_5FinDsk.seed_flow k hk.1).1
    have h3 : (Seed.flow k 0 0).A = (Seed.flow k 0 0).r / fullTurn - chi k := rfl
    rw [h3] at h2
    have h4 : fullTurn = 2 * π := rfl
    have hpi := Real.pi_pos
    rw [h4, sub_eq_zero, div_eq_iff (by positivity)] at h2
    exact h2
  refine ⟨-n, ?_⟩
  rw [uns_eq hk.1 (fit_valid h) (prj_bij G h).injOn, uns_eq hk.1 hv' (prj_bij G h').injOn]
  have d1 : DifferentiableOn ℂ (prj l' (q i)) (points hWin) := (prj_diff hv').add_const _
  have d2 : InjOn (prj l' (q i)) (points hWin) := fun x hx y hy e => (prj_bij G h').injOn hx hy (add_right_cancel e)
  have d3 : ContinuousOn (fun ζ => -chi k * arl l' ζ) (points hWin) := continuousOn_const.mul (arl_spec hv' (q i)).1
  rw [← N28_2P3.pullAdd_const d1 d2 (fun _ _ => mem_univ _) d3]
  refine N14_1.pullAdd_congrOn (V := hWin) (fun ζ hζ => ?_) (fun ζ hζ => ?_) s
  · show l.project ζ + q i = l'.project ζ + q i
    rw [h1 hζ]
  · show -chi k * arl l ζ = -chi k * arl l' ζ + ((-n : ℤ) : ℝ) * (sd k).r
    rw [hn ζ hζ, hr]; push_cast; ring

/-- **The contours in two disks with the same window.** -/
theorem trv_move (G : Geo k q L R c) (h : Fit k (L i) (R i) l) (h' : Fit k (L i) (R i) l')
    (hw : l.window (q i) = l'.window (q i)) (a : Curve) : l.traversalOf (q i) a = l'.traversalOf (q i) a := by
  obtain ⟨-, h1, -⟩ := lens_same G h h' hw
  unfold Lens.traversalOf
  congr 1
  funext b
  refine propext (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun ht => ?_)
  have e1 : b.map (l.chartAt (q i)) = b.map (l'.chartAt (q i)) := N17_2Chart.map_congr ht.subset h1
  have e2 : l.block (q i) a = l'.block (q i) a := by unfold Lens.block Lens.hits; rw [hw]
  rw [e1, e2]

/-- The curve of a travel disk depends on the field up to the period only. -/
theorem launch_move {B : TravelDisk} (hB : B.allowed hWin) (θ : ℝ) (x : ℂ) {g g' : HField} (h : fieldCongr (sd k).r g g') :
    B.launch k θ x g = B.launch k θ x g' := by
  obtain ⟨hr, -, -, hO⟩ := hB
  have hc : ∀ v ∈ points B.collar, v ∈ points hWin := fun v hv => (hO (subset_closure (by
    have h1 : insideCompactly (ballWin B.z (2 * B.r)) (ballWin B.z (3 * B.r)) := N28_2Fin.inside_disc (by linarith)
    exact h1.2 (subset_closure hv)))).1
  have e : reduceField (sd k).r (moveField (around B.collar x) x (θ * chi k) g) =
      reduceField (sd k).r (moveField (around B.collar x) x (θ * chi k) g') :=
    N29_12Fin.fc_move (fun v hv => hc _ (N25_1Fin.mem_around.1 hv)) h
  exact congrArg (fun s => (B.graph k x s).map (translate x)) e

end Det

/-- A rational travel disk. -/
def tdk (t : ℚ × ℚ × ℚ) : TravelDisk := ⟨(t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I, t.2.2⟩

/-- **A small travel disk** at a point of the half-plane. -/
theorem exists_tdk {x : ℂ} (hx : x ∈ H) {δ : ℝ} (hδ : 0 < δ) : ∃ t, (tdk t).allowed hWin ∧ x ∈ points (tdk t).inside ∧ (tdk t).r < δ := by
  have hx' : 0 < x.im := hx
  obtain ⟨r, r0, r1⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (x.im / 8) by positivity)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast r0
  have hr1 := r1.trans_le (min_le_left _ _)
  have hr2 := r1.trans_le (min_le_right _ _)
  obtain ⟨a, a0, a1⟩ := exists_rat_btwn (show x.re - r / 2 < x.re by linarith)
  obtain ⟨b, b0, b1⟩ := exists_rat_btwn (show x.im - r / 2 < x.im by linarith)
  set z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I with hz
  have zr : z.re = a := by simp [hz]
  have zi : z.im = b := by simp [hz]
  have hd : ‖x - z‖ < r := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, zr, zi, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  refine ⟨(a, b, r), ⟨hr0, ⟨a, b, rfl⟩, ⟨r, rfl⟩, ?_⟩, ?_, hr1⟩
  · intro v hv
    have h1 : v ∈ Metric.closedBall z (3 * r) := by
      have h2 : closure (points (ballWin z (3 * r))) ⊆ Metric.closedBall z (3 * r) :=
        closure_minimal (interior_subset.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
      exact h2 hv
    rw [Metric.mem_closedBall, Complex.dist_eq] at h1
    have h3 := (Complex.abs_im_le_norm (v - z)).trans h1
    rw [Complex.sub_im, zi, abs_le] at h3
    have h4 : 0 < v.im := by linarith [h3.1]
    exact ⟨h4, fun h => by rw [mem_singleton_iff] at h; rw [h] at h4; exact lt_irrefl _ h4⟩
  · show x ∈ interior (Metric.ball z r)
    rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, Complex.dist_eq]
    exact hd

end IGBlueprint.Lib.N36_2Fin
