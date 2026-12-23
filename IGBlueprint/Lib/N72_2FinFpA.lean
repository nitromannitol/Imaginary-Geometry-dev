import IGBlueprint.Lib.N72_2FinFoY
import IGBlueprint.Lib.N47_2FinRad

/-!
# Node 72.2, FollowStep: polygons in the free domain

`exists_polygon`: a polygon with vertices in a dense set which joins a point of an open connected set to infinity off a compact set.
`exists_window`: rational bounds of a window. `w_angle`: at an untouched time the free arc contains an angle of a given dense set.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

/-- **A polygon with vertices in a dense set, from a point of an open connected set to infinity.** -/
theorem exists_polygon {U Q A : Set ℂ} {R : ℝ} (hU : IsOpen U) (hUc : IsPreconnected U) (hUH : ∀ w ∈ U, 0 < w.im) (hQ : Dense Q)
    (hUA : Disjoint U A) (hR : ∀ w ∈ A, ‖w‖ ≤ R) {w₁ : ℂ} (hw₁ : w₁ ∈ U) (hR₁ : R < ‖w₁‖) {z : ℂ} (hz : z ∈ U) :
    ∃ l : List ℂ, (∀ q ∈ l, q ∈ Q ∧ 0 < q.im) ∧ Disjoint (chain z l) A := by
  set G : Set ℂ := {w | ∃ q : ℂ, ∃ l : List ℂ, ∃ δ > 0, (∀ x ∈ q :: l, x ∈ Q ∧ 0 < x.im) ∧ Disjoint (chain q l) A ∧ w ∈ ball q δ ∧
    ball q δ ⊆ U} with hG
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro w ⟨q, l, δ, hδ, h1, h2, h3, h4⟩
    filter_upwards [isOpen_ball.mem_nhds h3] with v hv using ⟨q, l, δ, hδ, h1, h2, hv, h4⟩
  have hbase : (U ∩ G).Nonempty := by
    have h1 : IsOpen (U ∩ {w : ℂ | R < ‖w‖}) := hU.inter (isOpen_lt continuous_const continuous_norm)
    obtain ⟨q, hq, hqQ⟩ := hQ.inter_open_nonempty _ h1 ⟨w₁, hw₁, hR₁⟩
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU q hq.1
    refine ⟨q, hq.1, q, [], δ, hδ, fun x hx => ?_, ?_, mem_ball_self hδ, hδU⟩
    · rw [List.mem_singleton.1 hx]; exact ⟨hqQ, hUH q hq.1⟩
    · rw [Set.disjoint_left]
      intro v hv hvA
      rw [chain_nil_eq] at hv
      have h2 := (ray_norm (hUH q hq.1) hv).2
      have h3 : R < ‖q‖ := hq.2
      linarith [hR v hvA]
  have hsub : U ⊆ G := by
    refine hUc.subset_of_closure_inter_subset hGo hbase ?_
    rintro w ⟨hw, hwU⟩
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU w hwU
    obtain ⟨v, hv, hvw⟩ := Metric.mem_closure_iff.1 hw (δ / 2) (by linarith)
    obtain ⟨q, l, ε, hε, h1, h2, h3, h4⟩ := hv
    obtain ⟨q', hq', hqQ⟩ := hQ.inter_open_nonempty (ball q ε ∩ ball w (δ / 2)) (isOpen_ball.inter isOpen_ball)
      ⟨v, h3, by rwa [mem_ball, dist_comm]⟩
    refine ⟨q', q :: l, δ / 2, by linarith, fun x hx => ?_, ?_, by rw [mem_ball, dist_comm]; exact hq'.2, fun x hx => hδU ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hqQ, hUH _ (h4 hq'.1)⟩
      · exact h1 x hx
    · refine Set.disjoint_left.2 fun v hv hvA => ?_
      rcases hv with hv | hv
      · exact Set.disjoint_left.1 hUA (h4 ((convex_ball q ε).segment_subset hq'.1 (mem_ball_self hε) hv)) hvA
      · exact Set.disjoint_left.1 h2 hv hvA
    · have h5 := dist_triangle x q' w
      have h6 : dist x q' < δ / 2 := hx
      have h7 : dist q' w < δ / 2 := hq'.2
      rw [mem_ball]; linarith
  obtain ⟨q, l, δ, hδ, h1, h2, h3, h4⟩ := hsub hz
  refine ⟨q :: l, h1, Set.disjoint_left.2 fun v hv hvA => ?_⟩
  rcases hv with hv | hv
  · exact Set.disjoint_left.1 hUA (h4 ((convex_ball q δ).segment_subset h3 (mem_ball_self hδ) hv)) hvA
  · exact Set.disjoint_left.1 h2 hv hvA

/-- **Rational bounds of a window about a compact set off the polygon.** -/
theorem exists_window {A : Set ℂ} {z : ℂ} {l : List ℂ} (hA : IsCompact A) (hAH : ∀ w ∈ A, 0 ≤ w.im) (h0 : (0 : ℂ) ∈ A) (hz : 0 < z.im)
    (hl : ∀ q ∈ l, 0 < q.im) (hd : Disjoint (chain z l) A) : ∃ M c : ℚ, Pw z l M c ∧ A ⊆ Vp z l M c := by
  have hpos : ∀ w ∈ A, 0 < gd z l w := fun w hw => by
    have hne : (chain z l).Nonempty := ⟨z, mem_chain z l⟩
    refine lt_min (((isClosed_chain z l).notMem_iff_infDist_pos hne).1 fun h => Set.disjoint_left.1 hd h hw)
      (((isClosed_chain z l).notMem_iff_infDist_pos hne).1 (low_notMem hz hl (by simpa using hAH w hw)))
  obtain ⟨w₀, hw₀, hmin⟩ := hA.exists_isMinOn ⟨0, h0⟩ (continuous_gd z l).continuousOn
  obtain ⟨c, hc0, hc⟩ := exists_rat_btwn (show (0 : ℝ) < gd z l w₀ / 2 by linarith [hpos w₀ hw₀])
  obtain ⟨R, hR⟩ := hA.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := exists_rat_gt R
  have h1 : ∀ w ∈ A, w ∈ Vp z l M c := fun w hw => ⟨(hR w hw).trans_lt hM, by
    have : gd z l w₀ ≤ gd z l w := hmin hw
    linarith⟩
  exact ⟨M, c, ⟨hz, hl, by have := (h1 0 h0).1; simpa using this, hc0, (h1 0 h0).2⟩, h1⟩

/-! ### The radial path at an untouched time -/

section Path

variable {p : ConeProfile} {r : Radial} (hr : Whole r) {t : ℝ≥0}
include hr

theorem w_gen (t : ℝ≥0) : diskGenerated r.W t := hr.valid.2 t (by rw [hr.life]; exact ENNReal.coe_lt_top)

theorem w_tip : Continuous r.tip := by
  have := hr.valid.1
  rw [hr.life] at this
  exact continuousOn_univ.1 (this.mono fun t _ => ENNReal.coe_lt_top)

theorem w_norm (t : ℝ≥0) : ‖r.tip t‖ ≤ 1 := by
  have h1 := N23_1Fin.tip_mem_closure hr.cont (w_gen hr t)
  exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall h1)

theorem w_compact (t : ℝ≥0) : IsCompact (r.trace t) := isCompact_Icc.image (w_tip hr)

theorem w_dom (t : ℝ≥0) : r.dom t = connectedComponentIn (D \ r.trace t) 0 := (w_gen hr t).2.2.2.2.2

theorem w_zero (t : ℝ≥0) : (0 : ℂ) ∈ r.dom t := by
  have h1 : (r.dom t).Nonempty := by
    have he : r.inv t '' D = r.dom t := (w_gen hr t).2.2.1.image_eq
    rw [← he]
    exact ⟨_, 0, by simp [D], rfl⟩
  rw [w_dom hr] at h1 ⊢
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 h1)

theorem w_open (t : ℝ≥0) : IsOpen (r.dom t) := by
  rw [w_dom hr]; exact (isOpen_ball.sdiff (w_compact hr t).isClosed).connectedComponentIn

/-- The points of the circle in the closure of the domain and off the trace are an open set of the circle. -/
theorem w_arc {a : ℝ} (ha : cis a ∈ closure (r.dom t) \ r.trace t) : ∀ᶠ b in 𝓝 a, cis b ∈ closure (r.dom t) \ r.trace t := by
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 (w_compact hr t).isClosed.isOpen_compl (cis a) ha.2
  obtain ⟨u, hu, hua⟩ := Metric.mem_closure_iff.1 ha.1 δ hδ
  rw [w_dom hr] at hu
  have h1 : ball (cis a) δ ∩ D ⊆ r.dom t := by
    rw [w_dom hr, connectedComponentIn_eq hu]
    refine IsPreconnected.subset_connectedComponentIn ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      ⟨by rwa [mem_ball, dist_comm], (connectedComponentIn_subset _ _ hu).1⟩ fun v hv => ⟨hv.2, hd hv.1⟩
  have hc : Continuous cis := by unfold cis; fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))] with b hb
  have hb' : cis b ∈ ball (cis a) δ := hb
  refine ⟨?_, hd hb'⟩
  have h2 : cis b ∈ closure D := by
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]
  exact closure_mono h1 (isOpen_ball.inter_closure ⟨hb', h2⟩)

/-- An untouched time has a point of a given dense set of angles in the free arc. -/
theorem w_angle (hu : r.untouched (markedWord p) t) {S : Set ℝ} (hS : Dense S) :
    ∃ e ∈ S, e ∈ Ioo 0 (2 * Real.pi) ∧ cis e ∈ closure (r.dom t) \ r.trace t := by
  obtain ⟨⟨x, hx⟩, -, -, h⟩ := hu
  obtain ⟨h1, h2⟩ := (h x hx).1
  have h3 : r.inv t (cis x) ∈ closure (r.dom t) := by
    have hg := w_gen hr t
    have hcl : cis x ∈ closure D := by rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]
    exact (hg.1 (cis x) hcl).mono subset_closure |>.mem_closure_image hcl |> fun h => by
      rw [hg.2.2.1.image_eq] at h; exact h
  obtain ⟨a, ha⟩ : ∃ a ∈ Icc 0 (2 * Real.pi), r.inv t (cis x) = cis a := by
    have hn : ‖r.inv t (cis x)‖ = 1 := by simpa [circle] using h1
    obtain ⟨b, hb⟩ := (Complex.norm_eq_one_iff _).1 hn
    refine ⟨toIcoMod Real.two_pi_pos 0 b, ?_, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 b
      exact ⟨this.1, by linarith [this.2]⟩
    · rw [← hb]
      unfold cis
      rw [toIcoMod]
      push_cast
      rw [sub_mul, Complex.exp_sub, zsmul_eq_mul, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, div_one]
  rw [ha.2] at h2 h3
  have h4 := w_arc hr ⟨h3, h2⟩
  obtain ⟨V, hV, hVo, haV⟩ := _root_.mem_nhds_iff.1 h4
  have h5 : (V ∩ Ioo 0 (2 * Real.pi)).Nonempty := by
    have : a ∈ closure (Ioo 0 (2 * Real.pi)) := by rw [closure_Ioo Real.two_pi_pos.ne]; exact ha.1
    exact mem_closure_iff.1 this V hVo haV
  obtain ⟨e, he, heS⟩ := hS.inter_open_nonempty _ (hVo.inter isOpen_Ioo) h5
  exact ⟨e, heS, he.2, hV he.1⟩

end Path

end IGBlueprint.Lib.N72_2Fin.Fo
