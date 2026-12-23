import IGBlueprint.Lib.N67_2FinLog
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N57_2FinKap

/-!
# Node 67.2: the closed regions of the lifted path

`enclosed`: a region cut off by the path before the region of the target is closed at `1` has a lift in the fill of the lifted path.
`outside`: no lift of a point of the region of the closing is in this fill.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N59_2Fin (wc continuousAt_wc)
open IGBlueprint.Lib.N57_2Fin (wp wp_inj wp_ne wp_wc wp_cont wp_half cover_wp lc lc_exp lc_cont lc_zero liftC)

variable {u : ℂ} {r : Radial} {s T : ℝ≥0} {ε : ℝ}

/-- The later path stays in the closure of the region of the target. -/
theorem tip_cl (hw : Whole r) (hA : AllGen r.W) {s t : ℝ≥0} (hst : s ≤ t) : r.tip t ∈ closure (r.dom s) := by
  have h1 : r.tip t = r.inv s ((r.rest s).tip (t - s)) := by
    have := RadSew.radialTip_add hA.cont (s := s) (r := t - s) (hA.gen0 s).1 (hA.gen s (t - s)).1
    rw [add_tsub_cancel_of_le hst] at this
    exact this
  rw [h1, N64_8Fin.dom_comp hw]
  refine hw.inv_mem_closure s ?_
  rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  exact (N61_2Fin.whole_rest hw hA s).tip_mem _

theorem wc_wp (w : ℂ) : wc (wp w) = w := wp_inj (wp_wc (wp_ne w))

/-- The projection in the logarithmic coordinate. -/
def prj (u : ℂ) (x : Sph) : ℂ := cis (2 * u.arg) * Complex.exp (Complex.I * wc x)

theorem cover_prj (u : ℂ) {x : Sph} (hx : x ≠ pt 0) : coverDisk u x = pt (prj u x) := by
  conv_lhs => rw [← wp_wc hx]
  exact cover_wp u _

theorem prj_cont {x : Sph} (hx : x ≠ pt 0) : ContinuousAt (prj u) x :=
  continuousAt_const.mul (continuousAt_const.mul (continuousAt_wc hx)).cexp

/-- The points of the lifted path. -/
theorem lift_points (hw : Whole r) (hA : AllGen r.W) {x : Sph} (hx : x ∈ (liftC r).trace) : x = pt 0 ∨ ∃ t, x = wp (lc r t) := by
  have h1 : (liftC r).trace = N57_2Fin.liftF r '' Icc 0 1 := N5_2.trace_ofFun (N57_2Fin.liftF_cont hw hA)
  rw [h1] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  unfold N57_2Fin.liftF
  by_cases h : t < 1
  · exact Or.inr ⟨_, ite_eq_left h⟩
  · exact Or.inl (ite_eq_right h)

theorem lift_mem (hw : Whole r) (hA : AllGen r.W) (t : ℝ≥0) : wp (lc r t) ∈ (liftC r).trace := by
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap hw hA
  rw [← k.run]; exact ⟨_, N64_8Fin.kap_I k t, rfl⟩

theorem prj_lift (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (t : ℝ≥0) : prj u (wp (lc r t)) = r.tip t := by
  unfold prj; rw [wc_wp]; exact lc_exp hA u h0 t

/-- **A region which is cut off while the region of the target touches the closing has a lift in the fill.** -/
theorem enclosed (hw : Whole r) (hA : AllGen r.W) (hu : u ∈ H) (h0 : r.W 0 = 2 * u.arg) (hR : Reach r s ε) {w₀ : ℂ} (hw₀ : w₀ ∈ D \ r.trace s)
    (hd : w₀ ∉ r.dom s) (hfr : frontier (connectedComponentIn (D \ r.trace s) w₀) ⊆ r.trace s) :
    ∃ x, x ≠ pt 0 ∧ coverDisk u x = pt w₀ ∧ x ∈ coverFill (liftC r).trace := by
  obtain ⟨L, hL, hL', hc⟩ := full_log hw hR
  set N := connectedComponentIn (D \ r.trace s) w₀ with hN
  have hOp : IsOpen (D \ r.trace s) := isOpen_ball.sdiff (N64_8Fin.trace_closed hw s).isClosed
  have hNo : IsOpen N := hOp.connectedComponentIn
  have hNs : N ⊆ D \ r.trace s := connectedComponentIn_subset _ _
  have hwN : w₀ ∈ N := mem_connectedComponentIn hw₀
  have hNd : Disjoint N (r.dom s) := disjoint_left.2 fun z h1 h2 => hd (by
    rw [N64_8Fin.dom_comp hw] at h2 ⊢
    rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]; exact hwN)
  have hNb : Disjoint N (ball 1 ε) := disjoint_left.2 fun z h1 h2 => by
    obtain ⟨p, p1, p2⟩ := hR.meet
    have h3 : IsPreconnected (ball (1 : ℂ) ε ∩ ball 0 1) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have h4 := h3.subset_connectedComponentIn (F := D \ r.trace s) (x := z) ⟨h2, (hNs h1).1⟩ fun q hq => ⟨hq.2, fun h => disjoint_left.1 hR.off hq.1 h⟩
    rw [← connectedComponentIn_eq h1] at h4
    exact disjoint_left.1 hNd (h4 ⟨p1, (dom_sub hw s p2).1⟩) p2
  have hNK : N ⊆ Rem r s ε := fun z hz =>
    ⟨ball_subset_closedBall (hNs hz).1, fun h => h.elim (fun h1 => disjoint_left.1 hNd hz h1) fun h1 => disjoint_left.1 hNb hz h1⟩
  have hcl : closure N ⊆ Rem r s ε := by
    rw [closure_eq_self_union_frontier]; exact union_subset hNK (hfr.trans (trace_rem hw hR))
  -- the section of the projection
  set Λ : ℂ → Sph := fun z => wp (-Complex.I * L z - (2 * u.arg : ℝ)) with hΛ
  have hΛc : ContinuousOn Λ (Rem r s ε) := wp_cont.comp_continuousOn ((continuousOn_const.mul hL).sub continuousOn_const)
  have hcov : ∀ z ∈ Rem r s ε, prj u (Λ z) = z := fun z hz => by
    show cis (2 * u.arg) * Complex.exp (Complex.I * wc (wp _)) = z
    rw [wc_wp, show Complex.I * (-Complex.I * L z - (2 * u.arg : ℝ)) = L z - (2 * u.arg : ℝ) * Complex.I by
      linear_combination (-L z) * Complex.I_sq, Complex.exp_sub, hL' z hz]
    exact mul_div_cancel₀ _ (Complex.exp_ne_zero _)
  have htip : ∀ t ≤ s, Λ (r.tip t) = wp (lc r t) := fun t ht => by
    show wp _ = _
    rw [tip_log hw hA hu h0 hR hL hL' hc ht]; congr 1
    linear_combination (-lc r t - (2 * u.arg : ℝ)) * Complex.I_sq
  have hfX : Λ '' frontier N ⊆ (liftC r).trace := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hfr hz
    rw [htip t ht.2]; exact lift_mem hw hA t
  have hopen : IsOpen (Λ '' N) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hx0 : Λ z ≠ pt 0 := wp_ne _
    have hz' : prj u (Λ z) = z := hcov z (hNK hz)
    have c1 : ContinuousAt (prj u) (Λ z) := prj_cont hx0
    have c2 : ContinuousAt L (prj u (Λ z)) := by rw [hz']; exact hL.continuousAt (mem_of_superset (hNo.mem_nhds hz) hNK)
    have c3 : ContinuousAt (fun x => -Complex.I * L (prj u x) - (2 * u.arg : ℝ) - wc x) (Λ z) :=
      ((continuousAt_const.mul (c2.comp c1)).sub continuousAt_const).sub (continuousAt_wc hx0)
    have c4 : -Complex.I * L (prj u (Λ z)) - (2 * u.arg : ℝ) - wc (Λ z) = 0 := by rw [hz']; simp only [hΛ, wc_wp, sub_self]
    have e1 : ∀ᶠ x in 𝓝 (Λ z), ‖-Complex.I * L (prj u x) - (2 * u.arg : ℝ) - wc x‖ < 1 := by
      have h1 := c3.norm.eventually_lt continuousAt_const (show ‖-Complex.I * L (prj u (Λ z)) - (2 * u.arg : ℝ) - wc (Λ z)‖ < 1 by
        rw [c4, norm_zero]; exact one_pos)
      exact h1
    have e2 : ∀ᶠ x in 𝓝 (Λ z), prj u x ∈ N := c1.eventually (hz'.symm ▸ hNo.mem_nhds hz)
    filter_upwards [e1, e2, isOpen_ne.mem_nhds hx0] with x x1 x2 x3
    refine ⟨prj u x, x2, ?_⟩
    have h1 : Complex.exp (Complex.I * (-Complex.I * L (prj u x) - (2 * u.arg : ℝ) - wc x)) = 1 := by
      have h2 : prj u x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      rw [show Complex.I * (-Complex.I * L (prj u x) - (2 * u.arg : ℝ) - wc x) = L (prj u x) - ((2 * u.arg : ℝ) * Complex.I + Complex.I * wc x) by
        linear_combination (-L (prj u x)) * Complex.I_sq, Complex.exp_sub, hL' _ (hNK x2), Complex.exp_add]
      exact div_self h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    have h3 : ‖Complex.I * (-Complex.I * L (prj u x) - (2 * u.arg : ℝ) - wc x)‖ < 1 := by rwa [norm_mul, Complex.norm_I, one_mul]
    rw [hn] at h3
    have h4 : n = 0 := by
      by_contra hn0
      have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h6 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        simp
      rw [h6] at h3
      nlinarith [Real.pi_gt_three]
    rw [h4, Int.cast_zero, zero_mul] at hn
    have h5 := (mul_eq_zero.1 hn).resolve_left Complex.I_ne_zero
    show wp _ = x
    rw [sub_eq_zero.1 h5, wp_wc x3]
  refine ⟨Λ w₀, wp_ne _, by rw [cover_prj u (wp_ne _), hcov _ (hNK hwN)], fun hV => ?_⟩
  have hsub : connectedComponentIn (liftC r).traceᶜ (north (-1)) ⊆ Λ '' N := by
    refine N14_1.subset_of_frontier isPreconnected_connectedComponentIn hopen (fun x hx hx' => ?_) ⟨_, hV, ⟨w₀, hwN, rfl⟩⟩
    have h1 : closure (Λ '' N) ⊆ Λ '' closure N := by
      have hcc : IsCompact (closure N) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure fun z hz => (hcl hz).1
      exact closure_minimal (image_mono subset_closure) (hcc.image_of_continuousOn (hΛc.mono hcl)).isClosed
    obtain ⟨z, hz, rfl⟩ := h1 hx'.1
    rw [closure_eq_self_union_frontier] at hz
    rcases hz with hz | hz
    · exact (hopen.frontier_eq ▸ hx').2 ⟨z, hz, rfl⟩
    · exact connectedComponentIn_subset _ _ hx (hfX ⟨z, hz, rfl⟩)
  have h1 : north (-1) ∈ (liftC r).traceᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hV⟩
  obtain ⟨z, hz, e⟩ := hsub (mem_connectedComponentIn h1)
  have h2 : Λ z ∈ half := by
    refine wp_half ?_
    have h3 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hNs hz).1
    rw [← hL' z (hNK hz), Complex.norm_exp, Real.exp_lt_one_iff] at h3
    have h4 : (-Complex.I * L z - ((2 * u.arg : ℝ) : ℂ)).im = -(L z).re := by simp
    rw [h4]; linarith
  rw [e] at h2
  obtain ⟨y, hy, e'⟩ := h2
  have h3 := OnePoint.coe_injective e'
  have h4 : (0 : ℝ) < y.im := hy
  rw [h3] at h4; simp at h4; linarith

end IGBlueprint.Lib.N67_2Fin
