import IGBlueprint.Lib.N67_2FinEnc
import IGBlueprint.Lib.N23_1SimpleLift

/-!
# Node 67.2: the region of the closing has no lift in the fill (`outside`)

A path in the region of the closing from the point to a real number close to `1` is lifted; then the lift goes straight down, over the real numbers up to
`1` and beyond, into the lower half-plane. It does not meet the lifted path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N57_2Fin (wp wp_inj wp_ne wp_wc wp_cont lc lc_exp liftC)

variable {u : ℂ} {r : Radial} {T : ℝ≥0} {ε : ℝ}

/-- The projection of a point given by its logarithmic coordinate. -/
theorem prj_wp (u w : ℂ) : prj u (wp w) = cis (2 * u.arg) * Complex.exp (Complex.I * w) := by unfold prj; rw [wc_wp]

theorem north_wp : wp (-Complex.I) = north (-1) := by
  show exchange (pt (-Complex.I)) = _
  rw [N59_2Fin.exchange_of_ne (neg_ne_zero.2 Complex.I_ne_zero)]
  refine congrArg pt ?_
  rw [inv_neg, Complex.inv_I]; simp

/-- **No lift of a point of the region of the closing is in the fill.** -/
theorem outside (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (hε : ε ∈ Ioo 0 1) (h1 : Disjoint (ball (1 : ℂ) ε) (r.trace T))
    (h2 : Disjoint (ball (1 : ℂ) ε) (r.dom T)) {w₀ : ℂ} (hw₀ : w₀ ∈ D \ r.trace T)
    (hm : (ball (1 : ℂ) ε ∩ connectedComponentIn (D \ r.trace T) w₀).Nonempty) {x : Sph} (hx : x ≠ pt 0) (hxw : coverDisk u x = pt w₀) :
    x ∉ coverFill (liftC r).trace := by
  have hx' : prj u x = w₀ := OnePoint.coe_injective ((cover_prj u hx).symm.trans hxw)
  set N := connectedComponentIn (D \ r.trace T) w₀ with hN
  have hOp : IsOpen (D \ r.trace T) := isOpen_ball.sdiff (N64_8Fin.trace_closed hw T).isClosed
  have hNo : IsOpen N := hOp.connectedComponentIn
  have hNs : N ⊆ D \ r.trace T := connectedComponentIn_subset _ _
  have hwN : w₀ ∈ N := mem_connectedComponentIn hw₀
  obtain ⟨p, hp1, hp2⟩ := hm
  have hNd : Disjoint N (r.dom T) := disjoint_left.2 fun z a1 a2 => by
    rw [N64_8Fin.dom_comp hw] at a2 h2
    rw [connectedComponentIn_eq a2, ← connectedComponentIn_eq a1] at h2
    exact disjoint_left.1 h2 hp1 hp2
  have hbN : ball (1 : ℂ) ε ∩ ball 0 1 ⊆ N := by
    have h3 : IsPreconnected (ball (1 : ℂ) ε ∩ ball 0 1) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have h4 := h3.subset_connectedComponentIn (F := D \ r.trace T) (x := p) ⟨hp1, (hNs hp2).1⟩ fun q hq => ⟨hq.2, fun h => disjoint_left.1 h1 hq.1 h⟩
    rwa [← connectedComponentIn_eq hp2] at h4
  -- the path does not meet the region and the ball
  have htip : ∀ t, r.tip t ∉ N ∪ ball 1 ε := fun t ht => by
    rcases le_or_gt t T with h | h
    · have h5 : r.tip t ∈ r.trace T := ⟨t, ⟨zero_le, h⟩, rfl⟩
      exact ht.elim (fun h6 => (hNs h6).2 h5) fun h6 => disjoint_left.1 h1 h6 h5
    · obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 (tip_cl hw hA h.le) _ (hNo.union isOpen_ball) ht
      exact q1.elim (fun h6 => disjoint_left.1 hNd h6 q2) fun h6 => disjoint_left.1 h2 h6 q2
  have hfree : ∀ w : ℂ, prj u (wp w) ∈ N ∪ ball 1 ε ∨ 1 < ‖prj u (wp w)‖ → wp w ∈ (liftC r).traceᶜ := fun w h hw' => by
    rcases lift_points hw hA hw' with h3 | ⟨t, h3⟩
    · exact wp_ne w h3
    · rw [h3, prj_lift hA h0] at h
      exact h.elim (htip t) fun h4 => h4.not_ge (hw.tip_mem t)
  -- a path to a real number
  set ρ : ℝ := 1 - ε / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith [hε.2]
  have hρN : (ρ : ℂ) ∈ N := hbN ⟨by
    rw [mem_ball, dist_eq_norm, show (ρ : ℂ) - 1 = ((-(ε / 2) : ℝ) : ℂ) by rw [hρ]; push_cast; ring, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg (by linarith [hε.1])]
    linarith [hε.1], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; linarith [hε.1]⟩
  have hNc : IsPathConnected N := hNo.isConnected_iff_isPathConnected.1 ⟨⟨_, hwN⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hNc.joinedIn _ hwN _ hρN
  have h0N : (0 : ℂ) ∉ N := fun h => disjoint_left.1 hNd h (N64_8Fin.zero_dom hw T)
  obtain ⟨E, hE, hE'⟩ := N23_1.exists_logLift (f := fun t => γ (projIcc 0 1 zero_le_one t)) (γ.continuous.comp continuous_projIcc)
    fun t h => h0N (h ▸ hγ _)
  set e : ℝ → ℂ := fun t => -Complex.I * (E t - E 0) + wc x with he
  have hec : Continuous e := (continuous_const.mul (hE.sub continuous_const)).add continuous_const
  have he0 : wp (e 0) = x := by simp only [he, sub_self, mul_zero, zero_add]; exact wp_wc hx
  have hep : ∀ t, prj u (wp (e t)) = γ (projIcc 0 1 zero_le_one t) := fun t => by
    rw [prj_wp, show Complex.I * e t = (E t - E 0) + Complex.I * wc x by simp only [he]; linear_combination (-(E t - E 0)) * Complex.I_sq,
      Complex.exp_add, mul_left_comm]
    have h3 : cis (2 * u.arg) * Complex.exp (Complex.I * wc x) = w₀ := hx'
    have h4 : Complex.exp (E 0) = w₀ := by
      rw [hE' 0, projIcc_left]; exact γ.source
    rw [h3, Complex.exp_sub, h4, hE' t, div_mul_cancel₀ _ fun h => h0N (h ▸ hwN)]
  have he1 : cis (2 * u.arg) * Complex.exp (Complex.I * e 1) = ρ := by
    rw [← prj_wp, hep 1, projIcc_right]; exact γ.target
  have hdown : ∀ τ : ℝ, prj u (wp (e 1 - τ * Complex.I)) = ((ρ * Real.exp τ : ℝ) : ℂ) := fun τ => by
    rw [prj_wp, show Complex.I * (e 1 - τ * Complex.I) = Complex.I * e 1 + τ by linear_combination (-(τ : ℂ)) * Complex.I_sq, Complex.exp_add,
      ← mul_assoc, he1]
    push_cast; rfl
  have him : (e 1).im = -Real.log ρ := by
    have h3 := congrArg norm he1
    rw [norm_mul, N41_1Fin.norm_cis, one_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h3
    have h4 : (Complex.I * e 1).re = -(e 1).im := by simp
    rw [h4] at h3
    rw [← h3, Real.log_exp, neg_neg]
  -- the connected set
  set A : Set ℂ := e '' Icc 0 1 ∪ ((fun τ : ℝ => e 1 - τ * Complex.I) '' Icc 0 (1 - Real.log ρ) ∪ {w | w.im < 0}) with hAdef
  have hAc : IsPreconnected A := by
    have hlog : Real.log ρ < 0 := Real.log_neg hρ0 (by linarith [hε.1])
    refine (isPreconnected_Icc.image _ hec.continuousOn).union (e 1) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ (Or.inl ⟨0, ⟨le_rfl, by linarith⟩, by simp⟩) ?_
    refine (isPreconnected_Icc.image _ (by fun_prop)).union (e 1 - ((1 - Real.log ρ : ℝ) : ℂ) * Complex.I) ⟨_, ⟨by linarith, le_rfl⟩, rfl⟩ ?_
      (convex_halfSpace_im_lt 0).isPreconnected
    show (e 1 - ((1 - Real.log ρ : ℝ) : ℂ) * Complex.I).im < 0
    rw [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, him]; linarith
  have hAf : wp '' A ⊆ (liftC r).traceᶜ := by
    rintro _ ⟨w, hw', rfl⟩
    refine hfree w ?_
    rcases hw' with ⟨t, -, rfl⟩ | ⟨τ, hτ, rfl⟩ | hw'
    · rw [hep]; exact Or.inl (Or.inl (hγ _))
    · rw [hdown]
      have h3 : ρ ≤ ρ * Real.exp τ := le_mul_of_one_le_right hρ0.le (Real.one_le_exp hτ.1)
      rcases le_or_gt (ρ * Real.exp τ) 1 with h4 | h4
      · refine Or.inl (Or.inr ?_)
        rw [mem_ball, dist_eq_norm, show ((ρ * Real.exp τ : ℝ) : ℂ) - 1 = ((ρ * Real.exp τ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith [hε.1]
      · refine Or.inr ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact h4
    · refine Or.inr ?_
      rw [prj_wp, norm_mul, N41_1Fin.norm_cis, one_mul, Complex.norm_exp, show (Complex.I * w).re = -w.im by simp]
      exact Real.one_lt_exp_iff.2 (neg_pos.2 hw')
  intro hcf
  refine hcf ?_
  have h3 := (hAc.image wp wp_cont.continuousOn).subset_connectedComponentIn (x := north (-1)) ⟨-Complex.I, Or.inr (Or.inr (by simp)), north_wp⟩ hAf
  exact h3 ⟨e 0, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, he0⟩

end IGBlueprint.Lib.N67_2Fin
