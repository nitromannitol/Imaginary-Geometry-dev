import IGBlueprint.Lib.N45_1FinLift
import IGBlueprint.Lib.N45_1FinDom

/-! # Node 45.1: the path in the chart of an earlier time

`Y d r` is the path in the time of the clock and `bk d s` is the inverse of the chart at the time `s`. A path in the region which is
close to `Y` over a short time stays in a small set of the disk (`thread_small`). The time `s` is revisited at once (`revisit`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin InwardLift

/-- The path in the time of the clock. -/
def Y (d : InwardLift) (r : ℝ) : ℂ := d.X (d.phys r)

/-- The inverse of the chart at the time `s`. -/
def bk (d : InwardLift) (s : ℝ) : ℂ → ℂ := Function.invFunOn (localCoord (d.f s)) D

/-- The disk without a small disk around a point of the circle is connected. -/
theorem conn_off {ξ : ℂ} (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 < ε) : IsPreconnected (D \ closedBall ξ ε) := by
  have key : ∀ w : ℂ, w ≠ 0 → (‖ξ + w⁻¹‖ < 1 ↔ 2 * (ξ * w).re + 1 < 0) := fun w hw => by
    have hw0 : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
    have h1 : ‖ξ + w⁻¹‖ ^ 2 = 1 + (2 * (ξ * w).re + 1) / Complex.normSq w := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq ξ, hξ, Complex.normSq_inv, map_inv₀]
      have h2 : (starRingEnd ℂ w)⁻¹ = w * ((Complex.normSq w)⁻¹ : ℝ) := by
        have h3 : starRingEnd ℂ w ≠ 0 := (map_ne_zero _).2 hw
        rw [inv_eq_iff_eq_inv, mul_inv, Complex.ofReal_inv, inv_inv, ← Complex.mul_conj]
        field_simp
      rw [h2, ← mul_assoc, Complex.re_mul_ofReal]
      field_simp
      ring
    have h4 : ‖ξ + w⁻¹‖ < 1 ↔ ‖ξ + w⁻¹‖ ^ 2 < 1 := by
      constructor <;> intro h <;> nlinarith [norm_nonneg (ξ + w⁻¹)]
    rw [h4, h1]
    constructor
    · intro h
      by_contra hn
      have := div_nonneg (not_lt.1 hn) hw0.le
      linarith
    · intro h
      have := div_neg_of_neg_of_pos h hw0
      linarith
  have hC : Convex ℝ ({w : ℂ | (ξ * w).re < -1 / 2} ∩ ball 0 ε⁻¹) := by
    refine Convex.inter ?_ (convex_ball _ _)
    exact convex_halfSpace_lt (f := fun w => (ξ * w).re) ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩ _
  have hne : ∀ w ∈ ({w : ℂ | (ξ * w).re < -1 / 2} ∩ ball 0 ε⁻¹), w ≠ 0 := by
    rintro w ⟨h1, -⟩ rfl
    rw [mem_ofPred_eq, mul_zero, Complex.zero_re] at h1; norm_num at h1
  have himg : D \ closedBall ξ ε = (fun w => ξ + w⁻¹) '' ({w : ℂ | (ξ * w).re < -1 / 2} ∩ ball 0 ε⁻¹) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ε < ‖z - ξ‖ := by rw [← dist_eq_norm]; exact not_le.1 h2
      have h0 : z - ξ ≠ 0 := norm_pos_iff.1 (hε.trans h3)
      have h4 : ξ + ((z - ξ)⁻¹)⁻¹ = z := by rw [inv_inv]; ring
      refine ⟨(z - ξ)⁻¹, ⟨?_, ?_⟩, h4⟩
      · have := (key _ (inv_ne_zero h0)).1 (by rw [h4]; exact mem_ball_zero_iff.1 h1)
        rw [mem_ofPred_eq]; linarith
      · rw [mem_ball_zero_iff, norm_inv]; exact (inv_lt_inv₀ (hε.trans h3) hε).2 h3
    · rintro ⟨w, hw, rfl⟩
      have h0 := hne w hw
      refine ⟨mem_ball_zero_iff.2 ((key w h0).2 (by have := hw.1; rw [mem_ofPred_eq] at this; linarith)), fun h => ?_⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_inv] at h
      have h1 := mem_ball_zero_iff.1 hw.2
      have h2 := (lt_inv_comm₀ (norm_pos_iff.2 h0) hε).1 h1
      linarith
  rw [himg]
  exact hC.isPreconnected.image _ (continuousOn_const.add (continuousOn_id.inv₀ hne))

variable {d : InwardLift} (hd : d.valid) (hc : d.clock)
include hd hc

theorem Y_cont : Continuous (Y d) := hd.1.comp (phys_cont hc)

omit hc in
theorem Y_ne (r : ℝ) : Y d r ≠ 0 := (hd.2.2.2.2.1 _).2

omit hd in
theorem Y_out {r s : ℝ} (h : r ≤ s) : Y d r ∉ d.regionAt s := dom_out _ ((phys_mono hc).monotone h)

theorem region_anti {s t : ℝ} (h : s ≤ t) : d.regionAt t ⊆ d.regionAt s := dom_anti hd ((phys_mono hc).monotone h)

theorem chart_mem (s : ℝ) {z : ℂ} (hz : z ∈ D) : localCoord (d.f s) z ∈ d.regionAt s := by
  rw [← points_region hd s]; exact (chart_val (chart hc s).norm hz).1

theorem bk_spec (s : ℝ) {y : ℂ} (hy : y ∈ d.regionAt s) : bk d s y ∈ D ∧ localCoord (d.f s) (bk d s y) = y := by
  have h : ∃ z ∈ D, localCoord (d.f s) z = y := by
    rw [← points_region hd s] at hy
    obtain ⟨_, ⟨z, hz, rfl⟩, h1⟩ := (chart hc s).norm.1.2.2.1.surjOn (mem_image_of_mem pt hy)
    exact ⟨z, hz, congrArg value h1⟩
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem bk_left (s : ℝ) {z : ℂ} (hz : z ∈ D) : bk d s (localCoord (d.f s) z) = z := by
  obtain ⟨h1, h2⟩ := bk_spec hd hc s (chart_mem hd hc s hz)
  exact chart_inj (chart hc s).norm h1 hz h2

theorem bk_val (s : ℝ) {y : ℂ} (hy : y ∈ d.regionAt s) : d.f s (pt (bk d s y)) = pt y := by
  obtain ⟨h1, h2⟩ := bk_spec hd hc s hy
  rw [(chart_val (chart hc s).norm h1).2, h2]

theorem bk_cont (s : ℝ) : ContinuousOn (bk d s) (d.regionAt s) := by
  have hN := (chart hc s).norm
  set e := QuantumZipper.CA.univalentOPH open_D (chart_diff hN) (chart_inj hN)
  have ht : d.regionAt s ⊆ e.target := fun y hy => by
    obtain ⟨h1, h2⟩ := bk_spec hd hc s hy
    rw [QuantumZipper.CA.univalentOPH_target]; exact ⟨_, h1, h2⟩
  refine (e.continuousOn_symm.mono ht).congr fun y hy => ?_
  obtain ⟨h1, h2⟩ := bk_spec hd hc s hy
  have h3 := QuantumZipper.CA.univalentOPH_symm_apply_apply open_D (chart_diff hN) (chart_inj hN) h1
  rw [h2] at h3; exact h3.symm

/-- A path in the region near `Y` over a short time stays in a small set of the disk. -/
theorem thread_small (hD : DiamStep) (A B : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ δ > 0, ∃ ρ > 0, ∀ s, A ≤ s → ∀ u₁ u₂, s ≤ u₁ → u₂ ≤ B →
    u₂ - u₁ < δ → ∀ v : ℝ → ℂ, ContinuousOn v (Icc u₁ u₂) → MapsTo v (Icc u₁ u₂) (d.regionAt s) →
      (∀ r ∈ Icc u₁ u₂, dist (v r) (Y d r) < ρ) → ∀ r ∈ Icc u₁ u₂, ∀ r' ∈ Icc u₁ u₂, ‖bk d s (v r) - bk d s (v r')‖ ≤ κ := by
  obtain ⟨c, hc0, hcY⟩ : ∃ c > 0, ∀ r ∈ Icc A B, c ≤ ‖Y d r‖ := by
    rcases (Icc A B).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun r hr => by rw [h] at hr; exact hr.elim⟩
    · obtain ⟨x, -, h2⟩ := isCompact_Icc.exists_isMinOn h (Y_cont hd hc).norm.continuousOn
      exact ⟨_, norm_pos_iff.2 (Y_ne hd x), fun r hr => h2 hr⟩
  obtain ⟨ρ, hρ, h1⟩ := hD (Real.exp (-A)) c κ hc0 hκ
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (Y_cont hd hc).continuousOn (s := Icc A B)) (ρ / 2) (half_pos hρ)
  refine ⟨δ, hδ, ρ / 2, half_pos hρ, fun s hs u₁ u₂ hsu huB hu v hv hvm hvY r hr r' hr' => ?_⟩
  have hC := chart hc s
  have h12 : u₁ ≤ u₂ := hr.1.trans hr.2
  have hm : ∀ r ∈ Icc u₁ u₂, bk d s (v r) ∈ D := fun r hr => (bk_spec hd hc s (hvm hr)).1
  refine h1 (localCoord (d.f s)) (fun z => d.f s (pt z)) ((fun r => bk d s (v r)) '' Icc u₁ u₂) (Y d u₁) (chart_diff hC.norm)
    (chart_inj hC.norm) hC.at_zero ?_ (hcY u₁ ⟨hs.trans hsu, h12.trans huB⟩) hC.cont_pt (fun z hz => (chart_val hC.norm hz).2) ?_
    (isPreconnected_Icc.image _ ((bk_cont hd hc s).comp hv hvm)) ?_ _ (mem_image_of_mem _ hr) _ (mem_image_of_mem _ hr')
  · rw [hC.norm.2.2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (neg_le_neg hs)
  · rintro _ ⟨x, hx, rfl⟩; exact subset_closure (hm x hx)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨v x, bk_val hd hc s (hvm hx), ?_⟩
    have h3 := hvY x hx
    have h4 := h2 x ⟨hs.trans (hsu.trans hx.1), hx.2.trans huB⟩ u₁ ⟨hs.trans hsu, h12.trans huB⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
    rw [← dist_eq_norm]
    have := dist_triangle (v x) (Y d x) (Y d u₁)
    linarith

omit hd in
/-- A path of the near future in the time of the clock. -/
theorem exists_thread {s t : ℝ} (hs : d.nearFuture (d.phys s)) (hst : s < t) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ → ℂ,
    ContinuousOn v (Icc s t) ∧ MapsTo v (Icc s t) (d.regionAt s) ∧ ∀ r ∈ Icc s t, dist (v r) (Y d r) < ε := by
  obtain ⟨v, h1, h2, h3⟩ := hs (d.phys t) (phys_mono hc hst) ε hε
  have hm : MapsTo d.phys (Icc s t) (Icc (d.phys s) (d.phys t)) := fun r hr =>
    ⟨(phys_mono hc).monotone hr.1, (phys_mono hc).monotone hr.2⟩
  exact ⟨v ∘ d.phys, h1.comp (phys_cont hc).continuousOn hm, h2.comp hm, fun r hr => h3 _ (hm hr)⟩

/-- The path returns at once to each earlier region. -/
theorem revisit {s u₁ u₂ : ℝ} (h : s ≤ u₁) (h12 : u₁ < u₂) : ∃ r ∈ Ioo u₁ u₂, Y d r ∈ d.regionAt s := by
  by_contra hn
  push Not at hn
  set m := (u₁ + u₂) / 2 with hm
  have h1 : d.regionAt u₁ ⊆ d.regionAt m := by
    refine (dom_conn hd _).isPreconnected.subset_connectedComponentIn (zero_dom hd _) ?_
    rintro _ hx ⟨r, hr, rfl⟩
    have hr' : d.time r ≤ m := by rw [← time_phys hc m]; exact hc.1.monotone hr
    have h2 : d.X r = Y d (d.time r) := by rw [Y, phys_time hc]
    rw [h2] at hx
    rcases le_or_gt (d.time r) u₁ with h3 | h3
    · exact Y_out hc h3 hx
    · exact hn _ ⟨h3, by linarith⟩ (region_anti hd hc h hx)
  exact (hd.2.2.2.2.2.1 _ _ (phys_mono hc (show u₁ < m by linarith))).2 h1

end IGBlueprint.Lib.N45_1Fin
