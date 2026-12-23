import IGBlueprint.Lib.N9_3FinSide
import IGBlueprint.Lib.N9_4CutLower
import IGBlueprint.Lib.N9_3_RemoveZero
import IGBlueprint.Lib.N9_3FinBetween

/-! # 11.4, `density_record`: the side derivative is comparable to one over the relative distance

`sideD_le` (node 9.3) bounds `sideD c x` by `48 / h` when `c` misses the disk of radius `h |x|`. Here is the
converse: a point `z` of `c` gives `|x| ≤ 48 |z - x| sideD c x`. So the side derivative at `x` depends, up to
an absolute factor, only on the trace of `c` near `x` (`sideD_near`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.R11w.Dns
open IGBlueprint IGBlueprint.Lib

/-- **The lower bound.** Koebe for the chart of the pocket, reflected in the wall at the base point: the
image of the disk of radius one omits every point of the chord. -/
theorem sideD_ge {c : Curve} (hs : c.Simple) (hc : halfChord c) {x : ℝ} (hx : realPt x ∉ c.trace)
    {z : ℂ} (hz : pt z ∈ c.trace) : |x| ≤ 48 * dist (x : ℂ) z * sideD c x := by
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 hx
  set σ := p.side.sign with hσ
  have hσm : σ ∈ p.side.ray := N6_5Fin.sign_mem _
  have aσ : |σ| = 1 := N6_5Fin.abs_sign _
  obtain ⟨d, hd, hd1, hd2⟩ := N6_6.realDerivatives hp.1 hσm hp.2.2.1
  have hsd : sideD c x = |x| / d := by
    rw [N6_6.sideD_eq hp, N6_6.realInv_at hp, hd2.deriv, abs_div, abs_mul, N6_5Fin.abs_sign, div_one,
      abs_inv, abs_of_pos hd, div_eq_mul_inv]
  obtain ⟨h1, h2, h3, h4, h5⟩ := N6_6.base_conformal hp.1 hσm
  rw [aσ] at h1 h2 h3 h4 h5
  have hinj : InjOn p.chart (closure half) := hp.1.2.2.2.2.1.2
  have hreal : ∀ w ∈ ball (σ : ℂ) 1, w.im = 0 → ∃ t ∈ p.side.ray, w = (t : ℂ) ∧
      ∃ u : ℝ, p.chart (realPt t) = realPt u := by
    intro w hw h0
    have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have ht : w.re ∈ p.side.ray := by
      rw [e, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw
      show 0 < p.side.sign * w.re
      have h6 := abs_lt.1 hw
      rcases (show σ = 1 ∨ σ = -1 by rw [hσ]; cases p.side <;> simp [Side.sign]) with h7 | h7 <;>
        rw [← hσ, h7] <;> rw [h7] at h6 <;> linarith [h6.1, h6.2]
    obtain ⟨u, -, hu⟩ := hp.1.2.2.2.2.2.1 ⟨realPt w.re, ⟨_, ht, rfl⟩, rfl⟩
    exact ⟨w.re, ht, e, u, hu.symm⟩
  have hF' : ∀ {t u : ℝ}, p.chart (realPt t) = realPt u → localCoord p.chart (t : ℂ) = u := by
    intro t u h
    show value (p.chart (realPt t)) = _
    rw [h]; rfl
  obtain ⟨G, hG, hGe, hGk⟩ := N9_2Koebe.koebe_boundary (K := {z}) one_pos h1 h2 h3 h4 h5
    (by
      rintro a ⟨ha, a0⟩ b ⟨hb, b0⟩ e
      obtain ⟨t, -, rfl, u, hu⟩ := hreal a ha a0
      obtain ⟨t', -, rfl, u', hu'⟩ := hreal b hb b0
      rw [hF' hu, hF' hu'] at e
      have e2 : p.chart (realPt t) = p.chart (realPt t') := by
        rw [hu, hu', Complex.ofReal_injective e]
      exact OnePoint.coe_injective (hinj (N7_3Fin.realPt_mem t) (N7_3Fin.realPt_mem t') e2))
    (singleton_nonempty _)
    (by
      rintro w rfl
      have := hc.2.2 hz
      exact N9_3.im_nonneg_of_mem_closure_half this)
    (by
      rintro w ⟨hw, hwb⟩ e
      rw [mem_singleton_iff] at e
      rcases (show (0 : ℝ) ≤ w.im from hw).lt_or_eq with h0 | h0
      · have h6 : p.chart (pt w) ∈ onSphere p.dom := by
          rw [← N9_8.image_half hp.1]; exact ⟨pt w, ⟨w, h0, rfl⟩, rfl⟩
        obtain ⟨y, hy, hye⟩ := h6
        have h7 : localCoord p.chart w = y := by show value (p.chart (pt w)) = y; rw [← hye]; rfl
        exact (N6_6Region.dom_in hp.1 ⟨y, hy, rfl⟩).2 (by rw [← h7, e]; exact hz)
      · obtain ⟨t, ht, rfl, u, hu⟩ := hreal w hwb h0.symm
        rw [hF' hu] at e
        exact disjoint_left.1 hp.1.2.2.2.2.2.2.1 ⟨realPt t, ⟨t, ht, rfl⟩, rfl⟩ (by
          rw [hu]
          have h8 : pt ((u : ℝ) : ℂ) ∈ c.trace := by rw [e]; exact hz
          exact h8))
  rw [show localCoord p.chart (σ : ℂ) = x from hF' hp.2.2.1, infDist_singleton] at hGk
  have hder : HasDerivAt (fun y : ℝ => (G y).re) (deriv G σ).re σ :=
    ((hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt).real_of_complex
  have heq : (fun y : ℝ => (G y).re) =ᶠ[𝓝 σ] p.atReal := by
    have h6 : ∀ᶠ y : ℝ in 𝓝 σ, (y : ℂ) ∈ ball (σ : ℂ) 1 :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    filter_upwards [h6] with y hy
    show (G y).re = _
    rw [hGe ⟨show (0 : ℝ) ≤ (y : ℂ).im by simp, hy⟩]
    rfl
  have hdd : (deriv G σ).re = d := (heq.hasDerivAt_iff.1 hder).unique hd1
  have h6 : d ≤ ‖deriv G (σ : ℂ)‖ := by
    rw [← hdd]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  unfold QuantumZipper.CA.Koebe.koebeCovConst at hGk
  have h7 : d ≤ 48 * dist (x : ℂ) z := by linarith
  rw [hsd, ← mul_div_assoc, le_div_iff₀ hd, mul_comm]
  exact mul_le_mul_of_nonneg_right h7 (abs_nonneg x)

/-- **The side derivative depends on the trace near the point only**, up to an absolute factor. -/
theorem sideD_near {c c' : Curve} (hM : Middle c) (hM' : Middle c') {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (h : ∀ z ∈ closedBall (x : ℂ) (|x| / 2), pt z ∈ c'.trace → pt z ∈ c.trace) :
    sideD c' x ≤ 2304 * sideD c x := by
  have off : ∀ {d : Curve}, Middle d → realPt x ∉ d.trace := fun hd =>
    N9_3Fin.ray_not_middle hd s ⟨x, hx, rfl⟩
  have x0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
  have ax : 0 < |x| := abs_pos.2 x0
  have one : 1 ≤ sideD c x := N9_4.one_le_sideD hM.2.1 hM.1
    (disjoint_left.2 fun t ht htr => N9_3Fin.ray_not_middle hM s ⟨t, htr, rfl⟩ ht)
    (disjoint_left.2 fun q hq hr => N9_3Fin.ray_not_middle hM s hr hq) hx
  by_cases hb : ∀ z ∈ ball (x : ℂ) (1 / 2 * |x|), pt z ∉ c'.trace
  · have := N9_3Fin.sideD_le hM'.2.1 hM'.1 x0 (by norm_num : (0:ℝ) < 1/2) hb
    linarith
  push Not at hb
  obtain ⟨z₀, hz₀, hzc₀⟩ := hb
  -- a nearest point of `c'`
  set T : Set ℂ := c'.finiteTrace ∩ closedBall (x : ℂ) (|x| / 2) with hT
  have cT : IsCompact T := by
    have : IsClosed c'.finiteTrace := (N9_8.isClosed_trace c').preimage OnePoint.continuous_coe
    exact (isCompact_closedBall _ _).inter_left this
  have nT : T.Nonempty := ⟨z₀, hzc₀, by
    have := mem_ball.1 hz₀
    rw [mem_closedBall]; linarith⟩
  obtain ⟨z, hzT, hmin⟩ := cT.exists_isMinOn nT (continuous_const.dist continuous_id).continuousOn
    (f := fun w => dist (x : ℂ) w)
  have dpos : 0 < dist (x : ℂ) z := by
    refine dist_pos.2 fun e => off hM' ?_
    have := hzT.1
    rwa [← e] at this
  have up := N9_3Fin.sideD_le hM'.2.1 hM'.1 x0 (div_pos dpos ax) (fun w hw hwc => by
    rw [div_mul_cancel₀ _ ax.ne', mem_ball, dist_comm] at hw
    have hz2 : dist (x : ℂ) z ≤ |x| / 2 := by rw [dist_comm]; exact hzT.2
    have : dist (x : ℂ) z ≤ dist (x : ℂ) w :=
      hmin (show w ∈ T from ⟨hwc, by rw [mem_closedBall, dist_comm]; linarith⟩)
    linarith)
  have low := sideD_ge hM.2.1 hM.1 (off hM) (h z hzT.2 hzT.1)
  refine up.trans ?_
  rw [div_div_eq_mul_div, div_le_iff₀ dpos]
  nlinarith

end IGBlueprint.R11w.Dns

#print axioms IGBlueprint.R11w.Dns.sideD_near
