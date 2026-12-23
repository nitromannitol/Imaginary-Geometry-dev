import IGBlueprint.Lib.N64_8FinBox
import IGBlueprint.Lib.N64_8FinRad
import IGBlueprint.Lib.N64_8FinCvr
import IGBlueprint.Lib.N11_3FinStp

/-!
# Node 64.8: the path does not stay on the frontier of a disk

`dense_of`: if the radial path has no piece on a simple arc, then the lift visits the open disk in every interval of times: a piece on the frontier near
one real point of the chart is a piece on a simple arc, because the cover is locally injective.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N57_2Fin (Kap liftC lc wp wp_wc wc_wp)
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

/-- The cover is injective on points with close coordinates. -/
theorem cover_near {u : ℂ} {x y : Sph} (hx : x ≠ pt 0) (hy : y ≠ pt 0) (hd : ‖wc x - wc y‖ < 2) (e : coverDisk u x = coverDisk u y) : x = y := by
  rw [N59_2Fin.coverDisk_ex u hx, N59_2Fin.coverDisk_ex u hy] at e
  have e1 := mul_left_cancel₀ (N60_2Fin.cis_ne _) (OnePoint.coe_injective e)
  unfold N59_2Fin.ex at e1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
  have e2 : wc x - wc y = n * (2 * π) := by
    have h1 : Complex.I * (wc x - wc y) = Complex.I * (n * (2 * π)) := by rw [mul_sub, hn]; ring
    exact mul_left_cancel₀ Complex.I_ne_zero h1
  have hn0 : n = 0 := by
    by_contra h0
    have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [e2, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hd
    have h2 : ‖(2:ℂ)‖ = 2 := by simp
    rw [h2] at hd
    nlinarith [Real.pi_gt_three]
  rw [hn0] at e2
  have e3 : wc x = wc y := by rw [← sub_eq_zero, e2]; simp
  rw [← wp_wc hx, ← wp_wc hy, e3]

variable {u : ℂ} {r : Radial} {κ : ℝ≥0 → ℝ} {U : Region} {F : SphereMap} {a b : ℝ}

/-- **The path visits the open disk in every interval of times.** -/
theorem dense_of (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (k : Kap r κ) (hR : Rough r) (ha : 0 ≤ a) (hb : b ≤ 1)
    {p q : Sph} (hF : StripChart F U p q) (hq : (liftC r).run b = q) (leave : ∀ t ∈ I, (liftC r).run t = q → t = b)
    (mem : ∀ t ∈ Icc a b, (liftC r).run t ∈ closure U) :
    ∀ s t, a ≤ s → s < t → t ≤ b → ∃ x ∈ Ioo s t, (liftC r).run x ∈ U := by
  intro s t hs hst ht
  by_contra hno
  push Not at hno
  set X := (liftC r).run with hX
  have hXc : Continuous X := N59_2Fin.continuous_run _
  have hFc : ContinuousOn F (closure half) := hF.1.1.2
  have hFr := N38_1Fin.frontier_strip hF
  have hUo : IsOpen U := by
    have := hF.1.1.1.2.1; exact this.1
  set G := InverseOn F (closure half)
  have hGs : ∀ x ∈ Icc a b, G (X x) ∈ closure half ∧ F (G (X x)) = X x := fun x hx =>
    N14_1.inverseOn_spec (f := F) (K := closure half) (by rw [← hFr.2.1]; exact mem x hx)
  have hGc : ContinuousOn (fun x => G (X x)) (Icc a b) :=
    (N14_1.continuousOn_inverseOn isClosed_closure.isCompact hFc hF.2).comp hXc.continuousOn fun x hx => by rw [← hFr.2.1]; exact mem x hx
  have hin : ∀ x ∈ Ioo s t, x ∈ Icc a b ∧ x < 1 := fun x hx => ⟨⟨hs.trans hx.1.le, hx.2.le.trans ht⟩, (hx.2.trans_le ht).trans_le hb⟩
  -- on the frontier the points are real
  have hreal : ∀ x ∈ Ioo s t, G (X x) ≠ pole ∧ G (X x) = pt (((value (G (X x))).re : ℝ) : ℂ) := fun x hx => by
    obtain ⟨h1, h2⟩ := hGs x (hin x hx).1
    have h3 : G (X x) ≠ pole := fun e => by
      rw [e, hF.1.2.2] at h2
      exact (hx.2.trans_le ht).ne (leave x ⟨ha.trans (hin x hx).1.1, (hin x hx).2.le⟩ h2.symm)
    refine ⟨h3, ?_⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h3
    rw [← hz] at h1 h2 ⊢
    have h4 : 0 ≤ z.im := mem_shut.1 h1
    have h5 : z.im = 0 := le_antisymm (not_lt.1 fun h6 => hno x hx (by rw [hFr.2.2, ← h2]; exact ⟨_, ⟨z, h6, rfl⟩, rfl⟩)) h4
    exact congrArg pt (Complex.ext (by simp [value]) (by simp [value, h5]))
  have hne : ∀ x, 0 ≤ x → x < 1 → X x ≠ pt 0 := fun x h1 h2 e => by
    obtain ⟨v, rfl⟩ := k.surj x ⟨h1, h2⟩
    rw [hX, k.run] at e; exact N57_2Fin.wp_ne _ e
  -- the middle
  obtain ⟨x0, hx0⟩ : (Ioo s t).Nonempty := nonempty_Ioo.2 hst
  set y0 := (value (G (X x0))).re
  have hy0 : F (realPt y0) = X x0 := by
    have := (hGs x0 (hin x0 hx0).1).2
    rw [(hreal x0 hx0).2] at this; exact this
  have hFr' : Continuous fun y : ℝ => F (realPt y) := hFc.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun y => mem_shut.2 (by simp)
  have hx0' : X x0 ≠ pt 0 := hne x0 (ha.trans (hin x0 hx0).1.1) (hin x0 hx0).2
  have h1 : ContinuousAt (fun y : ℝ => wc (F (realPt y))) y0 :=
    ContinuousAt.comp (g := wc) (by rw [hy0]; exact N59_2Fin.continuousAt_wc hx0') hFr'.continuousAt
  have h2 : ∀ᶠ y in 𝓝 y0, F (realPt y) ≠ pt 0 ∧ ‖wc (F (realPt y)) - wc (F (realPt y0))‖ < 1 := by
    refine (hFr'.continuousAt.eventually (isOpen_ne.mem_nhds (show F (realPt y0) ≠ pt 0 by rw [hy0]; exact hx0'))).and ?_
    have := h1.eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [this] with y hy
    rw [← dist_eq_norm]; exact hy
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  set A : ℝ → ℝ := fun v => y0 + δ / 2 * (2 * v - 1)
  have hAm : ∀ v ∈ I, dist (A v) y0 < δ := fun v hv => by
    have : A v - y0 = δ / 2 * (2 * v - 1) := by show y0 + δ / 2 * (2 * v - 1) - y0 = _; ring
    rw [Real.dist_eq, this, abs_mul, abs_of_pos (half_pos hδ)]
    have : |2 * v - 1| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    nlinarith
  set f : ℝ → Sph := fun v => coverDisk u (F (realPt (A v)))
  have hfc : ContinuousOn f I := fun v hv => by
    have h4 : ContinuousAt (fun v => F (realPt (A v))) v := (hFr'.comp (by fun_prop : Continuous A)).continuousAt
    exact (ContinuousAt.comp (f := fun v => F (realPt (A v))) (N57_2Fin.cov_cont u (h3 (hAm v hv)).1) h4).continuousWithinAt
  have hfi : InjOn f I := fun v hv v' hv' e => by
    have h4 := h3 (hAm v hv)
    have h5 := h3 (hAm v' hv')
    have h6 := cover_near h4.1 h5.1 (by
      calc ‖wc (F (realPt (A v))) - wc (F (realPt (A v')))‖
          ≤ ‖wc (F (realPt (A v))) - wc (F (realPt y0))‖ + ‖wc (F (realPt y0)) - wc (F (realPt (A v')))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 2 := by rw [norm_sub_rev (wc (F (realPt y0)))]; linarith [h4.2, h5.2]) e
    have h7 := hF.2 (mem_shut.2 (by simp)) (mem_shut.2 (by simp)) h6
    have h8 : A v = A v' := by exact_mod_cast OnePoint.coe_injective h7
    have h9 : δ / 2 * (v - v') = 0 := by
      have : y0 + δ / 2 * (2 * v - 1) = y0 + δ / 2 * (2 * v' - 1) := h8
      linarith
    rcases mul_eq_zero.1 h9 with h | h <;> linarith
  -- the times near the middle
  have h4 : ContinuousWithinAt (fun x => (value (G (X x))).re) (Icc a b) x0 := by
    have h5 := ContinuousAt.comp_continuousWithinAt (f := fun x => G (X x)) (N59_2Fin.continuousAt_value' (hreal x0 hx0).1) (hGc x0 (hin x0 hx0).1)
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt h5
  have h5 : ContinuousAt (fun x => (value (G (X x))).re) x0 :=
    h4.continuousAt (mem_of_superset (Ioo_mem_nhds hx0.1 hx0.2) fun x hx => (hin x hx).1)
  obtain ⟨x1, x2, h6, h7⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((h5.eventually (Metric.ball_mem_nhds _ (half_pos hδ))).and (Ioo_mem_nhds hx0.1 hx0.2))
  obtain ⟨x3, h8, h9⟩ := exists_between h6.2
  obtain ⟨σ, rfl⟩ := k.surj x0 ⟨ha.trans (hin x0 hx0).1.1, (hin x0 hx0).2⟩
  have h10 : x3 < 1 := (hin x3 (h7 ⟨h6.1.trans h8, h9⟩).2).2
  obtain ⟨τ, rfl⟩ := k.surj x3 ⟨(kap_nonneg k σ).trans h8.le, h10⟩
  refine hR σ τ (k.mono.lt_iff_lt.1 h8) (Curve.ofFun f) (N11_3Fin.simple_ofFun hfc hfi) ?_
  rw [N5_2.trace_ofFun hfc]
  rintro _ ⟨v, hv, rfl⟩
  have h11 := h7 ⟨h6.1.trans_le (k.mono.monotone hv.1), (k.mono.monotone hv.2).trans_lt h9⟩
  obtain ⟨h12, h13⟩ := h11
  set y := (value (G (X (κ v)))).re
  have h14 : |y - y0| < δ / 2 := h12
  have h15 : F (realPt y) = X (κ v) := by
    have := (hGs _ (hin _ h13).1).2
    rw [(hreal _ h13).2] at this; exact this
  refine ⟨(y - y0) / δ + 1 / 2, ?_, ?_⟩
  · have h16 := abs_lt.1 h14
    have h17 : (y - y0) / δ < 1 / 2 := (div_lt_iff₀ hδ).2 (by linarith)
    have h18 : -(1 / 2) < (y - y0) / δ := (lt_div_iff₀ hδ).2 (by linarith)
    constructor <;> linarith
  · show coverDisk u (F (realPt (A _))) = pt (r.tip v)
    have h16 : A ((y - y0) / δ + 1 / 2) = y := by
      show y0 + δ / 2 * (2 * ((y - y0) / δ + 1 / 2) - 1) = y
      field_simp; ring
    rw [h16, h15, hX, cover_run hA h0 k]

end IGBlueprint.Lib.N64_8Fin
