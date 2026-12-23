import IGBlueprint.Lib.N14_1FinTrcFwdBnd

/-!
# No return behind a low route: the bound

`no_ret`: a chord whose marks are in the high part behind a low route comes back to the high part with chance at most `1 / 2`, when `g` is large.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N10_7Fin (eA eA_pos)

attribute [-instance] curveTopology

/-- The width of the cluster. -/
def wid (g : ℝ) : ℝ := Real.exp (2 * π * (eA / g)) - 1

theorem wid_pos {g : ℝ} (hg : 0 < g) : 0 < wid g := by
  have := eA_pos
  have : 1 < Real.exp (2 * π * (eA / g)) := Real.one_lt_exp_iff.2 (by positivity)
  unfold wid; linarith

theorem wid_lim : Tendsto wid atTop (𝓝 0) := by
  have h1 : Tendsto (fun g : ℝ => 2 * π * (eA / g)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := eA)).div_atTop tendsto_id |>.const_mul (2 * π)
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  have h3 := h2.sub_const 1
  rw [Real.exp_zero, sub_self] at h3
  exact h3

theorem bound_lim {K₀ c C a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun g : ℝ => K₀ * Real.exp (-c * g) + C * (4 * wid g) ^ a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun g : ℝ => Real.exp (-c * g)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))
  have h2 : Tendsto (fun g : ℝ => (4 * wid g) ^ a) atTop (𝓝 0) := by
    have h3 : Tendsto (fun g : ℝ => 4 * wid g) atTop (𝓝 0) := by simpa using wid_lim.const_mul 4
    have h4 := (Real.continuousAt_rpow_const 0 a (.inr ha.le)).tendsto.comp h3
    rw [Real.zero_rpow ha.ne'] at h4
    exact h4
  simpa using (h1.const_mul K₀).add (h2.const_mul C)

/-- **No return behind a low route.** -/
theorem no_ret {k : ℝ} (hk : ordinary k) (N : ℕ) (B r : ℝ) (hB : 0 < B) (hr : -2 < r) : ∃ g₀ : ℝ, 1 ≤ g₀ ∧ ∀ g, g₀ ≤ g →
    ∀ (Φ : SphereMap) (w : Word) (j : Side) (β : ℝ) (K : Set Sph), Beh Φ w j β g K → w.legal → (∀ b, (⟨w, b⟩ : ChordData).bounded N B) →
      w.atSide j.opp = [] → w.total j = r → chordal k w {c | (c.trace ∩ Ret Φ (β + g)).Nonempty} ≤ 1 / 2 := by
  obtain ⟨M, hM, h1⟩ := cluster hk N B r hB hr
  obtain ⟨K₀, c, hK, hc, h2⟩ := sgl_ret hk hr
  obtain ⟨a, C, ha, hC, h3⟩ := N10_7Fin.cap_gen hk (r := min 0 r) (B := |r|) (lt_min (by norm_num) hr) (abs_nonneg r)
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hε : 0 < 1 / (2 * (M.toReal + 1)) := by positivity
  have e1 := (bound_lim (K₀ := K₀) (C := C) hc ha).eventually_lt_const hε
  have e2 := wid_lim.eventually_lt_const (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨g₀, hg⟩ := eventually_atTop.1 (e1.and e2)
  refine ⟨max 1 g₀, le_max_left _ _, fun g hg' Φ w j β K h hw hb ho ht => ?_⟩
  have g1 : 1 ≤ g := (le_max_left _ _).trans hg'
  obtain ⟨b1, b2⟩ := hg g ((le_max_right _ _).trans hg')
  have hδ := wid_pos (one_pos.trans_le g1)
  obtain ⟨x, hx, hxm⟩ : ∃ x : ℝ, 0 < x ∧ ∀ m ∈ w.atSide j, x ≤ |m.1| ∧ |m.1| ≤ (1 + wid g) * x := by
    by_cases he : w.atSide j = []
    · exact ⟨1, one_pos, fun m hm => by rw [he] at hm; simp at hm⟩
    · classical
      obtain ⟨m₀, m1, m2⟩ := (w.atSide j).toFinset.exists_min_image (fun m => |m.1|) (List.toFinset_nonempty_iff _ |>.2 he)
      rw [List.mem_toFinset] at m1
      refine ⟨|m₀.1|, abs_pos.2 (ray_ne (h.ray m₀ m1)), fun m hm => ⟨m2 m (List.mem_toFinset.2 hm), ?_⟩⟩
      have := h.ratio (one_pos.trans_le g1) m1 hm
      unfold wid; rwa [add_sub_cancel]
  have hw' : (sgl j (j.sign * x) r).legal := sgl_legal (by cases j <;> simp [Side.sign, hx.le]) hr
  have hwr := N5_2.ready_of_legal hw'
  have hP : IsProbabilityMeasure (chordal k (sgl j (j.sign * x) r)) := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hwr.1
  have c1 := h1 w j x (wid g) hx hδ (by linarith) hw hb ho ht hxm (Ret Φ (β + g)) (Ret.closed h.zp _)
  have c2 := h2 Φ w j β g K h g1 x hx
  have c3 := h3 (sgl j (j.sign * x) r) j hwr (fun σ z _ => (sgl_bdd j _ r).2 σ z) x hx (fun z _ => by
    rw [cum_sgl]; split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _) (4 * wid g) ⟨by linarith, by linarith⟩
  have c4 : (chordal k (sgl j (j.sign * x) r)).real {c | (c.trace ∩ pt '' closedBall ((j.sign * x : ℝ) : ℂ) (3 * (wid g * x))).Nonempty} ≤ C * (4 * wid g) ^ a := by
    refine (measureReal_mono ?_).trans c3
    rintro c ⟨p, hp, z, hz, rfl⟩
    exact ⟨z, hp, mem_ball.2 ((mem_closedBall.1 hz).trans_lt (by nlinarith [mul_pos hδ hx]))⟩
  have ofR : ∀ {S : Set Curve} {y : ℝ}, (chordal k (sgl j (j.sign * x) r)).real S ≤ y → chordal k (sgl j (j.sign * x) r) S ≤ ENNReal.ofReal y :=
    fun {S y} hS => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k (sgl j (j.sign * x) r)) S)]
      exact ENNReal.ofReal_le_ofReal hS
  have p1 : 0 ≤ C * (4 * wid g) ^ a := by positivity
  have p2 : 0 ≤ K₀ * Real.exp (-c * g) := by positivity
  calc _ ≤ _ := c1
    _ ≤ M * (ENNReal.ofReal (K₀ * Real.exp (-c * g)) + ENNReal.ofReal (C * (4 * wid g) ^ a)) := by gcongr; exacts [ofR c2, ofR c4]
    _ = ENNReal.ofReal (M.toReal * (K₀ * Real.exp (-c * g) + C * (4 * wid g) ^ a)) := by
      rw [← ENNReal.ofReal_add p2 p1, ENNReal.ofReal_mul hM0, ENNReal.ofReal_toReal hM]
    _ ≤ ENNReal.ofReal (1 / 2) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 := mul_le_mul_of_nonneg_left b1.le hM0
      refine h5.trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

end IGBlueprint.Lib.N14_1FinTrcFwd
