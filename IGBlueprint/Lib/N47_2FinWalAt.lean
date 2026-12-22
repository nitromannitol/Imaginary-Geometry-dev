import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N47_2FinTipCha

/-!
# Node 47.2, the two walks: a state at a real point

`At k b s f c ch A p`: the outward state `c` has traced `A`, stands at the real point `p`, has the chart `ch` of the
first paper, and the whole real ray beyond `p` on the side `s` is still visible. `At.hts`: the heights of its word are
the heights of `b` near the visible points. `At.read`: the reading of the outgoing word is the reading of `b` beyond `p`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE (Chart)
open IGBlueprint.Lib.N47_2FinTip (Cht)
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {k : ℝ} {b : Steps} {s e : Side} {f : HField} {c : Outward} {ch : Chart} {A : Set ℂ} {p : ℝ}
  {u : BoundaryPlan} {i : BoundaryTurn}

/-- The height of `b` just beyond `x` on the side `s`. -/
def outLim (b : Steps) (s : Side) (x : ℝ) : ℝ := s.select (leftLim b.value x) (rightLim b.value x)

/-- The reading of `b` just beyond `x` on the side `s`, for the angle `θ`. -/
def outRead (k : ℝ) (b : Steps) (θ : ℝ) (s : Side) (x : ℝ) : ℝ := -1 + s.sign * (outLim b s x + θ * chi k) / lam k

/-- The points beyond `y` on the side `e`. -/
def far (e : Side) (y : ℝ) : Set ℝ := {z | e.sign * y < e.sign * z}

theorem far_right (y : ℝ) : far .right y = Ioi y := by ext z; simp [far, Side.sign]

theorem far_left (y : ℝ) : far .left y = Iio y := by ext z; simp [far, Side.sign]

theorem ray_eq (s : Side) : s.ray = far s 0 := by ext z; simp [far, Side.ray]

/-- **A walk at a real point.** -/
structure At (k : ℝ) (b : Steps) (s : Side) (f : HField) (c : Outward) (ch : Chart) (A : Set ℂ) (p : ℝ) : Prop where
  live : c.state.done = false
  idx : c.index = 0
  cht : Cht k c.state ch f
  set : c.state.past.finiteTrace = A
  tip : c.state.chart (pt 0) = realPt p
  out : ∀ x ∈ far s p, ∃ y ∈ s.ray, ch.1 x = y ∧ c.state.chart (realPt y) = realPt x
  inn : ∀ y ∈ s.ray, ∃ x ∈ far s p, c.state.chart (realPt y) = realPt x ∧ realPt x ∉ c.state.past.trace
  mks : ∀ y ∈ s.ray, ∀ x, c.state.chart (realPt y) = realPt x →
    (y ∈ c.state.w.marks ↔ x ∈ jumpSet b.value b.changes)

/-- The real part of the chart on the real line is continuous where it is finite. -/
theorem real_cont {g : SphereMap} {q : Curve} (hg : Geo g q) {y x : ℝ} (h : g (realPt y) = realPt x) :
    Tendsto (fun z : ℝ => (value (g (realPt z))).re) (𝓝 y) (𝓝 x) := by
  have h2 : Tendsto realPt (𝓝 y) (𝓝[closure half] (realPt y)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto y,
      Eventually.of_forall fun z => N6_4Fin.realPt_mem z⟩
  have h3 := (hg.cont _ (N6_4Fin.realPt_mem y)).tendsto.comp h2
  have h4 : g (realPt y) ≠ pole := by rw [h]; exact realPt_ne_pole x
  have h5 := (Complex.continuous_re.tendsto _).comp ((N4_5.continuousAt_value h4).tendsto.comp h3)
  have h6 : (value (g (realPt y))).re = x := by rw [h]; rfl
  rw [h6] at h5
  exact h5

/-- Near a visible point the images are near its image, on the same side. -/
theorem At.app (h : At k b s f c ch A p) (hg : Geo c.state.chart c.state.past) {y₀ x₀ : ℝ}
    (h0 : (y₀ = 0 ∧ x₀ = p ∧ e = s) ∨ (y₀ ∈ s.ray ∧ c.state.chart (realPt y₀) = realPt x₀)) {U : Set ℝ} (hU : U ∈ 𝓝 x₀) :
    ∀ᶠ y in 𝓝[far e y₀] y₀, y ∈ s.ray ∧ ∃ x ∈ U, x ∈ far e x₀ ∧ c.state.chart (realPt y) = realPt x ∧
      realPt x ∉ c.state.past.trace := by
  have hc : c.state.chart (realPt y₀) = realPt x₀ := by
    rcases h0 with ⟨rfl, rfl, -⟩ | h0
    · rw [N7_3Fin.realPt_zero]; exact h.tip
    · exact h0.2
  have hray : ∀ᶠ y in 𝓝[far e y₀] y₀, y ∈ s.ray := by
    rcases h0 with ⟨rfl, -, rfl⟩ | h0
    · rw [← ray_eq]; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds h0.1)
  filter_upwards [hray, self_mem_nhdsWithin, nhdsWithin_le_nhds ((real_cont hg hc).eventually hU)] with y h1 h2 h3
  obtain ⟨x, hx, h4, h5⟩ := h.inn y h1
  have h6 : (value (c.state.chart (realPt y))).re = x := by rw [h4]; rfl
  rw [h6] at h3
  refine ⟨h1, x, h3, ?_, h4, h5⟩
  rcases h0 with ⟨-, rfl, rfl⟩ | ⟨h0, h7⟩
  · exact hx
  · have h2' : e.sign * y₀ < e.sign * y := h2
    obtain ⟨x', -, h8, h9⟩ := h.inn y₀ h0
    obtain rfl := N7_3Fin.realPt_inj (h8.symm.trans h7)
    by_cases he : e = s
    · subst he
      obtain ⟨x'', h10, -, h11⟩ := hg.mono e y₀ h0 y h2' x' h8 h9
      obtain rfl := N7_3Fin.realPt_inj (h10.symm.trans h4)
      exact h11
    · have hs := sign_opp he
      obtain ⟨x'', h10, -, h11⟩ := hg.mono s y h1 y₀ (by rw [hs] at h2'; linarith) x h4 h5
      obtain rfl := N7_3Fin.realPt_inj (h10.symm.trans h8)
      show e.sign * x'' < e.sign * x
      rw [hs]; linarith

theorem outLim_near (hb : b.valid) (e : Side) (x : ℝ) :
    {z | z ∈ far e x → z ∉ b.changes ∧ b.value z = outLim b e x} ∈ 𝓝 x := by
  cases e
  · have h1 := N5_2Fin.eventually_limL hb (y := x)
    rw [far_left]
    exact mem_nhdsWithin_iff_eventually.1 h1
  · have h1 := N5_2Fin.eventually_limR hb (y := x)
    rw [far_right]
    exact mem_nhdsWithin_iff_eventually.1 h1

theorem near_finite {S : Set ℝ} (hS : S.Finite) (e : Side) (y : ℝ) : ∀ᶠ z in 𝓝[far e y] y, z ∉ S := by
  have h := (hS.subset (sdiff_subset (t := {y}))).isClosed.isOpen_compl.mem_nhds
    (show y ∈ (S \ {y})ᶜ from fun h => h.2 rfl)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with r h1 h2 h3
  refine h1 ⟨h3, fun h4 => ?_⟩
  have h5 : e.sign * y < e.sign * r := h2
  rw [mem_singleton_iff.1 h4] at h5
  exact lt_irrefl _ h5

/-- **The heights of the word near the visible points.** -/
theorem At.hts (h : At k b s f c ch A p) (hb : b.valid) (hf : Fit k b u c.state.chart c.state.past c.state.w c.state.last)
    {y₀ x₀ : ℝ} (h0 : (y₀ = 0 ∧ x₀ = p ∧ e = s) ∨ (y₀ ∈ s.ray ∧ c.state.chart (realPt y₀) = realPt x₀)) :
    ∀ᶠ y in 𝓝[far e y₀] y₀, c.state.w.heights k y = outLim b e x₀ + c.state.last * chi k := by
  obtain ⟨S, hS, h1⟩ := hf.vis
  filter_upwards [h.app hf.geo h0 (outLim_near hb e x₀), near_finite hS e y₀] with y ⟨h2, x, h3, h4, h5, h6⟩ h7
  have h8 := h1 s y h2 h7 x h5 h6
  rw [(h3 h4).2] at h8
  linarith

theorem far_neBot (e : Side) (y : ℝ) : (𝓝[far e y] y).NeBot := by
  cases e
  · rw [far_left]; infer_instance
  · rw [far_right]; infer_instance

/-- **The reading beyond the point.** -/
theorem At.read (h : At k b s f c ch A p) (hk : 0 < k) (hb : b.valid)
    (hf : Fit k b u c.state.chart c.state.past c.state.w c.state.last) (θ : ℝ) :
    (c.state.turn k θ).cum s 0 = outRead k b θ s p := by
  have h1 := h.hts hb hf (y₀ := 0) (x₀ := p) (e := s) (Or.inl ⟨rfl, rfl, rfl⟩)
  have hc : ∀ᶠ y in 𝓝[far s 0] (0 : ℝ), (c.state.turn k θ).cum s |y| = (c.state.turn k θ).cum s 0 := by
    have h2 := cum_right (c.state.turn k θ) s 0
    have h3 : Tendsto (fun y : ℝ => |y|) (𝓝[far s 0] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := far s 0))
        rwa [abs_zero] at this
      · filter_upwards [self_mem_nhdsWithin] with y hy
        rw [← ray_eq] at hy
        exact abs_pos.2 (ray_ne hy)
    exact h3.eventually h2
  have := far_neBot s 0
  obtain ⟨y, h2, h3, h4, h5⟩ := (h1.and (hc.and ((near_finite (N7_1H.finite_marks c.state.w) s 0).and
    self_mem_nhdsWithin))).exists
  replace h5 : y ∈ s.ray := by rw [ray_eq]; exact h5
  rw [← h3, turn_eq, cum_heights hk (turnW_ordered hf.ord _) h5 (by rw [turnW_marks]; exact h4),
    turnW_heights hk _ _ (ray_ne h5), h2]
  unfold outRead
  congr 3
  ring

/-- The reading on the hidden side is not a threshold. -/
theorem back_read (hk : flowing k) (hf : Fit k b u c.state.chart c.state.past c.state.w c.state.last) (hi : i ∈ u)
    (h1 : ∀ᶠ y in 𝓝[far e 0] (0 : ℝ), c.state.chart (realPt y) ∈ c.state.past.trace) :
    -2 < (c.state.turn k i.θ).cum e 0 := by
  have h2 := cum_right (c.state.turn k i.θ) e 0
  have h3 : Tendsto (fun y : ℝ => |y|) (𝓝[far e 0] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := far e 0))
      rwa [abs_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← ray_eq] at hy
      exact abs_pos.2 (ray_ne hy)
  have := far_neBot e 0
  obtain ⟨y, h4, h5, h6, h7⟩ := (h1.and ((h3.eventually h2).and ((near_finite (N7_1H.finite_marks c.state.w) e 0).and
    self_mem_nhdsWithin))).exists
  replace h7 : y ∈ e.ray := by rw [ray_eq]; exact h7
  have h8 := hf.hidden hk.1 hi h7 h6 h4
  rw [← turn_eq, h5] at h8
  unfold avoid at h8
  linarith [hk.1]

end IGBlueprint.Lib.N47_2Fin.Wal
