import IGBlueprint.Lib.N63_5FinAwy

/-!
# Node 63.5: a loop of two arms winds once about the points just above the segment

`dip_wind`: two arms of the closed half-plane from one point to `a < 0` and to `b > 0`, closed by a curve which goes through `0` and below the real point `x₀`.
The loop winds once about `x₀`, so also about the points close to `x₀`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N68_2Fin (Lft Ext loop cturns_run)
open IGBlueprint.Lib.N68_3Fin (upp upp_of upp_pos upp_neg)

/-- The closing curve: the segment from `a` to `b`, pushed down away from `0`. -/
def dipF (a b : ℝ) (t : ℝ) : Sph :=
  pt (((a + t * (b - a) : ℝ) : ℂ) - ((|a + t * (b - a)| * ((a + t * (b - a) - a) * (b - (a + t * (b - a)))) : ℝ) : ℂ) * Complex.I)

def dip (a b : ℝ) : Curve := Curve.ofFun (dipF a b)

theorem dipF_cont (a b : ℝ) : Continuous (dipF a b) := OnePoint.continuous_coe.comp (by fun_prop)

theorem dip_run {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ r ∈ Icc (0 : ℝ) 1, (dip a b).run t = dipF a b r := by
  have h : (dip a b).run t ∈ (dip a b).trace := ⟨t, ht, rfl⟩
  unfold dip at h ⊢
  rw [N5_2.trace_ofFun (dipF_cont a b).continuousOn] at h
  obtain ⟨r, hr, e⟩ := h
  exact ⟨r, hr, e.symm⟩

theorem dip_ends (a b : ℝ) : (dip a b).start = realPt a ∧ (dip a b).finish = realPt b := by
  unfold dip
  rw [N4_3Rep.start_ofFun (dipF_cont a b).continuousOn, N37_4Fin.finish_ofFun (dipF_cont a b).continuousOn]
  constructor
  · unfold dipF realPt; congr 1; simp
  · unfold dipF realPt; congr 1; simp

variable {a b x₀ : ℝ}

/-- The points of the closing curve are below the real line, and not at `x₀`. -/
theorem dipF_val (h1 : a < x₀) (h2 : x₀ < b) (h0 : x₀ ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (value (dipF a b t)).im ≤ 0 ∧ value (dipF a b t) ≠ (x₀ : ℂ) := by
  have hab : 0 < b - a := by linarith
  set y := a + t * (b - a) with hy
  have y1 : a ≤ y := by nlinarith [ht.1]
  have y2 : y ≤ b := by nlinarith [ht.2]
  have e : value (dipF a b t) = (y : ℂ) - ((|y| * ((y - a) * (b - y)) : ℝ) : ℂ) * Complex.I := rfl
  have hre : (value (dipF a b t)).re = y := by rw [e]; simp
  have him : (value (dipF a b t)).im = -(|y| * ((y - a) * (b - y))) := by rw [e]; simp
  refine ⟨?_, fun h => ?_⟩
  · rw [him]
    have := mul_nonneg (abs_nonneg y) (mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 y2))
    linarith
  · have h3 : y = x₀ := by rw [← hre, h]; exact Complex.ofReal_re _
    have h4 : (value (dipF a b t)).im = 0 := by rw [h]; exact Complex.ofReal_im _
    rw [him, h3] at h4
    have := mul_pos (abs_pos.2 h0) (mul_pos (sub_pos.2 h1) (sub_pos.2 h2))
    linarith

theorem dip_ext (ha : a < 0) (hb : 0 < b) : (dip a b).openTrace ⊆ halfᶜ ∧ pt 0 ∈ (dip a b).trace ∧ pole ∉ (dip a b).trace := by
  have hx : a < b / 2 ∧ b / 2 < b ∧ b / 2 ≠ 0 := ⟨by linarith, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ hy
    obtain ⟨r, hr, e⟩ := dip_run (a := a) (b := b) (Ioo_subset_Icc_self ht)
    rw [e] at hy
    have h1 := (dipF_val hx.1 hx.2.1 hx.2.2 hr).1
    obtain ⟨v, hv, e'⟩ := hy
    rw [← e'] at h1
    exact absurd (show 0 < v.im from hv) (not_lt.2 h1)
  · unfold dip
    rw [N5_2.trace_ofFun (dipF_cont a b).continuousOn]
    have hab : 0 < b - a := by linarith
    refine ⟨-a / (b - a), ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
    unfold dipF
    rw [show a + -a / (b - a) * (b - a) = 0 by rw [div_mul_cancel₀ _ hab.ne']; ring]
    simp
  · rintro ⟨t, ht, e⟩
    obtain ⟨r, -, e'⟩ := dip_run (a := a) (b := b) ht
    exact OnePoint.coe_ne_infty _ (e'.symm.trans e)

/-- An argument in the closed lower half-plane. -/
theorem low_arg {z : ℂ} (h : z.im ≤ 0) (h0 : z ≠ 0) : ArgOf (upp (-z) - π) z ∧ -Complex.I * -z ∈ Complex.slitPlane := by
  obtain ⟨h1, h2⟩ := upp_of (z := -z) (by simpa using h) (neg_ne_zero.2 h0)
  refine ⟨?_, h2⟩
  have h3 := N27_3Fin.argOf_neg' h1
  rwa [neg_neg] at h3

theorem upp_lft {f : ℝ → ℂ} {x : ℂ} {p q : ℝ} (hf : ContinuousOn f (Icc p q)) (h : ∀ t ∈ Icc p q, 0 ≤ (f t - x).im ∧ f t ≠ x) :
    Lft f x p q fun t => upp (f t - x) := by
  refine ⟨fun t ht => ?_, fun t ht => (upp_of (h t ht).1 (sub_ne_zero.2 (h t ht).2)).1⟩
  have h1 : ContinuousWithinAt (fun t => -Complex.I * (f t - x)) (Icc p q) t := continuousWithinAt_const.mul ((hf t ht).sub continuousWithinAt_const)
  exact (ContinuousAt.comp_continuousWithinAt (f := fun t => -Complex.I * (f t - x)) (g := Complex.arg)
    (Complex.continuousAt_arg (upp_of (h t ht).1 (sub_ne_zero.2 (h t ht).2)).2) h1).add continuousWithinAt_const

theorem low_lft' {f : ℝ → ℂ} {x : ℂ} {p q : ℝ} (hf : ContinuousOn f (Icc p q)) (h : ∀ t ∈ Icc p q, (f t - x).im ≤ 0 ∧ f t ≠ x) :
    Lft f x p q fun t => upp (-(f t - x)) - π := by
  refine ⟨fun t ht => ?_, fun t ht => (low_arg (h t ht).1 (sub_ne_zero.2 (h t ht).2)).1⟩
  have h1 : ContinuousWithinAt (fun t => -Complex.I * -(f t - x)) (Icc p q) t := continuousWithinAt_const.mul ((hf t ht).sub continuousWithinAt_const).neg
  exact ((ContinuousAt.comp_continuousWithinAt (f := fun t => -Complex.I * -(f t - x)) (g := Complex.arg)
    (Complex.continuousAt_arg (low_arg (h t ht).1 (sub_ne_zero.2 (h t ht).2)).2) h1).add continuousWithinAt_const).sub continuousWithinAt_const

/-- **The loop winds once about the points close to `x₀`.** -/
theorem dip_wind {Y : Side → Curve} (h1 : ∀ s, (Y s).trace ⊆ closure half) (h2 : ∀ s, pole ∉ (Y s).trace) (h3 : ∀ s, (Y s).start = (Y s.opp).start)
    (hr : (Y .right).finish = realPt a) (hl : (Y .left).finish = realPt b) (ha : a < x₀) (hb : x₀ < b) (h0 : x₀ ≠ 0) (hx : ∀ s, realPt x₀ ∉ (Y s).trace) :
    ∃ r > 0, ∀ p ∈ ball (x₀ : ℂ) r, (loop Y (dip a b)).winds p 1 := by
  have hp : pole ∉ (dip a b).trace := by
    rintro ⟨t, ht, e⟩
    obtain ⟨r, -, e'⟩ := dip_run (a := a) (b := b) ht
    exact OnePoint.coe_ne_infty _ (e'.symm.trans e)
  have hE : Ext Y (dip a b) := ⟨h3, (dip_ends a b).1.trans hr.symm, (dip_ends a b).2.trans hl.symm, hp⟩
  have hv : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (value ((Y s).run t) - (x₀ : ℂ)).im ∧ value ((Y s).run t) ≠ x₀ := fun s t ht => by
    have m : (Y s).run t ∈ (Y s).trace := ⟨t, ht, rfl⟩
    have np : (Y s).run t ≠ pole := fun e => h2 s (e ▸ m)
    have ev := N47_2Fin.pt_value np
    refine ⟨?_, fun e => hx s ?_⟩
    · have h4 := h1 s m
      rw [← ev] at h4
      have h5 : 0 ≤ (value ((Y s).run t)).im := N1_1.mem_closure_half h4
      simpa using h5
    · rw [e] at ev; show pt (x₀ : ℂ) ∈ _; rw [ev]; exact m
  have c1 := fun s => cturns_run (h2 s) (upp_lft (N31_7Fin.continuousOn_value (h2 s)) (hv s))
  have c2 := cturns_run hp (low_lft' (x := (x₀ : ℂ)) (N31_7Fin.continuousOn_value hp) fun t ht => by
    obtain ⟨r, hr, e⟩ := dip_run (a := a) (b := b) ht
    have h4 := dipF_val ha hb h0 hr
    show (value ((dip a b).run t) - (x₀ : ℂ)).im ≤ 0 ∧ value ((dip a b).run t) ≠ x₀
    rw [e]
    exact ⟨by simpa using h4.1, h4.2⟩)
  obtain ⟨n, hn, hw, -⟩ := hE.index (c1 .right) c2 (c1 .left)
  have e0 : value ((Y .right).run 0) = value ((Y .left).run 0) := congrArg value (h3 .right)
  have e1 : value ((Y .right).run 1) = (a : ℂ) := congrArg value hr
  have e2 : value ((Y .left).run 1) = (b : ℂ) := congrArg value hl
  have e3 : value ((dip a b).run 0) = (a : ℂ) := congrArg value (dip_ends a b).1
  have e4 : value ((dip a b).run 1) = (b : ℂ) := congrArg value (dip_ends a b).2
  simp only [e0, e1, e2, e3, e4] at hn
  have k1 : upp ((a : ℂ) - x₀) = π := by rw [← Complex.ofReal_sub]; exact upp_neg (by linarith)
  have k2 : upp ((b : ℂ) - x₀) = 0 := by rw [← Complex.ofReal_sub]; exact upp_pos (by linarith)
  have k3 : upp (-((a : ℂ) - x₀)) = 0 := by rw [← Complex.ofReal_sub, ← Complex.ofReal_neg]; exact upp_pos (by linarith)
  have k4 : upp (-((b : ℂ) - x₀)) = π := by rw [← Complex.ofReal_sub, ← Complex.ofReal_neg]; exact upp_neg (by linarith)
  rw [k1, k2, k3, k4] at hn
  have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have n1 : n = 1 := by
    have : (n : ℝ) * fullTurn = 1 * fullTurn := by rw [← hn]; unfold fullTurn; ring
    exact_mod_cast mul_right_cancel₀ hpi.ne' this
  rw [n1] at hw
  -- the points close to `x₀`
  have hx0 : realPt x₀ ∉ (loop Y (dip a b)).trace := fun h => by
    rcases hE.trace h with (h | ⟨t, ht, e⟩) | h
    · exact hx _ h
    · obtain ⟨r, hr, e'⟩ := dip_run (a := a) (b := b) ht
      refine (dipF_val ha hb h0 hr).2 ?_
      rw [← e', e]; rfl
    · exact hx _ h
  have ho : IsOpen {p : ℂ | pt p ∉ (loop Y (dip a b)).trace} := (N9_8.isClosed_trace _).isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨r, hr, hb'⟩ := Metric.isOpen_iff.1 ho (x₀ : ℂ) hx0
  refine ⟨r, hr, fun p hp' => ?_⟩
  obtain ⟨m, hm⟩ := N31_7Fin.winds_exists hw.1 hw.2.1 (hb' hp')
  have := N31_7Fin.winds_const (convex_ball (x₀ : ℂ) r).isPreconnected (disjoint_left.2 fun v hv => hb' hv) (mem_ball_self hr) hp' hw hm
  rw [this]; exact hm

end IGBlueprint.Lib.N63_5Fin
