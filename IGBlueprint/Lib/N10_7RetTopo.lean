import Mathlib
import LQGMetric.Topo.RectMeet

/-! The two sides of a small level set of a half-plane map, for `ret107` of node 10.7. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N10_7

/-- Points of the upper half plane where `f` is small. -/
def smallSet (f : ℂ → ℂ) (R : ℝ) : Set ℂ := {y | 0 < y.im ∧ ‖f y‖ < R}

theorem isOpen_smallSet {f : ℂ → ℂ} {R : ℝ} (hf : ContinuousOn f {z | 0 ≤ z.im}) :
    IsOpen (smallSet f R) := by
  have hc : ContinuousOn (fun z => ‖f z‖) {z : ℂ | 0 < z.im} :=
    (hf.mono fun z (hz : 0 < z.im) => (le_of_lt hz : (0 : ℝ) ≤ z.im)).norm
  exact hc.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im) isOpen_Iio

private theorem half_ball {f : ℂ → ℂ} {R : ℝ} (hf : ContinuousOn f {z | 0 ≤ z.im})
    {x : ℝ} (hx : ‖f x‖ < R) :
    ∃ δ > 0, ∀ z ∈ ball (x : ℂ) δ, 0 ≤ z.im → ‖f z‖ < R := by
  have h := (hf (x : ℂ) (by simp)).norm
  have h2 := h.tendsto.eventually (isOpen_Iio.mem_nhds hx)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h2
  exact ⟨δ, hδ, fun z hz hzi => hsub ⟨hz, hzi⟩⟩

private theorem convex_half (x : ℂ) (δ : ℝ) : Convex ℝ (ball x δ ∩ {z : ℂ | 0 < z.im}) :=
  (convex_ball x δ).inter (convex_halfSpace_im_gt 0)

private theorem mem_closure_half (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (x : ℂ) ∈ closure (ball (x : ℂ) δ ∩ {z : ℂ | 0 < z.im}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := min ε δ / 2 with ht
  have ht0 : 0 < t := by have := lt_min hε hδ; positivity
  have htδ : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_right _ _)
  have htε : t < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_left _ _)
  have hd : dist ((x : ℂ) + (t : ℂ) * Complex.I) (x : ℂ) = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ht0.le]
  refine ⟨(x : ℂ) + (t : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, hd]; exact htδ
  · simpa using ht0
  · rw [dist_comm, hd]; exact htε

private theorem segment_im {x : ℝ} {p z : ℂ} (hp : 0 < p.im)
    (hz : z ∈ segment ℝ (x : ℂ) p) : z = (x : ℂ) ∨ 0 < z.im := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rcases hb.eq_or_lt with h | h
  · left
    have : a = 1 := by linarith
    rw [← h, this]; simp
  · right
    simp [Complex.smul_im]
    exact mul_pos h hp

private theorem continuousOn_log_closed :
    ContinuousOn Complex.log ({z : ℂ | 0 ≤ z.im} \ {0}) := by
  rintro z ⟨hz, hz0⟩
  by_cases h : z ∈ Complex.slitPlane
  · exact (continuousAt_clog h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have hre : z.re < 0 := by
      refine lt_of_le_of_ne h.1 fun h0 => hz0 ?_
      exact Complex.ext h0 h.2
    exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre h.2).mono diff_subset

/-- No connected open set of small values reaches both sides of the origin, when a connected
set of large values joins the origin to infinity. -/
private theorem no_bridge {f : ℂ → ℂ} {R : ℝ} (hf : ContinuousOn f {z | 0 ≤ z.im})
    {B : Set ℂ} (hBo : IsOpen B) (hBc : IsConnected B) (hBH : B ⊆ {z | 0 < z.im})
    (hBf : ∀ y ∈ B, R < ‖f y‖) (h0 : (0 : ℂ) ∈ closure B) (hinf : ∀ M : ℝ, ∃ y ∈ B, M < ‖y‖)
    {C : Set ℂ} (hCo : IsOpen C) (hCc : IsConnected C) (hCV : C ⊆ smallSet f R)
    {x₁ x₂ : ℝ} (hx₁ : x₁ < 0) (hx₂ : 0 < x₂) (hf₁ : ‖f x₁‖ < R) (hf₂ : ‖f x₂‖ < R)
    (hc₁ : (x₁ : ℂ) ∈ closure C) (hc₂ : (x₂ : ℂ) ∈ closure C) : False := by
  set T : Set ℂ := {z | 0 ≤ z.im ∧ z ≠ 0 ∧ ‖f z‖ < R} with hT
  have hx₁0 : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₁.ne
  have hx₂0 : (x₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₂.ne'
  -- a path in `T` from `x₁` to `x₂`
  have foot : ∀ x : ℝ, (x : ℂ) ≠ 0 → ‖f x‖ < R → (x : ℂ) ∈ closure C →
      ∃ p ∈ C, JoinedIn T (x : ℂ) p := by
    intro x hx0 hfx hcx
    obtain ⟨δ, hδ, hball⟩ := half_ball hf hfx
    obtain ⟨p, hpC, hpd⟩ := Metric.mem_closure_iff.1 hcx δ hδ
    have hpb : p ∈ ball (x : ℂ) δ := by rwa [mem_ball, dist_comm]
    have hpim := (hCV hpC).1
    refine ⟨p, hpC, JoinedIn.of_segment_subset fun z hz => ?_⟩
    have hzb : z ∈ ball (x : ℂ) δ :=
      (convex_ball (x : ℂ) δ).segment_subset (mem_ball_self hδ) hpb hz
    rcases segment_im hpim hz with h | h
    · subst h
      exact ⟨by simp, hx0, hfx⟩
    · refine ⟨h.le, fun h' => ?_, hball z hzb h.le⟩
      rw [h'] at h; simp at h
  obtain ⟨p₁, hp₁, j₁⟩ := foot x₁ hx₁0 hf₁ hc₁
  obtain ⟨p₂, hp₂, j₂⟩ := foot x₂ hx₂0 hf₂ hc₂
  have hCT : C ⊆ T := by
    intro z hz
    have h := hCV hz
    refine ⟨h.1.le, fun h' => ?_, h.2⟩
    have := h.1
    rw [h'] at this; simp at this
  have jm : JoinedIn T p₁ p₂ :=
    (((hCo.isConnected_iff_isPathConnected).1 hCc).joinedIn p₁ hp₁ p₂ hp₂).mono hCT
  have j : JoinedIn T (x₁ : ℂ) (x₂ : ℂ) := (j₁.trans jm).trans j₂.symm
  obtain ⟨α, hα⟩ := j
  have hαT : ∀ t : ℝ, α.extend t ∈ T := by
    intro t
    exact hα (projIcc 0 1 zero_le_one t)
  obtain ⟨tmin, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (α.continuous_extend.norm.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨tmax, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (α.continuous_extend.norm.continuousOn (s := Icc (0 : ℝ) 1))
  have hmpos : 0 < ‖α.extend tmin‖ := norm_pos_iff.2 (hαT tmin).2.1
  -- a path in `B` from near the origin to far away
  obtain ⟨q₀, hq₀, hq₀n⟩ := Metric.mem_closure_iff.1 h0 _ hmpos
  rw [dist_zero_left] at hq₀n
  obtain ⟨q₁, hq₁, hq₁n⟩ := hinf ‖α.extend tmax‖
  obtain ⟨β, hβ⟩ := ((hBo.isConnected_iff_isPathConnected).1 hBc).joinedIn q₀ hq₀ q₁ hq₁
  have hβB : ∀ t : ℝ, β.extend t ∈ B := by
    intro t
    exact hβ (projIcc 0 1 zero_le_one t)
  have hβ0 : ∀ t : ℝ, β.extend t ≠ 0 := by
    intro t h
    have := hBH (hβB t)
    rw [h] at this; simp at this
  set a : ℝ := Real.log ‖q₀‖ with ha
  set b : ℝ := Real.log ‖q₁‖ with hb
  have hq₀0 : 0 < ‖q₀‖ := by
    have := hβ0 0
    rw [β.extend_zero] at this
    exact norm_pos_iff.2 this
  have hαlo : ∀ t ∈ Icc (0 : ℝ) 1, a < Real.log ‖α.extend t‖ := fun t ht =>
    Real.log_lt_log hq₀0 (hq₀n.trans_le (hmin ht))
  have hαhi : ∀ t ∈ Icc (0 : ℝ) 1, Real.log ‖α.extend t‖ < b := fun t ht =>
    Real.log_lt_log (norm_pos_iff.2 (hαT t).2.1) ((hmax ht).trans_lt hq₁n)
  have hab : a ≤ b := ((hαlo 0 ⟨le_rfl, zero_le_one⟩).trans (hαhi 0 ⟨le_rfl, zero_le_one⟩)).le
  -- the two curves in logarithmic coordinates
  set γ : ℝ → ℂ := fun t =>
    ((max a (min b (Complex.log (β.extend t)).re) : ℝ) : ℂ) +
      ((Complex.log (β.extend t)).im : ℂ) * Complex.I with hγ
  set δ : ℝ → ℂ := fun t => Complex.log (α.extend t) with hδ
  have hlogβ : Continuous fun t => Complex.log (β.extend t) := by
    refine continuousOn_log_closed.comp_continuous β.continuous_extend fun t => ?_
    exact ⟨(le_of_lt (hBH (hβB t)) : (0 : ℝ) ≤ (β.extend t).im), hβ0 t⟩
  have hlogα : Continuous δ := by
    refine continuousOn_log_closed.comp_continuous α.continuous_extend fun t => ?_
    exact ⟨(hαT t).1, (hαT t).2.1⟩
  have hγc : Continuous γ := by
    refine Continuous.add ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.min (Complex.continuous_re.comp hlogβ)))
    · exact (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hlogβ)).mul
        continuous_const
  have hγre : ∀ t, (γ t).re = max a (min b (Complex.log (β.extend t)).re) := by
    intro t; simp [hγ]
  have hγim : ∀ t, (γ t).im = (Complex.log (β.extend t)).im := by
    intro t; simp [hγ]
  have hγm : MapsTo γ (Icc 0 1) (LQGMetric.RectCross.rect a b 0 π) := by
    intro t _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hγre]; exact le_max_left _ _
    · rw [hγre]; exact max_le hab (min_le_left _ _)
    · rw [hγim, Complex.log_im]; exact Complex.arg_nonneg_iff.2 (le_of_lt (hBH (hβB t)))
    · rw [hγim, Complex.log_im]; exact Complex.arg_le_pi _
  have hδm : MapsTo δ (Icc 0 1) (LQGMetric.RectCross.rect a b 0 π) := by
    intro t ht
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [hδ, Complex.log_re]; exact (hαlo t ht).le
    · simp only [hδ, Complex.log_re]; exact (hαhi t ht).le
    · simp only [hδ, Complex.log_im]; exact Complex.arg_nonneg_iff.2 (hαT t).1
    · simp only [hδ, Complex.log_im]; exact Complex.arg_le_pi _
  have hγ0 : (γ 0).re = a := by
    rw [hγre, β.extend_zero, Complex.log_re, ← ha, min_eq_right hab, max_self]
  have hγ1 : (γ 1).re = b := by
    rw [hγre, β.extend_one, Complex.log_re, ← hb, min_self, max_eq_right hab]
  have hδ0 : (δ 0).im = π := by
    simp only [hδ, α.extend_zero, Complex.log_im]
    exact Complex.arg_ofReal_of_neg hx₁
  have hδ1 : (δ 1).im = 0 := by
    simp only [hδ, α.extend_one, Complex.log_im]
    exact Complex.arg_ofReal_of_nonneg hx₂.le
  obtain ⟨s, -, t, ht, hst⟩ := LQGMetric.RectMeet.rect_crossings_meet a b 0 π γ δ hγc.continuousOn
    hlogα.continuousOn hγm hδm hγ0 hγ1 hδ0 hδ1
  have hre : max a (min b (Complex.log (β.extend s)).re) = Real.log ‖α.extend t‖ := by
    rw [← hγre, hst]; simp only [hδ, Complex.log_re]
  have hre' : (Complex.log (β.extend s)).re = Real.log ‖α.extend t‖ := by
    have h1 := hαlo t ht
    have h2 := hαhi t ht
    rcases le_total (Complex.log (β.extend s)).re a with h | h
    · rw [min_eq_right (h.trans hab), max_eq_left h] at hre
      exact absurd hre h1.ne
    rcases le_total (Complex.log (β.extend s)).re b with h' | h'
    · rwa [min_eq_right h', max_eq_right h] at hre
    · rw [min_eq_left h', max_eq_right hab] at hre
      exact absurd hre h2.ne'
  have hlog : Complex.log (β.extend s) = Complex.log (α.extend t) := by
    refine Complex.ext ?_ ?_
    · rw [hre', Complex.log_re]
    · rw [← hγim, hst]
  have heq : β.extend s = α.extend t := by
    have := congrArg Complex.exp hlog
    rwa [Complex.exp_log (hβ0 s), Complex.exp_log (hαT t).2.1] at this
  have h1 := hBf _ (hβB s)
  rw [heq] at h1
  exact lt_asymm h1 (hαT t).2.2

/-- The small set splits into two open parts, each of which stays away from one half of the
real line. -/
theorem ret_split {f : ℂ → ℂ} {R : ℝ} (hf : ContinuousOn f {z | 0 ≤ z.im})
    {B : Set ℂ} (hBo : IsOpen B) (hBc : IsConnected B) (hBH : B ⊆ {z | 0 < z.im})
    (hBf : ∀ y ∈ B, R < ‖f y‖) (h0 : (0 : ℂ) ∈ closure B) (hinf : ∀ M : ℝ, ∃ y ∈ B, M < ‖y‖) :
    ∃ Vr Vl : Set ℂ, IsOpen Vr ∧ IsOpen Vl ∧ Vr ∪ Vl = smallSet f R ∧
      (∀ z ∈ closure Vr, 0 < z.im → z ∉ Vr → R ≤ ‖f z‖) ∧
      (∀ z ∈ closure Vl, 0 < z.im → z ∉ Vl → R ≤ ‖f z‖) ∧
      (∀ x : ℝ, x < 0 → (x : ℂ) ∈ closure Vr → R ≤ ‖f x‖) ∧
      (∀ x : ℝ, 0 < x → (x : ℂ) ∈ closure Vl → R ≤ ‖f x‖) := by
  set V := smallSet f R with hV
  have hVo : IsOpen V := isOpen_smallSet hf
  set Q : ℂ → Prop := fun y => ∃ x : ℝ, 0 < x ∧ ‖f x‖ < R ∧
    (x : ℂ) ∈ closure (connectedComponentIn V y) with hQ
  set Vr : Set ℂ := {y | y ∈ V ∧ Q y} with hVr
  set Vl : Set ℂ := {y | y ∈ V ∧ ¬ Q y} with hVl
  have hQeq : ∀ y z, z ∈ connectedComponentIn V y → (Q z ↔ Q y) := by
    intro y z hz
    simp only [hQ, connectedComponentIn_eq hz]
  have hmemC : ∀ y ∈ V, y ∈ connectedComponentIn V y := fun y hy => mem_connectedComponentIn hy
  have hCo : ∀ y, IsOpen (connectedComponentIn V y) := fun y => hVo.connectedComponentIn
  have hVro : IsOpen Vr := by
    refine isOpen_iff_forall_mem_open.2 fun y hy => ⟨connectedComponentIn V y, fun z hz => ?_,
      hCo y, hmemC y hy.1⟩
    exact ⟨connectedComponentIn_subset V y hz, (hQeq y z hz).2 hy.2⟩
  have hVlo : IsOpen Vl := by
    refine isOpen_iff_forall_mem_open.2 fun y hy => ⟨connectedComponentIn V y, fun z hz => ?_,
      hCo y, hmemC y hy.1⟩
    exact ⟨connectedComponentIn_subset V y hz, fun h => hy.2 ((hQeq y z hz).1 h)⟩
  -- relative closedness
  have hcl : ∀ z ∈ V, ∀ S : Set ℂ, z ∈ closure S → S ⊆ V →
      ∃ w ∈ S, w ∈ connectedComponentIn V z := by
    intro z hz S hzS _
    obtain ⟨w, hwC, hwS⟩ := mem_closure_iff.1 hzS _ (hCo z) (hmemC z hz)
    exact ⟨w, hwS, hwC⟩
  have hhalf : ∀ x : ℝ, ‖f x‖ < R → ∀ S : Set ℂ, S ⊆ V → (x : ℂ) ∈ closure S →
      ∃ w ∈ S, (x : ℂ) ∈ closure (connectedComponentIn V w) := by
    intro x hx S hSV hxS
    obtain ⟨δ, hδ, hball⟩ := half_ball hf hx
    have hUV : ball (x : ℂ) δ ∩ {z : ℂ | 0 < z.im} ⊆ V := fun z hz =>
      ⟨hz.2, hball z hz.1 (le_of_lt hz.2)⟩
    obtain ⟨w, hwS, hwd⟩ := Metric.mem_closure_iff.1 hxS δ hδ
    have hwU : w ∈ ball (x : ℂ) δ ∩ {z : ℂ | 0 < z.im} :=
      ⟨by rwa [mem_ball, dist_comm], (hSV hwS).1⟩
    refine ⟨w, hwS, closure_mono ?_ (mem_closure_half x hδ)⟩
    exact (convex_half _ _).isPreconnected.subset_connectedComponentIn hwU hUV
  have hconn : ∀ w ∈ V, IsConnected (connectedComponentIn V w) := fun w hw =>
    isConnected_connectedComponentIn_iff.2 hw
  refine ⟨Vr, Vl, hVro, hVlo, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases hq : Q y
      · exact Or.inl ⟨h, hq⟩
      · exact Or.inr ⟨h, hq⟩
  · intro z hz hzim hzn
    by_contra hlt
    have hzV : z ∈ V := ⟨hzim, not_le.1 hlt⟩
    obtain ⟨w, hw, hwC⟩ := hcl z hzV Vr hz fun w hw => hw.1
    exact hzn ⟨hzV, (hQeq z w hwC).1 hw.2⟩
  · intro z hz hzim hzn
    by_contra hlt
    have hzV : z ∈ V := ⟨hzim, not_le.1 hlt⟩
    obtain ⟨w, hw, hwC⟩ := hcl z hzV Vl hz fun w hw => hw.1
    exact hzn ⟨hzV, fun h => hw.2 ((hQeq z w hwC).2 h)⟩
  · intro x hx hxc
    by_contra hlt
    have hfx : ‖f x‖ < R := not_le.1 hlt
    obtain ⟨w, hw, hxC⟩ := hhalf x hfx Vr (fun w hw => hw.1) hxc
    obtain ⟨x₂, hx₂, hfx₂, hc₂⟩ := hw.2
    exact no_bridge hf hBo hBc hBH hBf h0 hinf (hCo w) (hconn w hw.1)
      (connectedComponentIn_subset V w) hx hx₂ hfx hfx₂ hxC hc₂
  · intro x hx hxc
    by_contra hlt
    have hfx : ‖f x‖ < R := not_le.1 hlt
    obtain ⟨w, hw, hxC⟩ := hhalf x hfx Vl (fun w hw => hw.1) hxc
    exact hw.2 ⟨x, hx, hfx, hxC⟩

end IGBlueprint.Lib.N10_7
