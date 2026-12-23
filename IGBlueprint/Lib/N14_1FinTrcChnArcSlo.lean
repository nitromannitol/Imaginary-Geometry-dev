import IGBlueprint.Lib.N14_1FinTrcChnArcSlt

/-!
# The chart of a slit: the stages of `Rat`

`slt_of`: `Slt` for the slit up to any time. `mark_out`, `mark_iff`: the places of the marks after the slit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not isOpen_half half_conn)
open IGBlueprint.Lib.N27_4Fin (zipMap trace_eta pt_zip zip_plate zip_eq)
open IGBlueprint.Lib.N65_1Fin (le_top')

local notation "I" => unitInterval

variable {w : Word} {a : Stage} {t : ℝ≥0}

theorem slt_ord (h : Rat w a) (ht : 0 < t) {i : Side} {x x' : ℝ} (hx : x ∈ i.ray) (hx' : x' ∈ i.ray) (hlt : |x'| ≤ |x|) {r : ℝ} (hr : r ∈ I)
    (he : a.zipChart t (realPt x) = slit a t r) : ∃ r' ∈ Icc r 1, a.zipChart t (realPt x') = slit a t r' := by
  have h0 : (0 : ℝ) < t := ht
  obtain ⟨s, hs, e⟩ := flk_order h ht hx hx' hlt (slit_le hr) he
  obtain ⟨u, hu, e1, e2⟩ := slit_at (a := a) ht hs.2
  refine ⟨u, ⟨?_, hu.2⟩, e.trans e1.symm⟩
  rw [e2, le_div_iff₀ h0, mul_comm]
  exact Real.toNNReal_le_iff_le_coe.1 hs.1

theorem slt_of (h : Rat w a) (ht : 0 < t) (hs : SlitMap a t) : Slt (a.zipChart t) (slit a t) := by
  have g := h.reg.geo ht (le_top' h.life t)
  have h0 : (0 : ℝ) < t := ht
  have hzp := N10_4Fin.zp_slit hs
  have htr := slit_trace h.reg ht
  have hS : ContinuousOn (slit a t) I := (OnePoint.continuous_coe.comp (h.reg.cont.comp (continuous_real_toNNReal.comp
    (continuous_const.mul continuous_id)))).continuousOn
  have hinj : InjOn (slit a t) I := fun u hu v hv e => by
    have h1 := h.reg.inj (le_top' h.life _) (le_top' h.life _) (OnePoint.coe_injective e)
    rw [Real.toNNReal_eq_toNNReal_iff (mul_nonneg h0.le hu.1) (mul_nonneg h0.le hv.1)] at h1
    exact mul_left_cancel₀ h0.ne' h1
  have hmono : ∀ (i : Side) (x x' : ℝ), x ∈ i.ray → x' ∈ i.ray → |x| < |x'| → ∀ y, a.zipChart t (realPt x) = realPt y → realPt y ∉ slit a t '' I →
      ∃ y' ∈ i.ray, a.zipChart t (realPt x') = realPt y' ∧ realPt y' ∉ slit a t '' I ∧ |y| < |y'| := fun i x x' hx hx' hl y e hy => by
    rw [htr] at hy ⊢
    rw [abs_ray hx, abs_ray hx'] at hl
    obtain ⟨y', e1, e2, e3⟩ := g.mono i x hx x' hl y e hy
    have m : ∀ {x y : ℝ}, x ∈ i.ray → a.zipChart t (realPt x) = realPt y → realPt y ∉ (a.segment t).trace → y ∈ i.ray := fun {x y} hx e hy => by
      rcases g.bd i x hx with h1 | ⟨y₁, h1, h2⟩
      · exact absurd (e ▸ h1) hy
      · rwa [N7_3Fin.realPt_inj (e.symm.trans h2)]
    have m1 := m hx e hy
    have m2 := m hx' e1 e2
    exact ⟨y', m2, e1, e2, by rwa [abs_ray m1, abs_ray m2]⟩
  have hbd : ∀ (i : Side) (x : ℝ), x ∈ i.ray → a.zipChart t (realPt x) ∈ slit a t '' I ∨
      ∃ y ∈ i.ray, a.zipChart t (realPt x) = realPt y ∧ realPt y ∉ slit a t '' I := fun i x hx => by
    by_cases h1 : a.zipChart t (realPt x) ∈ slit a t '' I
    · exact .inl h1
    · rcases g.bd i x hx with h2 | ⟨y, h2, h3⟩
      · exact absurd (htr ▸ h2) h1
      · exact .inr ⟨y, h2, h3, h3 ▸ h1⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have huniq : ∀ (i : Side) (x : ℝ), x ∈ i.ray → a.zipChart t (realPt x) ≠ a.zipChart t (pt 0) := fun i x hx e => by
    rw [tip_mem h.reg ht h.life] at e
    refine fib_ray hzp hx (x' := 0) (.inl rfl) (by simpa using N14_1FinTrcFwd.ray_ne hx) (p := slit a t 1) fun y hy _ hle => ?_
    obtain ⟨r, hr, e1⟩ := slt_ord h ht hx hy hle i1 e
    rw [e1, le_antisymm hr.2 hr.1]
  refine ⟨hzp, hS, hinj, ?_, fun u hu => ⟨?_, OnePoint.coe_ne_infty _⟩, g.inf, tip_mem h.reg ht h.life, fun p hp => ?_, hbd,
    fun i x x' hx hx' hl r hr e => slt_ord h ht hx hx' hl hr e, hmono, huniq, ?_, ?_, fun K hK hh ho hm => zip_fill h ht hK hh ho hm,
    fun hq K hK hh ho hc => zip_grab h ht hq hK hh ho hc⟩
  · have := g.start
    have h1 : slit a t 0 = pt (a.η 0) := by unfold slit; simp
    rw [h1, h.reg.gen.1.1]
  · exact g.sub (htr ▸ ⟨u, hu, rfl⟩)
  · rw [htr]; exact (g.up hp).2
  · -- one value once
    have key : ∀ (i : Side) (x x' : ℝ), x ∈ i.ray → x' ∈ i.ray → |x'| < |x| → a.zipChart t (realPt x) ≠ a.zipChart t (realPt x') := by
      intro i x x' hx hx' hl e
      rcases hbd i x' hx' with ⟨r, hr, e1⟩ | ⟨y, hy, e1, e2⟩
      · refine fib_ray hzp hx (.inr hx') hl (p := slit a t r) fun y hy h1 h2 => ?_
        obtain ⟨s, hs, e2⟩ := slt_ord h ht hx hy h2 hr (e.trans e1.symm)
        obtain ⟨s', hs', e3⟩ := slt_ord h ht hy hx' h1.le ⟨hr.1.trans hs.1, hs.2⟩ e2
        have h3 := hinj hr ⟨hr.1.trans (hs.1.trans hs'.1), hs'.2⟩ (e1.trans e3)
        rw [e2, le_antisymm (h3 ▸ hs'.1) hs.1]
      · obtain ⟨y', -, e3, -, h1⟩ := hmono i x' x hx' hx hl y e1 e2
        rw [N7_3Fin.realPt_inj (e1.symm.trans (e.symm.trans e3))] at h1
        exact lt_irrefl _ h1
    intro i x x' hx hx' e
    rcases lt_trichotomy |x| |x'| with h1 | h1 | h1
    · exact absurd e.symm (key i x' x hx' hx h1)
    · exact ray_abs hx hx' h1
    · exact absurd e (key i x x' hx hx' h1)
  · -- the free points beyond the slit
    intro i y hy hfree
    by_contra hn
    push Not at hn
    have hZr : Continuous fun x : ℝ => (realPt x : Sph) := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    have hSc : IsCompact (slit a t '' I) := isCompact_Icc.image_of_continuousOn hS
    have cB : ∀ r : ℝ, IsCompact (realPt '' {y' : ℝ | |y'| ≤ r}) := fun r => by
      refine IsCompact.image ?_ hZr
      rw [show {y' : ℝ | |y'| ≤ r} = Icc (-r) r by ext y'; simp only [mem_ofPred_eq, mem_Icc, abs_le]]; exact isCompact_Icc
    set F := slit a t '' I ∪ realPt '' {y' : ℝ | |y'| ≤ |y|} with hF
    have hFc : IsClosed F := (hSc.union (cB _)).isClosed
    have hpF : pole ∉ F := by
      rintro (⟨u, _, e⟩ | ⟨y', _, e⟩)
      · exact OnePoint.coe_ne_infty _ e
      · exact OnePoint.coe_ne_infty _ e
    -- a point far out
    obtain ⟨x, hx, hxF⟩ : ∃ x ∈ i.ray, a.zipChart t (realPt x) ∉ F := by
      have h1 : Tendsto (fun r : ℝ => realPt (i.sign * r)) atTop (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun _ => real_closed _⟩
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have : (fun r : ℝ => ‖((i.sign * r : ℝ) : ℂ)‖) = fun r => |r| := funext fun r => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]; cases i <;> simp [Side.sign]
        show Tendsto (fun r : ℝ => ‖((i.sign * r : ℝ) : ℂ)‖) atTop atTop
        rw [this]; exact tendsto_abs_atTop_atTop
      have h2 := (g.cont pole N4_5.pole_mem_closure_half).tendsto.comp h1
      rw [g.inf] at h2
      obtain ⟨r, h3, h4⟩ := ((h2.eventually (hFc.isOpen_compl.mem_nhds hpF)).and (eventually_gt_atTop 0)).exists
      exact ⟨_, (ray_mk i h4).1, h3⟩
    obtain ⟨y₁, hy₁, e1, e2⟩ := (hbd i x hx).resolve_left fun h1 => hxF (.inl h1)
    have hyy : |y| < |y₁| := by
      by_contra h1
      exact hxF (.inr ⟨y₁, not_lt.1 h1, e1.symm⟩)
    -- the image of the points between
    set J : Set ℝ := {x' | (x' = 0 ∨ x' ∈ i.ray) ∧ |x'| ≤ |x|} with hJ
    have hJc : IsPreconnected J := by
      refine OrdConnected.isPreconnected ⟨?_⟩
      rintro u ⟨hu, h2⟩ v ⟨hv, h4⟩ z ⟨h6, h7⟩
      have hu0 : 0 ≤ i.sign * u := by rcases hu with rfl | hu; · simp
                                      exact le_of_lt hu
      have hv0 : 0 ≤ i.sign * v := by rcases hv with rfl | hv; · simp
                                      exact le_of_lt hv
      refine ⟨?_, ?_⟩
      · cases i <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hu0 hv0 ⊢
        · rcases (show z ≤ 0 by linarith).eq_or_lt with h | h
          · exact .inl h
          · exact .inr (by linarith)
        · rcases (show 0 ≤ z by linarith).eq_or_lt with h | h
          · exact .inl h.symm
          · exact .inr (by linarith)
      · rw [abs_le] at h2 h4 ⊢; exact ⟨h2.1.trans h6, h7.trans h4.2⟩
    have hKc := (hJc.image _ hZr.continuousOn).image (a.zipChart t) (g.cont.mono (by rintro _ ⟨x', _, rfl⟩; exact real_closed x'))
    have h0J : (0 : ℝ) ∈ J := ⟨.inl rfl, by simp⟩
    have hz0 : (realPt 0 : Sph) = pt 0 := by simp [realPt]
    obtain ⟨p, hp, h1, h2⟩ := isPreconnected_closed_iff.1 hKc F (realPt '' {y' : ℝ | y' ∈ (fun r : ℝ => i.sign * r) '' Icc |y| |y₁|}) hFc
      (IsCompact.isClosed (IsCompact.image (isCompact_Icc.image (continuous_const.mul continuous_id)) hZr)) (by
        rintro _ ⟨_, ⟨x', ⟨hx', hle⟩, rfl⟩, rfl⟩
        rcases hx' with rfl | hx'
        · exact .inl (.inl (by show a.zipChart t (realPt 0) ∈ _; rw [hz0, tip_mem h.reg ht h.life]; exact ⟨1, i1, rfl⟩))
        rcases hbd i x' hx' with h1 | ⟨y', h1, h2, h3⟩
        · exact .inl (.inl h1)
        by_cases h4 : |y'| ≤ |y|
        · exact .inl (.inr ⟨y', h4, h2.symm⟩)
        refine .inr ⟨y', ⟨|y'|, ⟨(not_le.1 h4).le, ?_⟩, ?_⟩, h2.symm⟩
        · rcases hle.eq_or_lt with h5 | h5
          · rw [ray_abs hx' hx h5, e1] at h2; rw [N7_3Fin.realPt_inj h2]
          · obtain ⟨y'', -, h6, -, h7⟩ := hmono i x' x hx' hx h5 y' h2 h3
            rw [N7_3Fin.realPt_inj (e1.symm.trans h6)]; exact h7.le
        · show i.sign * |y'| = y'
          rw [abs_ray h1]; cases i <;> simp [Side.sign])
      ⟨_, ⟨_, ⟨0, h0J, rfl⟩, rfl⟩, .inl (by show a.zipChart t (realPt 0) ∈ _; rw [hz0, tip_mem h.reg ht h.life]; exact ⟨1, i1, rfl⟩)⟩
      ⟨_, ⟨_, ⟨x, ⟨.inr hx, le_rfl⟩, rfl⟩, rfl⟩, y₁, ⟨|y₁|, ⟨hyy.le, le_rfl⟩, by
        show i.sign * |y₁| = y₁
        rw [abs_ray hy₁]; cases i <;> simp [Side.sign]⟩, e1.symm⟩
    obtain ⟨y', ⟨r, hr, rfl⟩, rfl⟩ := h2
    have hr0 : 0 < r := (abs_pos.2 (N14_1FinTrcFwd.ray_ne hy)).trans_le hr.1
    obtain ⟨m1, m2⟩ := ray_mk i hr0
    rcases h1 with h1 | ⟨y'', h1, h3⟩
    · exact hfree _ m1 (by rw [m2]; exact hr.1) h1
    · have h4 : y'' = i.sign * r := N7_3Fin.realPt_inj h3
      rw [h4] at h1
      have h1' : |i.sign * r| ≤ |y| := h1
      rw [m2] at h1'
      have h5 : i.sign * r = y := ray_abs m1 hy (m2.trans (le_antisymm h1' hr.1))
      obtain ⟨_, ⟨x', ⟨hx', -⟩, rfl⟩, h6⟩ := hp
      have h6' : a.zipChart t (realPt x') = realPt y := h6.trans (congrArg realPt h5)
      rcases hx' with rfl | hx'
      · rw [hz0, tip_mem h.reg ht h.life] at h6'
        exact hfree y hy le_rfl (h6' ▸ ⟨1, i1, rfl⟩)
      · exact hn x' hx' h6'

/-- The marks after the slit: beyond each point of the bank which goes to the slit in the half plane. -/
theorem mark_out (h : Rat w a) (ht : 0 < t) {i : Side} {x : ℝ} (hx : x ∈ i.ray) (hz : a.zipChart t (realPt x) ∈ half) {m : ℝ}
    (hm : 0 ≤ i.sign * m) : i.sign * x < i.sign * N7_3Fin.loc i a.toDrive.realDriver t m := by
  obtain ⟨W, rfl, hd, h1, -, h3, -, -⟩ := h.reg.alive ht (le_top' h.life t)
  have key : ∀ y, i.sign * N7_3Fin.loc i a.toDrive.realDriver t m < i.sign * y → ∃ z : ℝ, a.zipChart t (realPt y) = realPt z := fun y hy => by
    obtain ⟨z, -, hz, rfl⟩ := hd.surj hm hy
    exact ⟨z, h3 z hz⟩
  by_contra hn
  have hle := not_lt.1 hn
  have hc : ContinuousAt (fun r : ℝ => a.zipChart t (realPt r)) x :=
    ((h.reg.geo ht (le_top' h.life t)).cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_closed).continuousAt
  have h4 : ∀ᶠ r in 𝓝 x, a.zipChart t (realPt r) ∈ half := hc.eventually (isOpen_half.mem_nhds hz)
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 h4
  have h6 : i.sign * (i.sign * (ε / 2)) = ε / 2 := by cases i <;> simp [Side.sign]
  obtain ⟨z, e⟩ := key (x + i.sign * (ε / 2)) (by rw [mul_add, h6]; linarith)
  have h7 := h5 (y := x + i.sign * (ε / 2)) (by
    rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
    cases i <;> simp [Side.sign] <;> linarith)
  exact real_not z (e ▸ h7)

/-- The marks after the slit and the free real points. -/
theorem mark_iff (h : Rat w a) (ht : 0 < t) {i : Side} {x y m : ℝ} (hx : x ∈ i.ray) (hy : y ∈ i.ray) (he : a.zipChart t (realPt x) = realPt y)
    (hn : realPt y ∉ slit a t '' I) : (m = y → N7_3Fin.loc i a.toDrive.realDriver t m = x) ∧
      (m ≠ y → (i.sign * N7_3Fin.loc i a.toDrive.realDriver t m ≤ i.sign * x ↔ i.sign * m < i.sign * y)) := by
  obtain ⟨W, rfl, hd, h1, -, h3, -, -⟩ := h.reg.alive ht (le_top' h.life t)
  rw [slit_trace h.reg ht] at hn
  rcases h1 i x hx with h4 | ⟨y', -, h4, h5, h6⟩
  · exact absurd (he ▸ h4) hn
  obtain rfl : y' = y := N7_3Fin.realPt_inj (h4.symm.trans he)
  exact ⟨fun e => by rw [e, hd.loc_self hy h5, h6], fun hne => by rw [← h6]; exact hd.order hy h5 hne⟩

/-- A mark whose place is a free point is this point. -/
theorem mark_self (h : Rat w a) (ht : 0 < t) {i : Side} {x y m : ℝ} (hx : x ∈ i.ray) (hy : y ∈ i.ray) (he : a.zipChart t (realPt x) = realPt y)
    (hn : realPt y ∉ slit a t '' I) (e : N7_3Fin.loc i a.toDrive.realDriver t m = x) : m = y := by
  obtain ⟨W, rfl, hd, h1, -, h3, -, -⟩ := h.reg.alive ht (le_top' h.life t)
  rw [slit_trace h.reg ht] at hn
  rcases h1 i x hx with h4 | ⟨y', -, h4, h5, h6⟩
  · exact absurd (he ▸ h4) hn
  obtain rfl : y' = y := N7_3Fin.realPt_inj (h4.symm.trans he)
  exact eq_of_loc hd hy h5 (e.trans h6.symm)

end IGBlueprint.Lib.N14_1FinTrc
