import IGBlueprint.Lib.N11_4TgeCut
import IGBlueprint.Lib.N11_4TgeTal
import IGBlueprint.Lib.N11_4SraBox

/-! # Node 11.4, `HullStep`: from the tip of a crossing to a far arc

In the frame of a box. `far_visit`: an arc which goes straight on meets the line `re = 9/4` inside `|im| < 1`. `lnk F z a`: the segment from the tip of the crossing `a` to the
point `z` of this line; closed in `a` (`lnk_usc`), beyond `re = 2`. `fol c v`: the arc from the time `v` on. `way_out`: the segment and then the arc, as one curve which is on the crossing only at its start. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Sqg (inner outer)
open IGBlueprint.Lib.N11_4R (Crosses)
open IGBlueprint.Lib.N11_4Sra (aft meets_line run_conn piece_in)
open IGBlueprint.Lib.N11_3Fin (seg seg_cont seg_ends seg_trace)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

variable {F : BoxData}

/-- The arc meets the line `re = 9/4` in the middle. -/
theorem far_visit (hB : F.box.valid) {c : Curve} (hs : Straight F.box c) (hv : c.start ∈ F.box.v) :
    ∃ v ∈ I, ∃ z ∈ EndBox.frame, z.re = 9 / 4 ∧ |z.im| < 1 ∧ F.box.F z = c.run v := by
  obtain ⟨u, hu, ⟨w, ⟨hw, hw4⟩, ew⟩, hstr⟩ := hs.1
  obtain ⟨z₀, ⟨hz₀, hz0⟩, e0⟩ := hv
  have e0 : F.box.F z₀ = c.run 0 := e0
  have hz0 : z₀.re = 0 := hz0
  obtain ⟨_, ⟨a, ha, rfl⟩, z, ⟨hz, h1⟩, h2⟩ := meets_line hB (run_conn c le_rfl hu.2) (by
      rintro _ ⟨v, hv, rfl⟩
      exact image_mono (fun _ h => h.1) (hstr v hv)) (x := 9 / 4) hz₀ hw
    (e0 ▸ mem_image_of_mem _ ⟨le_rfl, hu.1⟩) (ew ▸ mem_image_of_mem _ ⟨hu.1, le_rfl⟩) (by rw [hz0]; norm_num) (by rw [hw4]; norm_num)
  obtain ⟨z', ⟨hz', h3⟩, h4⟩ := hstr a ha
  have := hB.2.1 hz' hz (h4.trans h2.symm)
  subst this
  exact ⟨a, ⟨ha.1, ha.2.trans hu.2⟩, z', hz', h1, h3, h2⟩

/-- The tips. -/
def tips : Set ℂ := {w | w ∈ EndBox.frame ∧ w.re = 2 ∧ |w.im| ≤ 1}

theorem tips_compact : IsCompact tips := by
  have h : IsClosed {w : ℂ | w.re = 2 ∧ |w.im| ≤ 1} := (isClosed_eq Complex.continuous_re continuous_const).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  exact N11_3Fin.frame_compact.inter_right h

def mix (w z : ℂ) (r : ℝ) : ℂ := w + (r : ℂ) * (z - w)

theorem mix_cont : Continuous fun p : (ℂ × ℂ) × ℝ => mix p.1.1 p.1.2 p.2 := by unfold mix; fun_prop

theorem mix_mem {w z : ℂ} (hw : w ∈ tips) (h1 : z.re = 9 / 4) (h2 : |z.im| < 1) {r : ℝ} (hr : r ∈ I) :
    mix w z r ∈ EndBox.frame ∧ (mix w z r).re = 2 + r / 4 ∧ |(mix w z r).im| ≤ 1 := by
  obtain ⟨-, w1, w2⟩ := hw
  rw [abs_le] at w2; rw [abs_lt] at h2
  have e1 : (mix w z r).re = 2 + r / 4 := by simp [mix, w1, h1]; ring
  have e2 : (mix w z r).im = w.im + r * (z.im - w.im) := by simp [mix]
  have e3 : |(mix w z r).im| ≤ 1 := by rw [e2, abs_le]; constructor <;> nlinarith [hr.1, hr.2]
  exact ⟨⟨⟨by rw [e1]; linarith [hr.1], by rw [e1]; linarith [hr.2]⟩, e3.trans (by norm_num)⟩, e1, e3⟩

/-- The segment from the tip of `a` to `z`. -/
def lnk (F : BoxData) (z : ℂ) (a : Curve) : Set Sph := {q | ∃ w ∈ tips, F.box.F w = a.finish ∧ ∃ r ∈ I, F.box.F (mix w z r) = q}

theorem lnk_usc (hB : F.box.valid) {z : ℂ} (h1 : z.re = 9 / 4) (h2 : |z.im| < 1) {K : Set Curve} : Usc K (lnk F z) := by
  intro a a₀ p _ _ hl hp
  choose w hw e r hr e' using hp
  obtain ⟨w₀, hw₀, k, hk, hlw⟩ := tips_compact.tendsto_subseq hw
  obtain ⟨r₀, hr₀, m, hm, hlr⟩ := isCompact_Icc.tendsto_subseq fun n => hr (k n)
  have hlw' := hlw.comp hm.tendsto_atTop
  have lim : ∀ {ζ : ℕ → ℂ} {ζ₀ : ℂ}, (∀ n, ζ n ∈ EndBox.frame) → ζ₀ ∈ EndBox.frame → Tendsto ζ atTop (𝓝 ζ₀) → Tendsto (fun n => F.box.F (ζ n)) atTop (𝓝 (F.box.F ζ₀)) :=
    fun h h₀ hl => (hB.1 _ h₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall h⟩)
  refine ⟨k ∘ m, hk.comp hm, _, ⟨w₀, hw₀, ?_, r₀, hr₀, rfl⟩, ?_⟩
  · have g1 := lim (fun n => (hw _).1) hw₀.1 hlw'
    have g2 := ((N17_2Ends.continuous_finish.tendsto a₀).comp hl).comp (hk.comp hm).tendsto_atTop
    refine tendsto_nhds_unique g1 (g2.congr fun n => ?_)
    exact (e _).symm
  · have g := (mix_cont.tendsto ((w₀, z), r₀)).comp ((hlw'.prodMk_nhds (tendsto_const_nhds (x := z))).prodMk_nhds hlr)
    have := lim (ζ := fun n => mix (w (k (m n))) z (r (k (m n)))) (fun n => (mix_mem (hw _) h1 h2 (hr _)).1) (mix_mem hw₀ h1 h2 hr₀).1 g
    refine this.congr fun n => ?_
    exact e' _

variable {z : ℂ} {a : Curve}

theorem lnk_inner (h1 : z.re = 9 / 4) (h2 : |z.im| < 1) : lnk F z a ⊆ inner F := by
  rintro _ ⟨w, hw, -, r, hr, rfl⟩
  obtain ⟨m1, m2, m3⟩ := mix_mem hw h1 h2 hr
  exact ⟨_, ⟨m1, by rw [m2]; linarith [hr.1], by rw [m2]; linarith [hr.2], m3.trans (by norm_num)⟩, rfl⟩

/-- A crossing: what is used of `Crosses`. -/
theorem tip_of (hB : F.box.valid) (ha : Crosses F.box a) : ∃ w ∈ tips, F.box.F w = a.finish := by
  obtain ⟨-, -, ⟨w, ⟨hw, hw2⟩, e⟩, h⟩ := ha
  obtain ⟨w', hw', e'⟩ := h (mem_image_of_mem a.run (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ I))
  have := hB.2.1 hw hw'.1.1 (e.trans e'.symm)
  subst this
  exact ⟨w, ⟨hw, hw2, le_of_lt hw'.1.2⟩, e⟩

theorem cross_re (ha : Crosses F.box a) {q : Sph} (hq : q ∈ a.trace) : ∃ w ∈ EndBox.frame, w.re ≤ 2 ∧ |w.im| < 1 ∧ F.box.F w = q := by
  obtain ⟨w, hw, e⟩ := ha.2.2.2 hq
  exact ⟨w, hw.1.1, hw.2.2, hw.1.2, e⟩

/-- The segment meets the crossing at the tip only. -/
theorem lnk_cross (hB : F.box.valid) (ha : Crosses F.box a) (h1 : z.re = 9 / 4) (h2 : |z.im| < 1) {q : Sph} (hq : q ∈ lnk F z a) (h : q ∈ a.trace) : q = a.finish := by
  obtain ⟨w, hw, e, r, hr, rfl⟩ := hq
  obtain ⟨m1, m2, -⟩ := mix_mem hw h1 h2 hr
  obtain ⟨w', k1, k2, -, k4⟩ := cross_re ha h
  have := hB.2.1 k1 m1 k4
  subst this
  have : r = 0 := le_antisymm (by linarith) hr.1
  subst this
  rw [← e]; simp [mix]

theorem lnk_conn (hB : F.box.valid) (h1 : z.re = 9 / 4) (h2 : |z.im| < 1) : IsPreconnected (lnk F z a) := by
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  obtain ⟨w, hw, e, r, hr, rfl⟩ := hp
  obtain ⟨w', hw', e', r', hr', rfl⟩ := hq
  have := hB.2.1 hw.1 hw'.1 (e.trans e'.symm)
  subst this
  refine ⟨(fun r => F.box.F (mix w z r)) '' I, ?_, mem_image_of_mem _ hr, mem_image_of_mem _ hr', isPreconnected_Icc.image _ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨w, hw, e, t, ht, rfl⟩
  · refine hB.1.comp ?_ fun t ht => (mix_mem hw h1 h2 ht).1
    unfold mix; fun_prop

theorem tip_lnk (hB : F.box.valid) (ha : Crosses F.box a) : a.finish ∈ lnk F z a := by
  obtain ⟨w, hw, e⟩ := tip_of hB ha
  exact ⟨w, hw, e, 0, ⟨le_rfl, zero_le_one⟩, by simpa [mix] using e⟩

theorem end_lnk (hB : F.box.valid) (ha : Crosses F.box a) : F.box.F z ∈ lnk F z a := by
  obtain ⟨w, hw, e⟩ := tip_of hB ha
  exact ⟨w, hw, e, 1, ⟨zero_le_one, le_rfl⟩, by simp [mix]⟩

/-! ### The arc after its visit of the line -/

/-- The arc from the time `v` on. -/
def fol (c : Curve) (v : ℝ) : Set Sph := c.run '' Icc v 1

theorem fol_closed (c : Curve) {v : ℝ} (hv : v ∈ I) : IsClosed (fol c v) :=
  (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont c).mono (Icc_subset_Icc_left hv.1))).isClosed

theorem fol_aft {K : Set Curve} {c : Curve} (hc : c ∈ K) {v : ℝ} (hv : v ∈ I) (h : c.run v ∈ F.box.line (9 / 4)) : fol c v ⊆ aft F.box K := by
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨c, hc, v, hv, b, ⟨hv.1.trans hb.1, hb.2⟩, hb.1, h, rfl⟩

/-- It misses every crossing. -/
theorem fol_cross {c : Curve} (hs : Straight F.box c) {v : ℝ} (hv : v ∈ I) (h : c.run v ∈ F.box.line (9 / 4)) (ha : Crosses F.box a) {q : Sph} (hq : q ∈ fol c v) :
    q ∉ a.trace := by
  obtain ⟨b, hb, rfl⟩ := hq
  intro k
  obtain ⟨w, k1, k2, k3, k4⟩ := cross_re ha k
  exact hs.2 v hv b ⟨hv.1.trans hb.1, hb.2⟩ hb.1 h ⟨w, ⟨k1, k2, by linarith⟩, k4⟩

/-- **A way out**, on the crossing at its start only. -/
theorem way_out (hB : F.box.valid) (ha : Crosses F.box a) {c : Curve} (hs : Straight F.box c) {v : ℝ} (hv : v ∈ I) (hz : z ∈ EndBox.frame) (h1 : z.re = 9 / 4) (h2 : |z.im| < 1)
    (e : F.box.F z = c.run v) : ∃ q : Curve, q.start = a.finish ∧ q.finish = c.finish ∧ q.trace ⊆ lnk F z a ∪ fol c v ∧ ∀ r ∈ Ioc (0 : ℝ) 1, q.run r ∉ a.trace := by
  have hl : c.run v ∈ F.box.line (9 / 4) := ⟨z, ⟨hz, h1⟩, e⟩
  obtain ⟨w, hw, ew⟩ := tip_of hB ha
  set G : ℝ → Sph := fun r => F.box.F (mix w z r) with hG
  have cG : ContinuousOn G I := by
    refine hB.1.comp ?_ fun t ht => (mix_mem hw h1 h2 ht).1
    unfold mix; fun_prop
  have I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have cc := N11_3Fin.run_cont c
  have g0 : G 0 = a.finish := by simpa [hG, mix] using ew
  have g1 : G 1 = c.run v := by simpa [hG, mix] using e
  let P : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have cP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have PI : ∀ t, P t ∈ I := fun t => (projIcc 0 1 zero_le_one t).2
  have Pe : ∀ t ∈ I, P t = t := fun t ht => by show ((projIcc 0 1 zero_le_one t : I) : ℝ) = t; rw [projIcc_of_mem _ ht]
  have mv : ∀ t ∈ I, v + (1 - v) * t ∈ Icc v 1 := fun t ht => ⟨by nlinarith [hv.2, ht.1], by nlinarith [hv.2, ht.2]⟩
  let H : ℝ → Sph := fun x => if x ≤ 1 / 2 then G (P (2 * x)) else c.run (v + (1 - v) * P (2 * x - 1))
  have cH : Continuous H := by
    refine Continuous.if_le (cG.comp_continuous (cP.comp (by fun_prop)) fun x => PI _) (cc.comp_continuous (by fun_prop) fun x => ?_) continuous_id continuous_const fun x hx => ?_
    · have := mv _ (PI (2 * x - 1)); exact ⟨hv.1.trans this.1, this.2⟩
    · have hx : x = 1 / 2 := hx
      subst hx
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num, Pe 1 I1, Pe 0 I0, g1, mul_zero, add_zero]
  have hH1 : ∀ x ∈ I, x ≤ 1 / 2 → H x = G (2 * x) := fun x hx h => by
    show ite _ _ _ = _
    rw [ite_eq_left h, Pe _ ⟨by linarith [hx.1], by linarith⟩]
  have hH2 : ∀ x ∈ I, 1 / 2 < x → H x ∈ fol c v := fun x hx h => by
    show ite _ _ _ ∈ _
    rw [ite_eq_right (not_le.2 h)]
    exact mem_image_of_mem _ (mv _ (PI _))
  have hG' : ∀ x ∈ I, G x ∈ lnk F z a := fun x hx => ⟨w, hw, ew, x, hx, rfl⟩
  obtain ⟨φ, f1, f2, f3, f4, f5, f6, f7⟩ := N11_1FinFin.clock_exists (F := H) cH.continuousOn
  have hE := N11_3Fin.ends_ofFun (F := H) cH.continuousOn
  refine ⟨Curve.ofFun H, ?_, ?_, ?_, fun r hr k => ?_⟩
  · rw [hE.1, hH1 0 I0 (by norm_num), mul_zero, g0]
  · rw [hE.2]
    show ite _ _ _ = _
    rw [ite_eq_right (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, Pe 1 I1, mul_one, add_sub_cancel]; rfl
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, rfl⟩ := f6 r hr
    rw [f7 x hx]
    rcases le_or_gt x (1 / 2) with h | h
    · rw [hH1 x hx h]; exact Or.inl (hG' _ ⟨by linarith [hx.1], by linarith⟩)
    · exact Or.inr (hH2 x hx h)
  · obtain ⟨x, hx, rfl⟩ := f6 r ⟨hr.1.le, hr.2⟩
    rw [f7 x hx] at k
    have hx0 : 0 < x := by
      refine lt_of_le_of_ne hx.1 fun h => ?_
      rw [← h, f4] at hr; exact lt_irrefl _ hr.1
    rcases le_or_gt x (1 / 2) with h | h
    · rw [hH1 x hx h] at k
      have hy : 2 * x ∈ I := ⟨by linarith, by linarith⟩
      obtain ⟨m1, m2, -⟩ := mix_mem hw h1 h2 hy
      obtain ⟨w', k1, k2, -, k4⟩ := cross_re ha k
      have := hB.2.1 k1 m1 k4
      subst this
      linarith
    · exact fol_cross hs hv hl ha (hH2 x hx h) k

end IGBlueprint.Lib.N11_4Tge
