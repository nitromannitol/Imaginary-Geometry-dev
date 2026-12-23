import IGBlueprint.Lib.N65_1FinSid
import IGBlueprint.Lib.N65_1FinRf2
import IGBlueprint.Lib.N4_6LiftDense

/-!
# Node 65.1: the base time

A line `a` visits the real point `x` of the side `s` at the time `T`, and it visits real points right before. At an interior tip `a.η t₀` between such a visit
near `x` and `T`, the word of the rest has no marks near the root, and up to a point beyond the image of `x` its cumulative on the side `s` is `0` or the
cumulative at `x` (`cum_tip`, `cum_base`). The rest of the line until a time after `T` stays off the other side (`base_time`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate trace_eta pt_zip)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later)
open IGBlueprint.Lib.N7_3Fin (Drv loc pushed atSide_pushed)
open IGBlueprint.Lib.N6_4Fin (Al img)
open QuantumZipper (Hbar)

variable {w : Word} {a b : Stage} {s : Side} {t₀ : ℝ≥0}

/-- Points beyond an alive point are alive. -/
theorem al_mono {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) {x z : ℝ} (hx : x ∈ s.ray) (ha : Al W t x) (hz : s.sign * x ≤ s.sign * z) : Al W t z := by
  have hx' : 0 < s.sign * x := hx
  have hz' := hx'.trans_le hz
  cases s
  · simp only [Side.sign] at hx' hz hz'
    have h1 := (h.neg.al_iff (show 0 < -x by linarith)).1 (Drv.al_neg.2 ha)
    exact Drv.al_neg.1 ((h.neg.al_iff (show 0 < -z by linarith)).2 (h1.of_le h.neg.cont (by linarith) h.pos.le))
  · simp only [Side.sign] at hx' hz hz'
    have h1 := (h.al_iff (show 0 < x by linarith)).1 ha
    exact (h.al_iff (show 0 < z by linarith)).2 (h1.of_le h.cont (by linarith) h.pos.le)

/-- The images of force points are on their side. -/
theorem loc_nonneg {W : ℝ → ℝ} {t m : ℝ} (h : Drv W t) (s : Side) : 0 ≤ s.sign * loc s W t m := by
  have key : ∀ {W : ℝ → ℝ} (_ : Drv W t) (m : ℝ), 0 ≤ loc .right W t m := fun {W} h m =>
    sub_nonneg.2 (MartChar.RealFlow.le_rightImg h.cont m h.pos.le)
  cases s
  · rw [Drv.loc_left]; simpa [Side.sign] using key h.neg (-m)
  · simpa [Side.sign] using key h m

theorem abs_of_side {x : ℝ} (h : 0 ≤ s.sign * x) : |x| = s.sign * x := by
  have h1 : |s.sign * x| = |x| := by rw [abs_mul, N29_4Fin.abs_sign, one_mul]
  rw [← h1]; exact abs_of_nonneg h

theorem img_side {W : ℝ → ℝ} {t z : ℝ} (hd : Drv W t) (hz : z ∈ s.ray) (ha : Al W t z) : 0 ≤ s.sign * img W t z :=
  (loc_nonneg (m := 0) hd s).trans ((hd.order hz ha (fun e => by rw [← e] at hz; simp [Side.ray] at hz)).2 (by rw [mul_zero]; exact hz))

/-- The sum over the marks which a set selects. -/
theorem cum_push {v : Word} {W : ℝ → ℝ} {t r : ℝ} : (pushed v W t).cum s r = ((v.atSide s).map fun p => if |loc s W t p.1| ≤ r then p.2 else 0).sum := by
  rw [N14_1.cum_list', atSide_pushed, List.map_map]; rfl

/-- **No marks near an interior tip.** -/
theorem cum_tip (h : Reg w a) (h0 : 0 < t₀) (hl : (t₀ : ℝ≥0∞) < a.life) (hw : w.ordered) (hH : a.η t₀ ∈ H) :
    ∃ ρ > 0, ∀ s, ∀ r < ρ, (a.reword w t₀).cum s r = 0 := by
  obtain ⟨W, hW, hd, h1, h2, h3, h4, h5⟩ := h.alive h0 hl.le
  have g := h.geo h0 hl.le
  have hpl := zip_plate h h0 hl.le
  have hz0 : zipMap a t₀ 0 = a.η t₀ := N59_1Fin.zip_zero h h0 hl.le
  have key : ∀ s : Side, ∀ m : ℝ, 0 ≤ s.sign * m → loc s W t₀ m ≠ 0 := by
    intro s m hm he
    have h6 : ∀ᶠ z in 𝓝[Hbar] (0:ℂ), zipMap a t₀ z ∈ H := by
      have := (hpl.cont 0 (show (0:ℝ) ≤ (0:ℂ).im from le_rfl)).eventually_mem (N1_1.isOpen_H.mem_nhds (by rw [hz0]; exact hH))
      exact this
    obtain ⟨δ, hδ, h7⟩ := Metric.mem_nhdsWithin_iff.1 h6
    have hy : 0 < s.sign * (s.sign * (δ/2)) := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; positivity
    obtain ⟨z, -, hz, hzi⟩ := hd.surj hm (y := s.sign * (δ/2)) (by rw [he, mul_zero]; exact hy)
    have h8 := h3 z hz
    rw [hzi, show realPt (s.sign * (δ/2)) = pt (((s.sign * (δ/2) : ℝ)) : ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem _)] at h8
    have h9 : zipMap a t₀ ((s.sign * (δ/2) : ℝ) : ℂ) ∈ H := h7 ⟨by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_mul, N29_4Fin.abs_sign, one_mul, abs_of_pos (half_pos hδ)]; linarith, N59_1Fin.real_mem _⟩
    rw [OnePoint.coe_injective h8] at h9
    have h10 : (0:ℝ) < ((z:ℝ):ℂ).im := h9
    rw [ofReal_im] at h10; exact lt_irrefl _ h10
  have hfin : ∀ s : Side, ∃ ρ > 0, ∀ m ∈ w.atSide s, ρ ≤ |loc s W t₀ m.1| := by
    intro s
    have : ∀ l : List (ℝ × ℝ), (∀ m ∈ l, loc s W t₀ m.1 ≠ 0) → ∃ ρ > 0, ∀ m ∈ l, ρ ≤ |loc s W t₀ m.1| := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨1, one_pos, fun m hm => absurd hm List.not_mem_nil⟩
      | cons m l ih =>
        intro h
        obtain ⟨ρ, hρ, h'⟩ := ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
        refine ⟨min ρ |loc s W t₀ m.1|, lt_min hρ (abs_pos.2 (h m List.mem_cons_self)), fun m' hm' => ?_⟩
        rcases List.mem_cons.1 hm' with rfl | hm'
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h' m' hm')
    exact this _ fun m hm => key s m.1 (ordered_side hw hm)
  choose ρ hρ hρm using hfin
  refine ⟨min (ρ .left) (ρ .right), lt_min (hρ _) (hρ _), fun s r hr => ?_⟩
  rw [h4, cum_push]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  refine ite_eq_right fun h6 => ?_
  have h7 := (hρm s m hm).trans h6
  cases s
  · exact absurd (hr.trans_le (min_le_left _ _)) (not_lt.2 h7)
  · exact absurd (hr.trans_le (min_le_right _ _)) (not_lt.2 h7)

/-- **The cumulative before the image of the alive point `z`**, if the mark-free interval `(y₁, z]` starts at a point `y₁` of the trace. -/
theorem cum_base (h : Reg w a) (h0 : 0 < t₀) (hl : (t₀ : ℝ≥0∞) ≤ a.life) (hw : w.ordered) {W : ℝ → ℝ} (hW : W = a.toDrive.realDriver)
    {x y₁ z : ℝ} (hy₁ : y₁ ∈ s.ray) (htr : realPt y₁ ∈ (a.segment t₀).trace) (hz : z ∈ s.ray) (hza : Al W t₀ z) (hxy : |y₁| ≤ |x|) (hxz : |x| < |z|)
    (hm : ∀ m ∈ w.atSide s, |y₁| < |m.1| → |z| < |m.1|) (hlow : -2 < w.cum s |x|) {r : ℝ} (hr : r < |img W t₀ z|) :
    -2 < (a.reword w t₀).cum s r := by
  obtain ⟨W', hW', hd, h1, h2, h3, h4, h5⟩ := h.alive h0 hl
  obtain rfl : W' = W := hW'.trans hW.symm
  have g := h.geo h0 hl
  have hy₁' : 0 < s.sign * y₁ := hy₁
  have a1 : ∀ m ∈ w.atSide s, |m.1| = s.sign * m.1 := fun m hm => abs_of_side (ordered_side hw hm)
  have a2 : ∀ m, |loc s W' t₀ m| = s.sign * loc s W' t₀ m := fun m => abs_of_side (loc_nonneg hd s)
  have a3 : |img W' t₀ z| = s.sign * img W' t₀ z := abs_of_side (img_side hd hz hza)
  have a4 : |y₁| = s.sign * y₁ := abs_of_side hy₁'.le
  have a5 : |z| = s.sign * z := abs_of_side (show 0 < s.sign * z from hz).le
  -- the hidden marks have one image
  have same : ∀ m m' : ℝ, 0 ≤ s.sign * m' → s.sign * m ≤ s.sign * y₁ → s.sign * loc s W' t₀ m ≤ s.sign * loc s W' t₀ m' := by
    intro m m' hm' hmy
    by_contra hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.1 hlt)
    have e : s.sign * (s.sign * c) = c := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
    obtain ⟨z', b1, b2, b3⟩ := hd.surj hm' (y := s.sign * c) (by rw [e]; exact hc1)
    have hz' : z' ∈ s.ray := hm'.trans_lt b1
    have b4 := h3 z' b2
    rw [b3] at b4
    have hcr : s.sign * c ∈ s.ray := by
      show 0 < s.sign * (s.sign * c)
      rw [e]; exact (loc_nonneg hd s).trans_lt hc1
    have b5 := g.far s _ hcr z' b4 (h2 z' b2) y₁ hy₁ htr
    have b6 := (hd.order (m := m) hz' b2 (fun e => by rw [e] at hmy; exact absurd b5 (not_lt.2 hmy))).2 (hmy.trans_lt b5)
    rw [b3, e] at b6
    exact absurd hc2 (not_lt.2 b6)
  -- the marks beyond `z`
  have beyond : ∀ m ∈ w.atSide s, |z| < |m.1| → r < |loc s W' t₀ m.1| := by
    intro m hm h6
    refine hr.trans (not_le.1 fun h7 => ?_)
    rw [a2, a3] at h7
    have h8 := (hd.order (m := m.1) hz hza (fun e => by rw [e] at h6; exact lt_irrefl _ h6)).1 h7
    rw [a1 m hm, a5] at h6
    exact lt_asymm h6 h8
  rw [h4, cum_push]
  by_cases hex : ∃ m ∈ w.atSide s, |m.1| ≤ |y₁| ∧ |loc s W' t₀ m.1| ≤ r
  · obtain ⟨m₀, hm₀, c1, c2⟩ := hex
    rw [N14_1.cum_list'] at hlow
    refine hlow.trans_eq (congrArg List.sum (List.map_congr_left fun m hmm => if_congr ?_ rfl rfl))
    constructor
    · intro h6
      have h7 : |m.1| ≤ |y₁| := not_lt.1 fun h8 => absurd (hm m hmm h8) (not_lt.2 (h6.trans hxz.le))
      rw [a2] at c2 ⊢
      exact (same m.1 m₀.1 (ordered_side hw hm₀) (by rw [← a1 m hmm, ← a4]; exact h7)).trans c2
    · intro h6
      by_contra h7
      have h8 : |y₁| < |m.1| := hxy.trans_lt (not_le.1 h7)
      exact absurd h6 (not_le.2 (beyond m hmm (hm m hmm h8)))
  · have h6 : ((w.atSide s).map fun p => if |loc s W' t₀ p.1| ≤ r then p.2 else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨m, hmm, rfl⟩ := List.mem_map.1 hx
      refine ite_eq_right fun h7 => ?_
      rcases le_or_gt |m.1| |y₁| with h8 | h8
      · exact hex ⟨m, hmm, h8, h7⟩
      · exact absurd h7 (not_le.2 (beyond m hmm (hm m hmm h8)))
    rw [h6]; norm_num

/-! ### Real points of the later line -/

/-- A real point of the later line at the side `s` is the image of a real point of the line. -/
theorem real_tip {v : Word} (h : Reg w a) (R : Rst a b t₀) {W : ℝ → ℝ} (hW : W = a.toDrive.realDriver) {u : ℝ≥0} (hu : 0 < u)
    (hl : ((t₀ + u : ℝ≥0) : ℝ≥0∞) ≤ a.life) {v₀ : ℝ} (hv : v₀ ∈ s.ray) (he : b.η u = (v₀ : ℝ)) :
    ∃ y ∈ s.ray, a.η (t₀ + u) = (y : ℝ) ∧ Al W t₀ y ∧ img W t₀ y = v₀ := by
  have hl' := R.lt.le
  obtain ⟨W', hW', hd, h1, -, -, -, -⟩ := h.alive R.pos hl'
  obtain rfl : W' = W := hW'.trans hW.symm
  have g := h.geo R.pos hl'
  have e : a.zipChart t₀ (realPt v₀) = pt (a.η (t₀ + u)) := by
    rw [show realPt v₀ = pt (v₀:ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem v₀), ← he, N59_1Fin.later_tip R]
  rcases h1 s v₀ hv with h2 | ⟨y, hy, h3, h4, h5⟩
  · rw [e] at h2
    obtain ⟨r, hr, h3⟩ := (trace_eta h R.pos).1 h2
    have h4 := h.inj (show (r : ℝ≥0∞) ≤ a.life from (ENNReal.coe_le_coe.2 hr.2).trans hl') hl h3
    have h5 : r < t₀ + u := hr.2.trans_lt (lt_add_of_pos_right _ hu)
    exact absurd h4 h5.ne
  · exact ⟨y, hy, OnePoint.coe_injective (e.symm.trans h3), h4, h5⟩

/-- A real point of the line is the image of a real point of the later line. -/
theorem tip_real {v : Word} (h : Reg w a) (R : Rst a b t₀) (hb : Reg v b) {u : ℝ≥0} (hu : 0 < u) (hl : ((t₀ + u : ℝ≥0) : ℝ≥0∞) ≤ a.life) {x : ℝ}
    (hx : x ∈ s.ray) (he : a.η (t₀ + u) = (x : ℝ)) : ∃ v₀ ∈ s.ray, b.η u = (v₀ : ℝ) := by
  have hbar : b.η u ∈ Hbar := N63_6Fin.eta_bar hb u
  have h1 := N59_1Fin.later_tip R u
  have h2 : (b.η u).im = 0 := by
    by_contra h4
    have h5 : b.η u ∈ QuantumZipper.H := lt_of_le_of_ne (show (0:ℝ) ≤ (b.η u).im from hbar) (Ne.symm h4)
    have h6 : 0 < (zipMap a t₀ (b.η u)).im := (zip_plate h R.pos R.lt.le).up h5
    rw [h1, he, ofReal_im] at h6; exact lt_irrefl _ h6
  have h3 : b.η u = ((b.η u).re : ℝ) := Complex.ext (by simp) (by simp [h2])
  have h4 : (b.η u).re ≠ 0 := fun e => by
    rw [e, ofReal_zero] at h3
    have h5 := hb.inj (N59_1Fin.later_le R hl) (show ((0:ℝ≥0) : ℝ≥0∞) ≤ b.life by simp) (h3.trans hb.gen.1.1.symm)
    exact hu.ne' h5
  obtain ⟨s', hs'⟩ := N42_1Fin.exists_side h4
  obtain ⟨y, hy, h5, -⟩ := real_tip (v := v) h R rfl hu hl hs' h3
  have h6 : y = x := ofReal_injective (h5.symm.trans he)
  obtain rfl : s' = s := N42_1Fin.side_unique hy (h6 ▸ hx)
  exact ⟨_, hs', h3⟩

/-- **The base time.** -/
theorem base_time (h : Reg w a) (hw : w.ordered) {σ : Side} {T : ℝ≥0} (hT : (T : ℝ≥0∞) < a.life) {x : ℝ} (hx : x ∈ σ.opp.ray) (he : a.η T = (x : ℝ))
    (hm : x ∉ w.marks) (hlow : -2 < w.cum σ.opp |x|) (hcon : ∀ s₂ < T, ∃ s₁, s₂ < s₁ ∧ s₁ < T ∧ (a.η s₁).im = 0)
    (hrat : ∀ q : ℚ, 0 < (q:ℝ).toNNReal → ((q:ℝ).toNNReal : ℝ≥0∞) < a.life →
      Rst a (later a w (q:ℝ).toNNReal) (q:ℝ).toNNReal ∧ Reg (a.reword w (q:ℝ).toNNReal) (later a w (q:ℝ).toNNReal)) :
    ∃ q : ℚ, ∃ t₀ t₃ : ℝ≥0, t₀ = (q:ℝ).toNNReal ∧ 0 < t₀ ∧ t₀ < T ∧ T < t₃ ∧ (t₃ : ℝ≥0∞) < a.life ∧ ∃ ρ₁ ρ₂ : ℚ, 0 < (ρ₁:ℝ) ∧ (ρ₁:ℝ) ≤ ρ₂ ∧
      (∀ r < (ρ₁:ℝ), (a.reword w t₀).cum σ r = 0) ∧ (∀ r < (ρ₂:ℝ), -2 < (a.reword w t₀).cum σ.opp r) ∧
      ∃ n, (later a w t₀).η '' Icc 0 (t₃ - t₀) ⊆ Vr σ ρ₁ ρ₂ n := by
  have hx' : 0 < σ.opp.sign * x := hx
  -- a neighborhood of `x`
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → y ∈ σ.opp.ray ∧ y ∉ w.marks := by
    have h1 : ∀ᶠ y : ℝ in 𝓝 x, y ∈ σ.opp.ray ∧ y ∉ w.marks := Filter.Eventually.and (show ∀ᶠ y : ℝ in 𝓝 x, 0 < σ.opp.sign * y from
      (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hx)) ((N7_1H.finite_marks w).isClosed.isOpen_compl.mem_nhds hm)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun y hy => h2 (by rw [Real.dist_eq]; exact hy)⟩
  have hT0 : 0 < T := pos_iff_ne_zero.2 fun e => by
    rw [e, h.gen.1.1] at he
    rw [← ofReal_injective (he.trans rfl : ((0:ℝ):ℂ) = _)] at hx'; simp at hx'
  have hnh : ∀ᶠ t in 𝓝 T, ‖a.η t - x‖ < δ/2 ∧ (t : ℝ≥0∞) < a.life := by
    refine Filter.Eventually.and ?_ ((ENNReal.continuous_coe.tendsto T).eventually (gt_mem_nhds hT))
    have h1 : Tendsto (fun t => ‖a.η t - x‖) (𝓝 T) (𝓝 0) := by
      have h2 : Tendsto (fun t => ‖a.η t - (x:ℂ)‖) (𝓝 T) (𝓝 ‖a.η T - (x:ℂ)‖) := (h.cont.sub continuous_const).norm.tendsto T
      rwa [he, sub_self, norm_zero] at h2
    exact h1.eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hT0⟩ ⟨T + 1, lt_add_of_pos_right _ one_pos⟩).1 hnh
  obtain ⟨t₃, ht3, ht3'⟩ := exists_between hu
  -- a visit before, and an interior tip in between
  obtain ⟨s₁, hs1, hs1', him⟩ := hcon l hl
  obtain ⟨q, hq1, hq2, hqH⟩ : ∃ q : ℚ, s₁ < (q:ℝ).toNNReal ∧ (q:ℝ).toNNReal < T ∧ a.η (q:ℝ).toNNReal ∈ H := by
    obtain ⟨r, hr, hrH⟩ := N4_6LiftDense.exists_interior_between h.gen h.fr.1 h.zero hs1' hT
    have h1 : {t | a.η t ∈ H} ∩ Ioo s₁ T ∈ 𝓝 r := inter_mem (h.cont.continuousAt.preimage_mem_nhds (N1_1.isOpen_H.mem_nhds hrH)) (isOpen_Ioo.mem_nhds hr)
    obtain ⟨l', u', ⟨h2, h3⟩, h4⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨s₁, hr.1⟩ ⟨T, hr.2⟩).1 h1
    obtain ⟨q, h5, h6⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (h2.trans h3))
    have h7 := h4 ⟨(Real.lt_toNNReal_iff_coe_lt).2 h5, (Real.toNNReal_lt_iff_lt_coe (l'.coe_nonneg.trans h5.le)).2 h6⟩
    exact ⟨q, h7.2.1, h7.2.2, h7.1⟩
  set t₀ := (q:ℝ).toNNReal with ht₀
  have h0 : 0 < t₀ := pos_of_gt hq1
  have hl0 : (t₀ : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hq2).trans hT
  obtain ⟨R, hb⟩ := hrat q h0 hl0
  set b := later a w t₀ with hbd
  obtain ⟨W, hW, hd, h1, h2, h3, h4, -⟩ := h.alive h0 hl0.le
  have g := h.geo h0 hl0.le
  -- the point `x` is alive
  have hadd : t₀ + (T - t₀) = T := add_tsub_cancel_of_le hq2.le
  obtain ⟨v₀, hv0, hv⟩ := tip_real (v := a.reword w t₀) h R hb (tsub_pos_of_lt hq2) (by rw [hadd]; exact hT.le) hx (by rw [hadd]; exact he)
  obtain ⟨x', -, h5, hxa, hxi⟩ := real_tip (v := a.reword w t₀) h R hW (tsub_pos_of_lt hq2) (by rw [hadd]; exact hT.le) hv0 hv
  obtain rfl : x' = x := by rw [hadd, he] at h5; exact (ofReal_injective h5).symm
  -- the earlier visit
  set y₁ := (a.η s₁).re with hy₁
  have hy1e : a.η s₁ = (y₁ : ℝ) := Complex.ext (by simp [hy₁]) (by simp [him])
  have hy1d : |y₁ - x'| < δ/2 := by
    have h6 := (hsub ⟨hs1, hs1'.trans hu⟩ : _ ∧ _).1
    rwa [hy1e, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h6
  have hy1 : y₁ ∈ σ.opp.ray := (hball y₁ (by linarith)).1
  have htr : realPt y₁ ∈ (a.segment t₀).trace := by
    have h6 := mem_segment h t₀ hq1.le
    rwa [hy1e] at h6
  have hfar : σ.opp.sign * y₁ < σ.opp.sign * x' := g.far _ _ hv0 x' (by rw [← hxi]; exact h3 x' hxa) (h2 x' hxa) y₁ hy1 htr
  have ax : |x'| = σ.opp.sign * x' := abs_of_side hx'.le
  have ay : |y₁| = σ.opp.sign * y₁ := abs_of_side (show 0 < σ.opp.sign * y₁ from hy1).le
  have dist_of : ∀ y : ℝ, σ.opp.sign * (y - x') = σ.opp.sign * y - σ.opp.sign * x' := fun y => by ring
  have abs_dist : ∀ y : ℝ, |y - x'| = |σ.opp.sign * y - σ.opp.sign * x'| := fun y => by rw [← dist_of, abs_mul, N29_4Fin.abs_sign, one_mul]
  -- two points beyond `x`
  have sgn : ∀ c : ℝ, σ.opp.sign * (σ.opp.sign * c) = c := fun c => by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  set z₁ := σ.opp.sign * (|x'| + δ/2) with hz₁
  set z := σ.opp.sign * (|x'| + 3*δ/4) with hz
  have e1 : σ.opp.sign * z₁ = |x'| + δ/2 := sgn _
  have e2 : σ.opp.sign * z = |x'| + 3*δ/4 := sgn _
  have hz1r : z₁ ∈ σ.opp.ray := by show 0 < σ.opp.sign * z₁; rw [e1]; positivity
  have hzr : z ∈ σ.opp.ray := by show 0 < σ.opp.sign * z; rw [e2]; positivity
  have hz1a : Al W t₀ z₁ := al_mono hd hx hxa (by rw [e1, ax]; linarith)
  have hza : Al W t₀ z := al_mono hd hx hxa (by rw [e2, ax]; linarith)
  have az : |z| = |x'| + 3*δ/4 := by rw [abs_of_side (show 0 < σ.opp.sign * z from hzr).le, e2]
  have himg : |img W t₀ z₁| < |img W t₀ z| := by
    rw [abs_of_side (img_side hd hz1r hz1a), abs_of_side (img_side hd hzr hza)]
    exact hd.mono hz1r (by rw [e1, e2]; linarith) hz1a hza
  obtain ⟨ρ₂, r1, r2⟩ := exists_rat_btwn himg
  obtain ⟨ρ, hρ, hρc⟩ := cum_tip h h0 hl0 hw hqH
  obtain ⟨ρ₁, r3, r4⟩ := exists_rat_btwn (lt_min hρ ((abs_nonneg _).trans_lt r1))
  have r5 : (ρ₁:ℝ) ≤ ρ₂ := r4.le.trans (min_le_right _ _)
  refine ⟨q, t₀, t₃, rfl, h0, hq2, ht3, (hsub ⟨hl.trans ht3, ht3'⟩ : _ ∧ _).2, ρ₁, ρ₂, r3, r5, fun r hr => hρc σ r (hr.trans (r4.trans_le (min_le_left _ _))),
    fun r hr => cum_base h h0 hl0.le hw hW hy1 htr hzr hza (by rw [ax, ay]; exact hfar.le) (by rw [az]; linarith) (fun m hmm h6 => ?_) hlow (hr.trans r2), ?_⟩
  · by_contra h7
    have am : |m.1| = σ.opp.sign * m.1 := abs_of_side (ordered_side hw hmm)
    refine (hball m.1 ?_).2 ?_
    · have h8 := abs_lt.1 (by rw [abs_dist, ← ay, ← ax] at hy1d; exact hy1d)
      rw [abs_dist, ← am, ← ax, abs_lt]
      rw [az] at h7
      constructor <;> linarith [not_lt.1 h7]
    · rw [N7_1H.mem_marks]
      cases hs : σ.opp <;> rw [hs] at hmm
      · exact .inr (.inl ⟨m, hmm, rfl⟩)
      · exact .inr (.inr ⟨m, hmm, rfl⟩)
  · obtain ⟨a1, a2, a3⟩ := rays_spec σ r3 (r3.trans_le r5)
    refine Vb_covers a1 a2 (isCompact_Icc.image hb.cont) ?_
    rintro _ ⟨v, hv', rfl⟩ hbad
    obtain ⟨c1, c2⟩ := (a3 _).1 hbad
    set c := (b.η v).re with hc
    have hce : b.η v = (c : ℝ) := Complex.ext (ofReal_re _).symm (Eq.trans c1 (ofReal_im _).symm)
    have hc0 : c ≠ 0 := by
      rintro e
      rw [e, mul_zero] at c2
      rcases c2 with c2 | c2 <;> linarith [r3.trans_le r5]
    have hv0' : 0 < v := pos_iff_ne_zero.2 fun e => hc0 (by rw [hc, e, hb.gen.1.1]; rfl)
    obtain ⟨s', hs'⟩ := N42_1Fin.exists_side hc0
    have hle : t₀ + v ≤ t₃ := by
      have := add_le_add_right hv'.2 t₀
      rwa [add_tsub_cancel_of_le (hq2.trans ht3).le] at this
    have hin : t₀ + v ∈ Ioo l u := ⟨(hs1.trans hq1).trans (lt_add_of_pos_right _ hv0'), hle.trans_lt ht3'⟩
    obtain ⟨d1, d2⟩ := (hsub hin : _ ∧ _)
    obtain ⟨y, hy, d3, d4, d5⟩ := real_tip (v := a.reword w t₀) h R hW hv0' d2.le hs' hce
    rw [d3, ← ofReal_sub, norm_real, Real.norm_eq_abs] at d1
    obtain rfl : s' = σ.opp := N42_1Fin.side_unique hy (hball y (by linarith)).1
    have ho : σ.opp.sign = -σ.sign := by cases σ <;> simp [Side.opp, Side.sign]
    have hs2 : 0 < σ.opp.sign * c := hs'
    rcases c2 with c2 | c2
    · have d6 : σ.opp.sign * img W t₀ y < σ.opp.sign * img W t₀ z₁ := by
        refine hd.mono hy ?_ d4 hz1a
        rw [abs_dist, abs_lt] at d1
        rw [e1, ax]; linarith [d1.2]
      rw [d5, ← abs_of_side (img_side hd hz1r hz1a), ho] at d6
      linarith
    · rw [ho] at hs2; linarith

end IGBlueprint.Lib.N65_1Fin
