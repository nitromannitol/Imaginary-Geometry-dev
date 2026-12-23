import IGBlueprint.Lib.N77_3FinGls

/-!
# Node 77.3: a map with several missing intervals

`multi`: let `h` be an embedding of the half-plane which fixes `0` and `∞` and is real off finitely many intervals, and let
the partial sums of `w` and `v` agree through `h` off these intervals. On the paths which do not meet the intervals, the
chord of `w` read through `h` and the chord of `v`, stopped at a closed set, have the same null events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj realPt_not_half closed_cases)
open IGBlueprint.Lib.N17_2Chart (pole_mem pt_zero_mem)
open IGBlueprint.Lib.N6_4Fin (rl Incl fl sw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {h q g : SphereMap} {k x₀ y₀ : ℝ} {D D' G G' : Set ℝ} {w v : Word} {S : Set Sph}

/-- On the side `[0, ∞)`, the set `G` consists of `n` compact intervals, and each of them has a point of `D` near it. -/
def Rgn : ℕ → Set ℝ → Set ℝ → Prop
  | 0, _, G => ∀ x ∈ G, x < 0
  | n + 1, D, G => ∃ x₀ a b : ℝ, 0 ≤ x₀ ∧ x₀ ∉ G ∧ x₀ < a ∧ a < b ∧ (∀ x, x₀ < x → (x ∈ G ↔ x ∈ Icc a b)) ∧
      (∃ z ∈ D, x₀ < z) ∧ Rgn n {z | z ∈ D ∧ z < x₀} {x | x ∈ G ∧ x < x₀}

theorem Rgn.congr {n : ℕ} : ∀ {D D' G G' : Set ℝ}, Rgn n D G → (∀ x, 0 ≤ x → (x ∈ G' ↔ x ∈ G)) →
    (∀ z, 0 < z → z ∈ D → z ∈ D') → Rgn n D' G' := by
  induction n with
  | zero =>
    intro D D' G G' H h1 _ x hx
    by_contra h3
    exact h3 (H x ((h1 x (not_lt.1 h3)).1 hx))
  | succ n ih =>
    rintro D D' G G' ⟨x₀, a, b, a1, a2, a3, a4, a5, ⟨z, hz, hz'⟩, a7⟩ h1 h2
    refine ⟨x₀, a, b, a1, fun h => a2 ((h1 _ a1).1 h), a3, a4, fun x hx => (h1 x (a1.trans hx.le)).trans (a5 x hx),
      ⟨z, h2 z (a1.trans_lt hz') hz, hz'⟩, ih a7 (fun x hx => and_congr (h1 x hx) Iff.rfl) fun z hz h => ⟨h2 z hz h.1, h.2⟩⟩

theorem image_Icc_of {T : ℝ → ℝ} (hT : StrictMono T) (hs : Function.Surjective T) (a b y : ℝ) :
    y ∈ T '' Icc a b ↔ y ∈ Icc (T a) (T b) := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hT.monotone hx.1, hT.monotone hx.2⟩
  · intro h
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, ⟨hT.le_iff_le.1 h.1, hT.le_iff_le.1 h.2⟩, rfl⟩

theorem Rgn.image {n : ℕ} {T : ℝ → ℝ} (hT : StrictMono T) (hs : Function.Surjective T) (T0 : T 0 = 0) :
    ∀ {D G : Set ℝ}, Rgn n D G → Rgn n (T '' D) (T '' G) := by
  have mem : ∀ {S : Set ℝ} {x : ℝ}, T x ∈ T '' S ↔ x ∈ S := hT.injective.mem_set_image
  induction n with
  | zero =>
    rintro D G H _ ⟨x, hx, rfl⟩
    rw [← T0]; exact hT (H x hx)
  | succ n ih =>
    rintro D G ⟨x₀, a, b, a1, a2, a3, a4, a5, ⟨z, hz, hz'⟩, a7⟩
    refine ⟨T x₀, T a, T b, by rw [← T0]; exact hT.monotone a1, fun h => a2 (mem.1 h), hT a3, hT a4, fun y hy => ?_,
      ⟨T z, ⟨z, hz, rfl⟩, hT hz'⟩, ?_⟩
    · obtain ⟨x, rfl⟩ := hs y
      rw [mem, a5 x (hT.lt_iff_lt.1 hy), mem_Icc, mem_Icc, hT.le_iff_le, hT.le_iff_le]
    · have key : ∀ S : Set ℝ, {y | y ∈ T '' S ∧ y < T x₀} = T '' {x | x ∈ S ∧ x < x₀} := fun S => by
        ext y
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, hT.lt_iff_lt.1 h⟩, rfl⟩
        · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hT h⟩
      rw [key, key]; exact ih a7

theorem Rgn.zero_out {n : ℕ} : ∀ {D G : Set ℝ}, Rgn n D G → (0 : ℝ) ∉ G := by
  induction n with
  | zero => exact fun H h => lt_irrefl _ (H 0 h)
  | succ n ih =>
    rintro D G ⟨x₀, a, b, a1, a2, a3, a4, a5, -, a7⟩ h
    rcases a1.eq_or_lt with h1 | h1
    · exact a2 (h1 ▸ h)
    · exact ih a7 ⟨h, h1⟩

/-- The reflected set. -/
def ng (G : Set ℝ) : Set ℝ := {x | -x ∈ G}

theorem ng_ng (G : Set ℝ) : ng (ng G) = G := by ext x; simp [ng]

/-- The closed half-plane without the real points in `G`. -/
def OffS (G : Set ℝ) : Set Sph := closure half \ realPt '' G

/-- The partial sums agree through `h` off `G`. -/
def Fits (h : SphereMap) (G : Set ℝ) (w v : Word) : Prop :=
  ∀ (e : Side) (r : ℝ), 0 ≤ r → e.sign * r ∉ G → v.cum e |rl h (e.sign * r)| = w.cum e r

/-- The setting: an embedding which is real off `G`, and two words. -/
structure Md (h : SphereMap) (D G : Set ℝ) (w v : Word) : Prop where
  emb : Emb h
  zero : h (pt 0) = pt 0
  real : ∀ x ∉ G, ∃ y, h (realPt x) = realPt y
  deep : ∀ z ∈ D, h (realPt z) ∈ half
  hw : w.ready
  hv : v.ready
  fits : Fits h G w v

/-- An embedding which is onto is a dilation. -/
theorem dil_of (hh : Emb h) (h0 : h (pt 0) = pt 0) (e : h '' half = half) :
    ∃ r : ℝ, 0 < r ∧ EqOn h (dilation r) (closure half) := by
  obtain ⟨a, b, ha, h1⟩ := N7_3Fin.aff_of_range hh.pre Emb.id (by rw [e, image_id])
  have h2 := h1 pt_zero_mem
  rw [h0, ← N7_3Fin.realPt_zero] at h2
  have h3 : realPt 0 = realPt (a * 0 + b) := h2.trans (N7_3Fin.aff_realPt a b 0)
  have hb : b = 0 := by have := realPt_inj h3; linarith
  refine ⟨a, ha, fun z hz => ?_⟩
  rw [N17_2Chart.dilation_eq, h1 hz, hb]; rfl

/-- An embedding which is real everywhere on the line is onto. -/
theorem onto_of_real (hh : Emb h) (h0 : h (pt 0) = pt 0) (hr : ∀ x : ℝ, ∃ y, h (realPt x) = realPt y) :
    h '' half = half := by
  refine (N13_2Fin.gap_or_all (s := .right) hh one_pos h0 (b := 1) fun y _ => hr y).resolve_left ?_
  rintro ⟨j, hj⟩
  have hc := Emb.rl_cont hh
  have big : ∀ (s : Side) (B : ℝ), ∀ᶠ x in atTop, B < |rl h (s.sign * x)| := fun s B => by
    have h1 : Tendsto (fun x : ℝ => h (realPt (s.sign * x))) atTop (𝓝 pole) := by
      have h2 := (hh.cont _ pole_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_real s, .of_forall fun x => realPt_mem _⟩)
      rwa [hh.inf] at h2
    filter_upwards [h1.eventually ((far_open |B|).mem_nhds (pole_far |B|))] with x hx
    rw [real_rl (hr _)] at hx
    have h3 : |B| < ‖((rl h (s.sign * x) : ℝ) : ℂ)‖ := pt_far.1 hx
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    exact (le_abs_self B).trans_lt h3
  obtain ⟨x, hx1, hx2⟩ := ((big .right |j|).and (eventually_gt_atTop 0)).exists
  obtain ⟨y, hy1, hy2⟩ := ((big .left |j|).and (eventually_gt_atTop 0)).exists
  simp only [Side.sign, one_mul, neg_mul] at hx1 hy1
  have p1 := Emb.pos hh h0 hx2 (real_rl (hr x))
  have p2 := Emb.neg hh h0 (show -y < 0 by linarith) (real_rl (hr (-y)))
  rw [abs_of_pos p1] at hx1
  rw [abs_of_neg p2] at hy1
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show -y ≤ x by linarith) hc.continuousOn
    (show j ∈ Icc (rl h (-y)) (rl h x) from ⟨by linarith [neg_abs_le j], by linarith [le_abs_self j]⟩)
  exact hj ⟨realPt z, realPt_mem z, by rw [real_rl (hr z), hz]⟩

/-- **The case without missing intervals.** -/
theorem rel_dil (hk : 0 < k) (H : Md h D ∅ w v) : Rel k h S w v := by
  have hr : ∀ x : ℝ, ∃ y, h (realPt x) = realPt y := fun x => H.real x (notMem_empty x)
  obtain ⟨r, hr0, he⟩ := dil_of H.emb H.zero (onto_of_real H.emb H.zero hr)
  have hrl : ∀ x, rl h x = r * x := fun x => rl_of (by
    rw [he (realPt_mem x), N17_2Chart.dilation_eq, N7_3Fin.aff_realPt, add_zero])
  have e1 : chordal k v = (chordal k w).map fun A => A.map (dilation r) := by
    rw [← N61_1.chordal_wdil' hk H.hw.1 hr0]
    refine N14_1.chordal_eq_of_cum hk H.hv.1 (N61_1.ordered_wdil hr0 H.hw.1) fun s x hx => ?_
    rw [N14_1.cum_wdil_div hr0]
    have h1 := H.fits s (x / r) (by positivity) (notMem_empty _)
    rw [hrl, abs_mul, abs_mul, abs_of_pos hr0, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, abs_of_nonneg (by positivity)] at h1
    rw [← h1]; congr 1; field_simp
  intro V hV h0 M hM hMS
  have hm : Measurable fun A : Curve => A.map (dilation r) :=
    N61_1.measurable_cmap (N17_2Rev.continuous_dilation hr0)
  have := StageLaw.isProbabilityMeasure_chordal hk H.hw.1
  have e2 : (∀ᵐ Y ∂chordal k v, Y.through V ∉ M) ↔ ∀ᵐ X ∂chordal k w, (X.map (dilation r)).through V ∉ M := by
    rw [e1]
    exact ⟨fun h => ae_of_ae_map hm.aemeasurable h, fun h => AeFactor.ae_map_of_ae hm h⟩
  rw [e2]
  refine eventually_congr ?_
  filter_upwards [N3_2.ae_trace hk H.hw.1] with X hX
  rw [N17_2Chart.map_congr hX he]

theorem closed_real {a b : ℝ} : IsClosed (realPt '' Icc a b) :=
  (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

theorem meas_img (hg : Emb g) (a b : ℝ) : MeasurableSet {Z : Curve | Z.trace ⊆ g '' Off a b} := by
  have h1 : IsClosed (g '' closure half) := (half_compact.image_of_continuousOn hg.cont).isClosed
  have hsub : realPt '' Icc a b ⊆ closure half := by rintro _ ⟨x, -, rfl⟩; exact realPt_mem x
  have h2 : IsClosed (g '' (realPt '' Icc a b)) :=
    ((closed_real.isCompact).image_of_continuousOn (hg.cont.mono hsub)).isClosed
  have e : {Z : Curve | Z.trace ⊆ g '' Off a b} =
      {Z : Curve | Z.trace ⊆ g '' closure half} ∩ {Z | Disjoint Z.trace (g '' (realPt '' Icc a b))} := by
    ext Z
    constructor
    · intro h
      refine ⟨h.trans (image_mono off_sub), disjoint_left.2 fun x hx hx' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := h hx
      obtain ⟨z, hz, e⟩ := hx'
      exact hy.2 (hg.inj (hsub hz) hy.1 e ▸ hz)
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := h.1 hx
      exact ⟨y, ⟨hy, fun hy' => disjoint_left.1 h.2 hx ⟨y, hy', rfl⟩⟩, rfl⟩
  rw [e]
  exact (N10_3Fin.isClosed_sub h1).measurableSet.inter (N10_3Fin.isOpen_miss h2).measurableSet

/-- **The removal of the last missing interval on the right.** -/
theorem multi_step (hk : ordinary k) {m n : ℕ}
    (ih : ∀ (D G : Set ℝ) (h : SphereMap) (w v : Word), Rgn n D G → Rgn m (ng D) (ng G) → Md h D G w v →
      Rel k h (h '' OffS G) w v)
    (D G : Set ℝ) (h : SphereMap) (w v : Word) (H1 : Rgn (n + 1) D G) (H2 : Rgn m (ng D) (ng G)) (H : Md h D G w v) :
    Rel k h (h '' OffS G) w v := by
  have hG0 := H1.zero_out
  obtain ⟨x₀, a, b, hx₀, hxG, hxa, hab, hGi, ⟨z₀, hz₀, hz₀'⟩, hrest⟩ := H1
  obtain ⟨q, g, T, hq, hg, q0, g0, hqg, hT, T0, hgT, hTo, hTs, hqr⟩ := peel H.emb H.zero hx₀ (H.real x₀ hxG)
  obtain ⟨u, hu, uL, uR, uQ⟩ := mid_word H.hw H.hv hT T0 hx₀ hTo hq q0 hqr
  have hy₀ : 0 ≤ T x₀ := by rw [← T0]; exact hT.monotone hx₀
  -- the inner map is real off the last interval
  have gr : ∀ x ∉ Icc a b, ∃ y, g (realPt x) = realPt y := fun x hx => by
    by_cases h1 : x ≤ x₀
    · exact ⟨_, hgT x h1⟩
    · obtain ⟨t, ht⟩ := H.real x fun h2 => hx ((hGi x (not_le.1 h1)).1 h2)
      rw [← hqg _ (realPt_mem x)] at ht
      exact Emb.real_back hq (hg.maps (realPt_mem x)) ht
  -- the image of a point to the right of `x₀`
  have gR : ∀ {x y : ℝ}, x₀ < x → g (realPt x) = realPt y → T x₀ ≤ y := fun {x y} h1 h2 => by
    by_contra h3
    obtain ⟨x', h4, h5⟩ := hTo y (not_le.1 h3).le
    have h6 := hgT x' h4
    rw [h5, ← h2] at h6
    have := realPt_inj (hg.inj (realPt_mem x') (realPt_mem x) h6)
    linarith
  have ha0 : 0 < a := hx₀.trans_lt hxa
  have ggap : ∃ j : ℝ, realPt j ∉ g '' closure half := by
    refine (N13_2Fin.gap_or_all (s := .left) hg ha0 g0 (b := b) fun y hy => gr y fun h1 => hy (by
      simpa [N13_2Fin.Gap, Side.opp, Side.sign] using h1)).resolve_right fun h1 => ?_
    obtain ⟨r, hr0, he⟩ := dil_of hg g0 h1
    have e1 : g (realPt z₀) = realPt (r * z₀) := by
      rw [he (realPt_mem z₀), N17_2Chart.dilation_eq, N7_3Fin.aff_realPt, add_zero]
    obtain ⟨t, ht⟩ := hqr _ (gR hz₀' e1)
    rw [← e1, hqg _ (realPt_mem z₀)] at ht
    exact realPt_not_half t (ht ▸ H.deep z₀ hz₀)
  have Ig : Incl g a b := ⟨ha0, hab, hg.cont, hg.inj, hg.up, hg.diff, g0, hg.inf, gr, ggap⟩
  have hfg : Fit g a b w u := by
    intro e r hr he
    cases e
    · have h1 : Side.left.sign * r ≤ 0 := by simp only [Side.sign]; linarith
      rw [rl_of (hgT _ (h1.trans hx₀)), uL _ h1]
      congr 1; simp only [Side.sign]; rw [neg_one_mul, abs_neg, abs_of_nonneg hr]
    · simp only [Side.sign, one_mul] at he ⊢
      by_cases h1 : r < x₀
      · rw [rl_of (hgT _ h1.le), uR _ hr h1, abs_of_nonneg hr]
      · have hrG : r ∉ G := fun h2 => by
          rcases (not_lt.1 h1).lt_or_eq with h3 | h3
          · exact he ((hGi r h3).1 h2)
          · exact hxG (h3 ▸ h2)
        have h2 := real_rl (gr r he)
        have h3 : T x₀ ≤ rl g r := by
          rcases (not_lt.1 h1).lt_or_eq with h3 | h3
          · exact gR h3 h2
          · rw [← h3, rl_of (hgT x₀ le_rfl)]
        have h4 : rl q (rl g r) = rl h r := by
          have : q (realPt (rl g r)) = h (realPt r) := by rw [← h2, hqg _ (realPt_mem r)]
          unfold rl at this ⊢; rw [this]
        have h5 := H.fits .right r hr (by simpa [Side.sign] using hrG)
        simp only [Side.sign, one_mul] at h5
        rw [uQ _ h3, h4, h5]
  have R1 := rel_incl hk Ig H.hw hu hfg
  -- the outer map
  set D₁ : Set ℝ := {z | z ∈ D ∧ z < x₀} with hD₁
  set G₁ : Set ℝ := {x | x ∈ G ∧ x < x₀} with hG₁
  have back : ∀ {y : ℝ}, y < T x₀ → ∃ x < x₀, T x = y := fun {y} hy => by
    obtain ⟨x, -, rfl⟩ := hTo y hy.le
    exact ⟨x, hT.lt_iff_lt.1 hy, rfl⟩
  have qh : ∀ x ≤ x₀, q (realPt (T x)) = h (realPt x) := fun x hx => by rw [← hgT x hx, hqg _ (realPt_mem x)]
  have Hq : Md q (T '' D₁) (T '' G₁) u v := by
    refine ⟨hq, q0, fun y hy => ?_, ?_, hu, H.hv, fun e r hr he => ?_⟩
    · rcases lt_or_ge y (T x₀) with h1 | h1
      · obtain ⟨x, hx, rfl⟩ := back h1
        rw [qh x hx.le]; exact H.real x fun h2 => hy ⟨x, ⟨h2, hx⟩, rfl⟩
      · exact hqr y h1
    · rintro _ ⟨z, hz, rfl⟩
      rw [qh z hz.2.le]; exact H.deep z hz.1
    · have key : ∀ y < T x₀, y ∉ T '' G₁ → ∃ x < x₀, T x = y ∧ x ∉ G ∧ rl q y = rl h x := fun y h1 h2 => by
        obtain ⟨x, hx, rfl⟩ := back h1
        refine ⟨x, hx, rfl, fun h3 => h2 ⟨x, ⟨h3, hx⟩, rfl⟩, ?_⟩
        have := qh x hx.le
        unfold rl; rw [this]
      cases e
      · simp only [Side.sign, neg_one_mul] at he ⊢
        have h0 : -r ≤ 0 := by linarith
        rcases (h0.trans hy₀).lt_or_eq with h1 | h1
        · obtain ⟨x, hx, e1, hxG', e2⟩ := key _ h1 he
          have hx0 : x ≤ 0 := by rw [← hT.le_iff_le, e1, T0]; exact h0
          have h5 := H.fits .left (-x) (by linarith) (by simpa [Side.sign] using hxG')
          simp only [Side.sign, neg_mul, one_mul, neg_neg] at h5
          have h6 := uL x hx0
          rw [e1, abs_neg, abs_of_nonneg hr] at h6
          rw [e2, h5, h6, abs_of_nonpos hx0]
        · have h2 : r = 0 := by linarith
          subst h2
          rw [neg_zero, rl_of (y := 0) (by rw [N7_3Fin.realPt_zero]; exact q0), abs_zero]
          have h5 := H.fits .left 0 le_rfl (by simpa using hG0)
          rw [mul_zero, rl_of (y := 0) (by rw [N7_3Fin.realPt_zero]; exact H.zero), abs_zero] at h5
          have h6 := uL 0 le_rfl
          rw [T0, abs_zero] at h6
          rw [h5, h6]
      · simp only [Side.sign, one_mul] at he ⊢
        rcases lt_or_ge r (T x₀) with h1 | h1
        · obtain ⟨x, hx, e1, hxG', e2⟩ := key _ h1 he
          have hx0 : 0 ≤ x := by rw [← hT.le_iff_le, e1, T0]; exact hr
          have h5 := H.fits .right x hx0 (by simpa [Side.sign] using hxG')
          simp only [Side.sign, one_mul] at h5
          have h6 := uR x hx0 hx
          rw [e1, abs_of_nonneg hr, abs_of_nonneg hx0] at h6
          rw [e2, h5, h6]
        · have := uQ r h1
          rw [abs_of_nonneg hr] at this
          exact this.symm
  have N1 : Rgn n (T '' D₁) (T '' G₁) := hrest.image hT hTs T0
  have N2 : Rgn m (ng (T '' D₁)) (ng (T '' G₁)) := by
    have hT' : StrictMono fun x => -T (-x) := fun x y hxy => neg_lt_neg (hT (neg_lt_neg hxy))
    have hs' : Function.Surjective fun x => -T (-x) := fun y => by
      obtain ⟨x, hx⟩ := hTs (-y)
      exact ⟨-x, by simp [hx]⟩
    have e : ∀ S : Set ℝ, ng (T '' S) = (fun x => -T (-x)) '' ng S := fun S => by
      ext y
      constructor
      · rintro ⟨x, hx, e⟩; exact ⟨-x, by simpa [ng] using hx, by simp [e]⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hx, by simp⟩
    rw [e, e]
    refine Rgn.image hT' hs' (by simp [T0]) (H2.congr (fun x hx => ?_) fun z hz h => ⟨h, by linarith⟩)
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, lt_of_le_of_ne (by linarith) fun h1 => ?_⟩
      exact hxG (h1 ▸ h)
  have R2 := ih _ _ q u v N1 N2 Hq
  have hoff : ∀ z ∈ OffS G, z ∈ Off a b := fun z hz => ⟨hz.1, by
    rintro ⟨x, hx, rfl⟩; exact hz.2 ⟨x, (hGi x (hxa.trans_le hx.1)).2 hx, rfl⟩⟩
  refine (Rel.comp (S₁ := g '' Off a b) hq.cont hq.inj q0 hg.cont hg.maps hk.1 H.hw.1 hu.1 R1 R2
    ((image_mono off_sub).trans hg.maps.image_subset) (meas_img hg a b) ?_ ?_).congr_map hk.1 H.hw.1
    fun z hz => (hqg z hz).symm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨g z, ⟨hg.maps hz.1, ?_⟩, hqg z hz.1⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    rw [← hgT x hx.2.le] at e
    exact hz.2 ⟨x, hx.1, hg.inj (realPt_mem x) hz.1 e⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨g z, ⟨z, hoff z hz, rfl⟩, hqg z hz.1⟩

/-- The reflected setting. -/
theorem Md.flip (H : Md h D G w v) : Md (fl .right ∘ h ∘ fl .right) (ng D) (ng G) (sw .right w) (sw .right v) := by
  have hrd : ∀ {u : Word}, u.ready → (sw .right u).ready := fun hu => by
    rw [N42_1Fin.ready_iff] at hu ⊢
    exact ⟨N6_4Fin.sw_ordered hu.1 _, fun s => by rw [cum_sw]; exact hu.2 _⟩
  have fr : ∀ x : ℝ, fl .right (realPt x) = realPt (-x) := fun x => by
    rw [N6_4Fin.fl_real]; simp [Side.sign]
  refine ⟨Emb.flip H.emb _, by simp only [Function.comp_apply, N6_4Fin.fl_zero, H.zero], fun x hx => ?_, fun z hz => ?_,
    hrd H.hw, hrd H.hv, fun e r hr he => ?_⟩
  · obtain ⟨y, hy⟩ := H.real (-x) hx
    exact ⟨-y, by simp only [Function.comp_apply, fr, hy]⟩
  · simp only [Function.comp_apply, fr]
    exact N6_4Fin.fl_half _ (H.deep (-z) hz)
  · have h1 : -(e.sign * r) ∉ G := he
    obtain ⟨y, hy⟩ := H.real _ h1
    have e1 : rl (fl .right ∘ h ∘ fl .right) (e.sign * r) = -y := rl_of (by simp only [Function.comp_apply, fr, hy])
    have h2 : e.opp.sign * r = -(e.sign * r) := by rw [N7_3Fin.sign_opp]; ring
    have h3 := H.fits e.opp r hr (by rw [h2]; exact h1)
    rw [h2, rl_of hy] at h3
    rw [e1, abs_neg, cum_sw, cum_sw]
    exact h3

theorem multi_all (hk : ordinary k) {m : ℕ}
    (base : ∀ (D G : Set ℝ) (h : SphereMap) (w v : Word), Rgn 0 D G → Rgn m (ng D) (ng G) → Md h D G w v →
      Rel k h (h '' OffS G) w v) (n : ℕ) : ∀ (D G : Set ℝ) (h : SphereMap) (w v : Word), Rgn n D G → Rgn m (ng D) (ng G) →
      Md h D G w v → Rel k h (h '' OffS G) w v := by
  induction n with
  | zero => exact base
  | succ n ih => exact multi_step hk ih

/-- **The chord read through an embedding with several missing intervals.** -/
theorem multi (hk : ordinary k) {m n : ℕ} (H1 : Rgn n D G) (H2 : Rgn m (ng D) (ng G)) (H : Md h D G w v) :
    Rel k h (h '' OffS G) w v := by
  have b0 : ∀ (D G : Set ℝ) (h : SphereMap) (w v : Word), Rgn 0 D G → Rgn 0 (ng D) (ng G) → Md h D G w v →
      Rel k h (h '' OffS G) w v := fun D G h w v h1 h2 H => by
    have hG : G = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have h3 := h1 x hx
      have h4 : -x < 0 := h2 (-x) (by simpa [ng] using hx)
      linarith
    subst hG
    exact rel_dil hk.1 H
  refine multi_all hk (fun D G h w v h1 h2 H => ?_) n D G h w v H1 H2 H
  have H' := H.flip
  have h3 := multi_all hk b0 m (ng D) (ng G) _ _ _ h2 (by rw [ng_ng, ng_ng]; exact h1) H'
  have h4 := h3.flip hk.1 H'.hw.1 H'.hv.1 H'.emb.cont .right
  have ff : ∀ z : Sph, fl .right (fl .right z) = z := N6_4Fin.fl_fl .right
  have e1 : ∀ {u : Word}, u.ordered → chordal k u = chordal k (sw .right (sw .right u)) := fun hu =>
    N14_1.chordal_eq_of_cum hk.1 hu (N6_4Fin.sw_ordered (N6_4Fin.sw_ordered hu _) _) fun s r _ => by
      rw [cum_sw, cum_sw]; cases s <;> rfl
  refine ((h4.congr (e1 H.hw.1) (e1 H.hv.1)).congr_map hk.1 H.hw.1 fun z _ => ?_).mono ?_
  · simp only [Function.comp_apply, ff]
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨fl .right (h z), ⟨fl .right z, ⟨N6_4Fin.fl_closed _ hz.1, ?_⟩, by simp only [Function.comp_apply, ff]⟩, ff _⟩
    rintro ⟨x, hx, e⟩
    refine hz.2 ⟨-x, hx, ?_⟩
    have := congrArg (fl .right) e
    rw [ff, N6_4Fin.fl_real] at this
    simpa [Side.sign] using this

end IGBlueprint.Lib.N77_3Fin.Sup
