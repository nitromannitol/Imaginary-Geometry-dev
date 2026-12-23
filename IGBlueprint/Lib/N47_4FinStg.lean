import IGBlueprint.Lib.N47_4FinPin

/-!
# Node 47.4: the pins of a cell at both sides

`pin_free`: if the lift does not depend on the pin (`OneLift`), the relation between the secants of the chart and the secants of the walks
holds at both sides and for all pairs of times between which the walk stays inside.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N29_8Plane (Hs ext0 ext0_eq)
open IGBlueprint.Lib.N47_2Fin.Pie (root tr_inj tr_half)

variable {K : ℝ} {p : Word × ℝ} {L R : Curve} {n : ℕ} {c : Cod}

/-- The code `c` with the lifts moved by `a` and another pin. -/
def shiftC (c : Cod) (a : ℝ) (θ : C(Ic, ℝ)) (t t' x y : ℝ) : Cod :=
  (c.1, (c.2.1.1 + ContinuousMap.const _ a, c.2.1.2 + ContinuousMap.const _ a), c.2.2.1, (θ, (t, t', x, y)))

theorem shift_tn (a : ℝ) (θ : C(Ic, ℝ)) (t t' x y : ℝ) {z w : ℂ} (hz : z ∈ closure H) (hw : w ∈ closure H) (hzw : z ≠ w) :
    (shiftC c a θ t t' x y).tn z w = c.tn z w + a := by
  unfold Cod.tn
  rw [dite_eq_left ⟨⟨hz, hw⟩, hzw⟩, dite_eq_left ⟨⟨hz, hw⟩, hzw⟩]; rfl

theorem shift_ar (a : ℝ) (θ : C(Ic, ℝ)) (t t' x y : ℝ) {z : ℂ} (hz : z ∈ H) : (shiftC c a θ t t' x y).ar z = c.ar z + a := by
  show ext0 _ z = ext0 _ z + a
  rw [ext0_eq _ hz, ext0_eq _ hz]; rfl

theorem first_simple {d : Curve} (hd : d.Simple) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : d.firstTime {d.run t} = t :=
  hd (N17_2Step.firstTime_spec (run_mem d ht)).1 ht (first_run (run_mem d ht))

/-- **The relation at both sides.** -/
theorem pin_free (hO : OneLift K p L R) (hB : Btw L R n) (hc : Rel K p L R n c) (hL : L.Simple) (hR : R.Simple) (s : Side)
    (hh : halfChord (s.select L R)) {x y t t' : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (h0 : 0 ≤ t) (htt : t < t') (ht1 : t' < 1)
    (hi : ∀ r ∈ Icc t t', (s.select L R).run r ∈ half) (ex : (s.select L R).run t = pt (c.f x)) (ey : (s.select L R).run t' = pt (c.f y)) :
    br (vl (s.select L R)) t (vl (s.select L R) t') = c.tn x y + s.select π 0 := by
  have hs : (s.select L R).Simple := by cases s; exacts [hL, hR]
  obtain ⟨p1, p2, p3, p4⟩ := path01_of hs hh
  set W := vl (s.select L R) with hW
  have ht' : t' ∈ Ico (0 : ℝ) 1 := ⟨h0.trans htt.le, ht1⟩
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨h0, htt.trans ht1⟩
  have hx0 : 0 ≤ s.sign * x := le_of_lt hx
  have hy0 : 0 ≤ s.sign * y := le_of_lt hy
  have f1 : (s.select L R).firstTime {pt (c.f x)} = t := by rw [← ex]; exact first_simple hs (Ico_subset_Icc_self ht)
  have f2 : (s.select L R).firstTime {pt (c.f y)} = t' := by rw [← ey]; exact first_simple hs (Ico_subset_Icc_self ht')
  have hxy : |x| < |y| := by
    rcases lt_trichotomy |x| |y| with h | h | h
    · exact h
    · have : x = y := by
        have h1 : 0 < s.sign * x := hx
        have h2 : 0 < s.sign * y := hy
        have h3 : |s.sign * x| = |s.sign * y| := by rw [abs_mul, abs_mul, h]
        rw [abs_of_pos h1, abs_of_pos h2] at h3
        refine mul_left_cancel₀ ?_ h3
        rintro h4; rw [h4, zero_mul] at h1; exact lt_irrefl _ h1
      rw [this, f2] at f1; exact absurd f1 htt.ne'
    · have h1 := hc.geom.times hL hR s hy0 hx0 h
      rw [f1, f2] at h1; exact absurd h1 htt.not_gt
  have hne : (x : ℂ) ≠ y := fun e => by rw [Complex.ofReal_injective e] at hxy; exact lt_irrefl _ hxy
  have hyx : (y : ℂ) - x ≠ 0 := sub_ne_zero.2 hne.symm
  have wx : W t = c.f x := by show value ((s.select L R).run t) = _; rw [ex]; rfl
  have wy : W t' = c.f y := by show value ((s.select L R).run t') = _; rw [ey]; rfl
  -- both are lifts of one secant
  have a1 : ArgOf (c.tn x y + s.select π 0) (W t' - W t) := by
    have h1 := argMul (hc.pair x (real_cl _) y (real_cl _) hne).1 (ar0_argOf hyx)
    rw [ar0_side s hx hy hxy, div_mul_cancel₀ _ hyx, ← wx, ← wy] at h1
    exact h1
  have a2 : ArgOf (br W t (W t')) (W t' - W t) := br_argOf h0 (p1.seg (htt.trans ht1)) (p1.ne htt ht1 h0)
  obtain ⟨k, hk⟩ := N27_1Fin.argOf_diff a2 a1
  -- the code with the new pin
  have hmax : ∀ r ∈ Ico (0 : ℝ) 1, max r t' ∈ Ico (0 : ℝ) 1 ∧ t < max r t' := fun r hr =>
    ⟨⟨le_max_of_le_left hr.1, max_lt hr.2 ht1⟩, lt_max_of_lt_right htt⟩
  have hthc : ContinuousOn (fun r => br W t (W (max r t'))) (Ico 0 1) := fun r hr => by
    obtain ⟨m1, m2⟩ := hmax r hr
    have h1 := br_cont h0 (p1.seg (htt.trans ht1)) p1.zero (p1.up _ m1) (p1.ne m2 m1.2 h0)
    have h2 : ContinuousWithinAt (fun r => W (max r t')) (Ico 0 1) r :=
      ContinuousWithinAt.comp (f := fun r => max r t') (p1.cont _ m1) (continuous_id.max continuous_const).continuousWithinAt
        fun u hu => (hmax u hu).1
    exact ContinuousAt.comp_continuousWithinAt (f := fun r => W (max r t')) h1 h2
  let θ : C(Ic, ℝ) := ⟨fun r => br W t (W (max r.1 t')), continuousOn_iff_continuous_domRestrict.1 hthc⟩
  set c' := shiftC c (k * fullTurn) θ t t' x y with hc'd
  have kh : ∀ r ∈ Ico (0 : ℝ) 1, c'.th r = br W t (W (max r t')) := fun r hr => by
    rw [Cod.th, dite_eq_left hr]; rfl
  have hmx : ∀ r ∈ Ico t' 1, r ∈ Ico (0 : ℝ) 1 ∧ max r t' = r := fun r hr => ⟨⟨ht'.1.trans hr.1, hr.2⟩, max_eq_left hr.1⟩
  have hc' : Rel K p L R n c' := by
    refine ⟨hc.hol, hc.val, hc.inj, hc.up, hc.off, hc.base, hc.first, hc.rgt, hc.lft, hc.far, hc.ord, fun z hz w hw hzw => ?_, fun z hz => ?_,
      hc.leg, hc.fil, hc.wrd, s, h0, htt, ht1, hx, hy, hi, ex, ey, fun r hr => ?_, fun ε hε => ?_, ?_⟩
    · obtain ⟨b1, b2⟩ := hc.pair z hz w hw hzw
      rw [shift_tn _ _ _ _ _ _ hz hw hzw, shift_tn _ _ _ _ _ _ hw hz hzw.symm]
      exact ⟨(N29_1.argOf_add_int_mul k).2 b1, by rw [b2]⟩
    · rw [shift_ar _ _ _ _ _ _ hz]
      refine ((hc.arg z hz).add_const (k * fullTurn)).congr fun m => ?_
      rw [shift_tn _ _ _ _ _ _ (subset_closure hz) (subset_closure (Cht.step_mem hz m)) (Cht.step_ne z m)]
    · obtain ⟨m1, m2⟩ := hmx r hr
      show ArgOf (c'.th r) _
      rw [kh r m1, m2]
      exact br_argOf h0 (p1.seg (htt.trans ht1)) (p1.ne (htt.trans_le hr.1) hr.2 h0)
    · show ∀ᶠ r in 𝓝[<] (1 : ℝ), c'.th r ∈ _
      filter_upwards [p3.eventually (br_far h0 (p1.seg (htt.trans ht1)) hε), Ico_mem_nhdsLT ht1] with r h1 hr
      obtain ⟨m1, m2⟩ := hmx r hr
      rw [kh r m1, m2]
      have h2 := ar0_mem (w := W r - W 0) (by rw [Complex.sub_im, p1.zero, sub_zero]; exact p1.up r m1)
      rw [abs_lt] at h1
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · show c'.th t' = c'.tn x y + s.select π 0
      rw [kh t' ht', max_self, shift_tn _ _ _ _ _ _ (real_cl _) (real_cl _) hne]
      linarith
  have h1 := hO n hB (c, c') ⟨hc, hc', rfl⟩
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have h2 : c.2.1.2 ⟨Complex.I, hI⟩ + k * fullTurn = c.2.1.2 ⟨Complex.I, hI⟩ := congrFun (congrArg DFunLike.coe h1) ⟨Complex.I, hI⟩
  have h3 : (k : ℝ) * fullTurn = 0 := by linarith
  rw [h3] at hk
  linarith

/-! ### In the disc -/

/-- **The pins of a cell at both sides.** -/
def Strong (R : RoundCell) (u : ℂ) (Z : BankPair) : Prop :=
  ∀ s : Side, ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ioo t 1, ∀ x ∈ s.ray, ∀ y ∈ s.ray,
    (((Z s).map (toOut u)).part t v).trace ⊆ half → ((Z s).map (toOut u)).run t = R.chart u (realPt x) →
      ((Z s).map (toOut u)).run v = R.chart u (realPt y) → ∀ a, escapingSecants ((Z s).map (toOut u)) a → a t v = R.turn x y + s.select π 0

/-- Secants with the normalization at the end are unique. -/
theorem esc_uniq {W : Curve} {a a' : ℝ → ℝ → ℝ} (ha : escapingSecants W a) (ha' : escapingSecants W a') {t v : ℝ} (ht : 0 ≤ t) (htv : t < v)
    (hv : v < 1) : a t v = a' t v := by
  have hc : IsPreconnected (secantDomain (Ico (0 : ℝ) 1)) := (N28_2Fin.convex_secant (convex_Ico 0 1)).isPreconnected
  have hdom : ∀ {r}, r ∈ Ioo t 1 → (t, r) ∈ secantDomain (Ico (0 : ℝ) 1) := fun {r} hr => ⟨⟨ht, hr.1.trans hr.2⟩, ⟨ht.trans hr.1.le, hr.2⟩, hr.1⟩
  obtain ⟨r, h1, h2, h3⟩ := ((ha.2 t ⟨ht, htv.trans hv⟩).and ((ha'.2 t ⟨ht, htv.trans hv⟩).and (Ioo_mem_nhdsLT (htv.trans hv)))).exists
  have key := N29_1.connected_turn_constant hc (d := fun p : ℝ × ℝ => a p.1 p.2 - a' p.1 p.2) (ha.1.1.sub ha'.1.1)
    (fun p hp => N27_1Fin.argOf_diff (ha.1.2 p hp) (ha'.1.2 p hp)) (hdom ⟨htv, hv⟩) (hdom h3)
  simp only at key
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (ha.1.2 _ (hdom h3)) (ha'.1.2 _ (hdom h3))
  simp only at hn
  have hpi := Real.pi_pos
  have h4 : n = 0 := by
    have e : (n : ℝ) * (2 * π) = a t r - a' t r := by rw [hn]; rfl
    have b1 : (n : ℝ) < 1 := by
      by_contra h; push Not at h
      have : 2 * π ≤ (n : ℝ) * (2 * π) := by nlinarith
      linarith [h1.2, h2.1]
    have b2 : (-1 : ℝ) < n := by
      by_contra h; push Not at h
      have : (n : ℝ) * (2 * π) ≤ -(2 * π) := by nlinarith
      linarith [h1.1, h2.2]
    have b3 : n < 1 := by exact_mod_cast b1
    have b4 : -1 < n := by exact_mod_cast b2
    omega
  rw [h4] at hn
  simp only [Int.cast_zero, zero_mul] at hn
  linarith

variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ} {S : ℂ → ℂ → ℝ} {ρ : ℝ} {b : Steps}

theorem cell_strong (h : Stp d u f q Z Y l) (hc : Rel K p (Z .left) (Z .right) n c) (hB : Btw (Z .left) (Z .right) n)
    (hO : OneLift K p (Z .left) (Z .right)) (hL : Wide (Gx d f) l S) (hρ : 0 < ρ) :
    Strong (cellAt d u f S c ρ b) u (Z.projected (d.place u ∘ f)) := by
  intro s t ht v hv x hx y hy hhalf et ev a ha
  have hZs : s.select (Z .left) (Z .right) = Z s := by cases s <;> rfl
  obtain ⟨hs, hh⟩ := h.half_walk s
  obtain ⟨p1, p2, p3, p4⟩ := path01_of hs hh
  set W := vl (Z s) with hW
  set Φ : SphereMap := translate ((root d : ℝ) : ℂ) ∘ f with hΦ
  have hsub : (Z s).trace ⊆ closure half := hh.2.2
  have hPc := (placeStep d u h.u h.e h.e0).1
  have hPcl : closure disc = d.place u '' closure half := (N38_1Fin.frontier_strip (strip_place h.u h.e h.e0)).2.1
  have hoc : ContinuousOn (toOut u) (closure disc) :=
    (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u h.u)).continuousOn
  have e1 : ((Z.projected (d.place u ∘ f)) s).map (toOut u) = (Z s).map Φ := by
    show ((Z s).map (d.place u ∘ f)).map (toOut u) = _
    rw [N17_2Chart.map_map compact_chalf compact_cdisc hsub (hPc.comp h.geo.cont h.geo.maps) (fun x hx => by
      rw [hPcl]; exact mem_image_of_mem _ (h.geo.maps hx)) hoc]
    exact N17_2Chart.map_congr hsub fun x hx => h.out_eq hx
  rw [e1] at hhalf et ev ha
  have hΦc : ContinuousOn Φ (Z s).trace := (N5_2.continuous_translate _).comp_continuousOn (h.geo.cont.mono hsub)
  have hΦi : InjOn Φ (Z s).trace := fun x hx y hy e => h.geo.inj_seen (h.walk_seen s hx) (h.walk_seen s hy) (tr_inj _ e)
  obtain ⟨σ, hσ⟩ := exists_seen hΦc hΦi
  have hrun : ∀ r ∈ Ico (0 : ℝ) 1, Φ ((Z s).run r) = pt (Gx d f (W r)) := fun r hr => by
    have h1 := pt_vl hs hh hr
    rw [← h1]
    show translate _ (f (pt (W r))) = _
    rw [h.pt_loc (cl_iff.2 (p1.up r hr))]; rfl
  have hinjW : ∀ r t, 0 ≤ r → r < t → t < 1 → Gx d f (W r) ≠ Gx d f (W t) := fun r t h1 h2 h3 e => by
    have hr : r ∈ Ico (0 : ℝ) 1 := ⟨h1, h2.trans h3⟩
    have ht : t ∈ Ico (0 : ℝ) 1 := ⟨h1.trans h2.le, h3⟩
    have h4 : Φ ((Z s).run r) = Φ ((Z s).run t) := by rw [hrun r hr, hrun t ht, e]
    exact h2.ne (hs (Ico_subset_Icc_self hr) (Ico_subset_Icc_self ht)
      (hΦi (run_mem _ (Ico_subset_Icc_self hr)) (run_mem _ (Ico_subset_Icc_self ht)) h4))
  obtain ⟨A, hA1, hA2, hA3⟩ := escape hL p1 p3 hinjW
  obtain ⟨a₀, ha1, ha2⟩ := escape_curve hσ (v := Gx d f ∘ W) (fun r hr => by rw [hrun r hr]; rfl) hA1 hA2
  -- the times
  obtain ⟨t₀, ht₀, rfl⟩ := hσ.surj (y := t) (Ico_subset_Icc_self ht)
  obtain ⟨v₀, hv₀, rfl⟩ := hσ.surj (y := v) ⟨ht.1.trans hv.1.le, hv.2.le⟩
  have htv : t₀ < v₀ := (hσ.mono.lt_iff_lt ht₀ hv₀).1 hv.1
  have hv1 : v₀ < 1 := (hσ.mono.lt_iff_lt hv₀ ⟨zero_le_one, le_rfl⟩).1 (by rw [hσ.one]; exact hv.2)
  have ht' : t₀ ∈ Ico (0 : ℝ) 1 := ⟨ht₀.1, htv.trans hv1⟩
  have hv' : v₀ ∈ Ico (0 : ℝ) 1 := ⟨hv₀.1, hv1⟩
  have hat : ∀ (r x : ℝ), r ∈ Ico (0 : ℝ) 1 → ((Z s).map Φ).run (σ r) = (cellAt d u f S c ρ b).chart u (realPt x) →
      (Z s).run r = pt (c.f ((ρ * x : ℝ) : ℂ)) := fun r x hr e => by
    rw [hσ.run r (Ico_subset_Icc_self hr), hrun r hr, show realPt x = pt ((x : ℝ) : ℂ) from rfl, h.cell_chart hc hρ (real_cl _)] at e
    have h1 := OnePoint.coe_injective e
    have h2 := h.gx_inj (cl_iff.2 (p1.up r hr)) (Stp.code_cl hc (dil_mem hρ (real_cl x))) (by
      rw [show pt (W r) = _ from pt_vl hs hh hr]; exact h.walk_seen s (run_mem _ (Ico_subset_Icc_self hr))) (h.code_seen hc (dil_mem hρ (real_cl x))) h1
    rw [← pt_vl hs hh hr, Complex.ofReal_mul, ← h2]
  have ex := hat t₀ x ht' et
  have ey := hat v₀ y hv' ev
  have hray : ∀ {x : ℝ}, x ∈ s.ray → ρ * x ∈ s.ray := fun {x} hx => by
    have h1 : 0 < s.sign * x := hx
    show 0 < s.sign * (ρ * x)
    rw [mul_left_comm]; exact mul_pos hρ h1
  have ht0 : 0 < t₀ := by
    have h1 := hc.geom.times h.ord.1 h.ord.2.1 s (x := 0) (y := ρ * x) (by simp) (le_of_lt (hray hx)) (by
      rw [abs_zero, abs_pos]
      rintro e
      have : 0 < s.sign * (ρ * x) := hray hx
      rw [e, mul_zero] at this; exact lt_irrefl _ this)
    rw [hZs, ← ex, first_simple hs ht₀] at h1
    exact (N2_9.firstTime_nonneg _ _).trans_lt h1
  have hin : ∀ r ∈ Icc t₀ v₀, (Z s).run r ∈ half := fun r hr => by
    have hr1 : r ∈ Ico (0 : ℝ) 1 := ⟨ht₀.1.trans hr.1, hr.2.trans_lt hv1⟩
    have hrI := Ico_subset_Icc_self hr1
    have h1 : Φ ((Z s).run r) ∈ half := by
      rw [← hσ.run r hrI]
      refine hhalf ?_
      rw [N15_1.trace_part _ ht.1 hv.1.le hv.2.le]
      exact ⟨σ r, ⟨hσ.mono.monotoneOn ht₀ hrI hr.1, hσ.mono.monotoneOn hrI hv₀ hr.2⟩, rfl⟩
    have h2 : f ((Z s).run r) ∈ half := (tr_half _).1 h1
    have h3 := pt_vl hs hh hr1
    rcases (p1.up r hr1).lt_or_eq with h4 | h4
    · rw [← h3]; exact ⟨W r, h4, rfl⟩
    · exfalso
      have h5 : W r = ((W r).re : ℂ) := Complex.ext rfl (by rw [← h4]; simp)
      have h6 : (Z s).run r = realPt (W r).re := by rw [← h3]; show pt (W r) = _; rw [h5]; rfl
      by_cases h7 : (W r).re = 0
      · have h8 : W r = W 0 := by rw [h5, h7, p2]; simp
        exact (ht0.trans_le hr.1).ne' (p1.inj hr1 ⟨le_rfl, zero_lt_one⟩ h8)
      · rw [h6] at h2
        exact h.off s _ h7 (h6 ▸ run_mem _ hrI) (real_img h.geo h7 h2)
  have hh' : halfChord (s.select (Z .left) (Z .right)) := by rw [hZs]; exact hh
  have key := pin_free hO hB hc h.ord.1 h.ord.2.1 s hh' (hray hx) (hray hy) ht₀.1 htv hv1 (by rw [hZs]; exact hin) (by rw [hZs]; exact ex)
    (by rw [hZs]; exact ey)
  rw [hZs] at key
  rw [esc_uniq ha ha1 ht.1 hv.1 hv.2, ha2 _ ht' _ hv', hA3 _ _ ht₀.1 htv hv1]
  show S (W t₀) (W v₀) + br W t₀ (W v₀) = S (c.f (ρ * (x : ℂ))) (c.f (ρ * (y : ℂ))) + c.tn (ρ * (x : ℂ)) (ρ * (y : ℂ)) + _
  have wx : W t₀ = c.f (ρ * (x : ℂ)) := by show value ((Z s).run t₀) = _; rw [ex, Complex.ofReal_mul]; rfl
  have wy : W v₀ = c.f (ρ * (y : ℂ)) := by show value ((Z s).run v₀) = _; rw [ey, Complex.ofReal_mul]; rfl
  rw [← wx, ← wy, show br W t₀ (W v₀) = _ from key, Complex.ofReal_mul, Complex.ofReal_mul, add_assoc]

end IGBlueprint.Lib.N47_4Fin
