import MoT.S11ZA2B
import MoT.S11ZGB
import MoT.S04L4H

/-!
# 11.Za2, part D: the zoom is a Borel function; the zoom of a field which is equal to a good field near the root
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA2

open Anc
open MoT.Sk03 (EdgeGood)

variable {γ : ℝ} {s : Side} {h h' : HField}

/-! ## The scale and the zoom are Borel functions -/

theorem edgeLen_fin (γ : ℝ) (J : Set ℝ) (h : HField) {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) : edgeLen γ J h K < ⊤ := by
  unfold edgeLen
  split_ifs with H
  · exact H.choose_spec.2.1 K hK hKJ
  · simp

theorem siz {D : Set ℂ} {r : ℝ≥0∞} (hD : ∀ x : ℝ, ENNReal.ofReal |x| < r → (x : ℂ) ∈ D) (h : HField) : Siz (edgeLen γ (Jw D) h) s r := by
  refine ⟨fun a a' h0 hr hf => ?_⟩
  have hc : IsCompact ((fun x : ℝ => s.sign * x) ⁻¹' Icc a a') := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage (continuous_const_mul _))
      ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := a')).subset fun x hx => ?_)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, ← abs_sign s, abs_of_pos (h0.trans_le hx.1)]
    exact hx.2
  have hs : (fun x : ℝ => s.sign * x) ⁻¹' Icc a a' ⊆ Jw D := fun x hx => by
    have h1 : 0 < s.sign * x := h0.trans_le hx.1
    refine ⟨bk_ne (s := s) (a := a') ⟨h1, hx.2⟩, hD x ((ENNReal.ofReal_le_ofReal ?_).trans_lt hr)⟩
    exact bk_abs (s := s) ⟨h1, hx.2⟩
  refine (measure_mono fun x hx => ?_).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hf, edgeLen_fin γ _ h hc hs⟩))
  rcases le_total (s.sign * x) a with h1 | h1
  · exact Or.inl ⟨hx.1, h1⟩
  · exact Or.inr ⟨h1, hx.2⟩

theorem ofReal_exp_ne (x : ℝ) : ENNReal.ofReal (Real.exp x) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos x)).ne'

theorem measurable_edgeLen (γ : ℝ) {D : Set ℂ} (hD : IsOpen D) : Measurable fun h : HField => edgeLen γ (Jw D) h :=
  ((S03A2M.choice_borel γ).2 hWin _ (flat _ (open_Jw hD))).1

theorem siz_ball (r : ℝ) (h : HField) : Siz (edgeLen γ (Jw (Metric.ball 0 r)) h) s (ENNReal.ofReal r) :=
  siz (fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg x)).1 hx) h

theorem zoomScale_eq (γ : ℝ) (s : Side) (r b : ℝ) (h : HField) : zoomScale γ (.len s) r b h =
    scaleOf (fun a => edgeLen γ (Jw (Metric.ball 0 r)) h (bk s a)) (ENNReal.ofReal r) (ENNReal.ofReal (Real.exp (-(γ / 2) * b))) := by
  unfold zoomScale
  rw [show (Gauge.len s).size γ (Metric.ball 0 r) h = fun a => edgeLen γ (Jw (Metric.ball 0 r)) h (bk s a) from funext fun a => size_eq _ h a]
  rfl

/-- The scale of the zoom is never zero. -/
theorem zoomScale_pos (γ : ℝ) (s : Side) (r b : ℝ) (h : HField) : 0 < zoomScale γ (.len s) r b h := by
  rw [zoomScale_eq]; exact scaleOf_pos (ofReal_exp_ne _) ENNReal.ofReal_ne_top

theorem measurable_zoomScale (γ : ℝ) (s : Side) (r b : ℝ) : Measurable (zoomScale γ (.len s) r b) := by
  rw [show zoomScale γ (.len s) r b = _ from funext (zoomScale_eq γ s r b)]
  exact measurable_scaleOf (measurable_edgeLen γ Metric.isOpen_ball) (siz_ball r) (ofReal_exp_ne _) ENNReal.ofReal_ne_top

/-- The dilation written with the coordinate change of the lateral field. -/
theorem chg_dil (γ T : ℝ) (h : HField) : chg γ hWin (mulChart (Real.exp T)) h = shift (S04L4.dil hWin T h) (Q γ * T) := by
  have hc : Conf (mulChart (Real.exp T)) hWin hWin := S04L4.conf_dil .strip T
  rw [S03S2.chg_eq γ hc]
  unfold shift
  rw [S03S2.reg_congr (f := corr γ (mulChart (Real.exp T))) (g := fun _ => Q γ * T) fun z _ => ?_]
  · rfl
  · have : deriv (mulChart (Real.exp T)) z = Real.exp T := by
      show deriv (fun z : ℂ => ((Real.exp T : ℝ) : ℂ) * z) z = _
      simp
    unfold corr
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos T), Real.log_exp]

theorem measurable_shift2 (a b : ℝ) : Measurable fun q : ℝ × HField => shift (shift (S04L4.dil hWin q.1 q.2) (a * q.1)) b := by
  have h3 : Measurable (Function.uncurry (S04L4.dil hWin)) := S04L4.measurable_dil (v := 2) (G := latH) .strip
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun q : ℝ × HField => shift (shift (S04L4.dil hWin q.1 q.2) (a * q.1)) b φ) =
      fun q => Function.uncurry (S04L4.dil hWin) q φ + a * q.1 * (∫ z, φ z) + b * ∫ z, φ z := by
    funext q
    rw [S04L4.shift_apply, S04L4.shift_apply]; rfl
  rw [e]
  have h5 : Measurable fun q : ℝ × HField => Function.uncurry (S04L4.dil hWin) q φ := (Lib.N25_2.measurable_eval φ).comp h3
  exact (h5.add ((measurable_fst.const_mul a).mul_const _)).add_const _

theorem measurable_rescale (γ b : ℝ) {c : HField → ℝ} (hc : Measurable c) (h0 : ∀ h, 0 < c h) : Measurable fun h => rescale γ (c h) b h := by
  have e : (fun h => rescale γ (c h) b h) =
      (fun q : ℝ × HField => shift (shift (S04L4.dil hWin q.1 q.2) (Q γ * q.1)) b) ∘ fun h => (Real.log (c h), h) := by
    funext h
    show rescale γ (c h) b h = shift (shift (S04L4.dil hWin (Real.log (c h)) h) (Q γ * Real.log (c h))) b
    unfold rescale
    rw [← chg_dil, Real.exp_log (h0 h)]
  have h2 : Measurable fun h : HField => (Real.log (c h), h) := (Real.measurable_log.comp hc).prodMk measurable_id
  rw [e]
  exact (measurable_shift2 (Q γ) b).comp h2

/-- The zoom at a fixed radius and a fixed height is a Borel function of the field. -/
theorem measurable_zoom (γ : ℝ) (s : Side) (r b : ℝ) : Measurable (zoom γ (.len s) r b) :=
  measurable_rescale γ b (measurable_zoomScale γ s r b) (zoomScale_pos γ s r b)

theorem measurable_unit (γ : ℝ) (s : Side) : Measurable (unitChart γ (.len s)) := by
  have e : ∀ h : HField, scaleOf ((Gauge.len s).size γ univ h) ⊤ 1 = scaleOf (fun a => edgeLen γ (Jw univ) h (bk s a)) ⊤ 1 := fun h => by
    rw [show (Gauge.len s).size γ univ h = fun a => edgeLen γ (Jw univ) h (bk s a) from funext fun a => size_eq _ h a]
  refine measurable_rescale γ 0 ?_ fun h => ?_
  · rw [show (fun h : HField => scaleOf ((Gauge.len s).size γ univ h) ⊤ 1) = _ from funext e]
    exact measurable_scaleOf (measurable_edgeLen γ isOpen_univ) (siz fun _ _ => trivial) one_ne_zero ENNReal.one_ne_top
  · rw [e]; exact scaleOf_pos one_ne_zero ENNReal.one_ne_top

/-! ## The unit chart of a good field -/

theorem scaleOf_single {A : ℝ → ℝ≥0∞} {r m : ℝ≥0∞} {c : ℝ} (h0 : 0 < c) (hr : ENNReal.ofReal c < r)
    (h : ∀ a, 0 < a → ENNReal.ofReal a < r → (A a = m ↔ a = c)) : scaleOf A r m = c := by
  have e : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < r ∧ A a = m} = {c} := by
    ext a
    exact ⟨fun ha => (h a ha.1 ha.2.1).1 ha.2.2, fun ha => by rw [mem_singleton_iff.1 ha]; exact ⟨h0, hr, (h c h0 hr).2 rfl⟩⟩
  unfold scaleOf
  rw [e, ite_eq_left (singleton_nonempty c), csInf_singleton]

/-- A good field has every size exactly once. -/
theorem Good.level (H : Good γ h) (s : Side) {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤) :
    ∃ c, 0 < c ∧ len γ s h c = m ∧ ∀ a, 0 < a → (len γ s h a = m ↔ a = c) := by
  have G := H.grow s
  obtain ⟨a, ha, ha0⟩ := ((G.zero.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hm))).and self_mem_nhdsWithin).exists
  obtain ⟨a', ha', haa⟩ := ((G.top.eventually (lt_mem_nhds hm'.lt_top)).and (eventually_ge_atTop a)).exists
  have ha0 : 0 < a := ha0
  obtain ⟨c, hc, hcm⟩ := intermediate_value_Icc haa (G.cont.mono fun x hx => ha0.trans_le hx.1) ⟨ha.le, ha'.le⟩
  have hc0 : 0 < c := ha0.trans_le hc.1
  exact ⟨c, hc0, hcm, fun x hx => ⟨fun e => G.mono.injOn hx hc0 (e.trans hcm.symm), fun e => e ▸ hcm⟩⟩

theorem unit_eq {c : ℝ} (h0 : 0 < c) (hc : ∀ a, 0 < a → (len γ s h a = 1 ↔ a = c)) : unitChart γ (.len s) h = rescale γ c 0 h := by
  unfold unitChart
  rw [scaleOf_single h0 ENNReal.ofReal_lt_top fun a ha _ => by rw [size_univ]; exact hc a ha]

theorem chg_mul (γ : ℝ) {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (h : HField) :
    chg γ hWin (mulChart c) (chg γ hWin (mulChart q) h) = chg γ hWin (mulChart ((q * c : ℝ) : ℂ)) h := by
  rw [chg_comp γ (conf_mul_half hq) (conf_mul_half hc)]
  congr 1
  funext z
  show (q : ℂ) * (c * z) = ((q * c : ℝ) : ℂ) * z
  push_cast; ring

/-- The unit chart does not see a dilation. -/
theorem unit_dil (hγ : γ ∈ Ioo 0 2) (H : Good γ h) {q : ℝ} (hq : 0 < q) (s : Side) :
    unitChart γ (.len s) (chg γ hWin (mulChart q) h) = unitChart γ (.len s) h := by
  obtain ⟨c, h0, -, hc⟩ := H.level s one_ne_zero ENNReal.one_ne_top
  have h1 : 0 < q⁻¹ * c := mul_pos (inv_pos.2 hq) h0
  rw [unit_eq h0 hc, unit_eq h1 fun a ha => ?_]
  · unfold rescale
    rw [chg_mul γ hq h1, mul_inv_cancel_left₀ hq.ne']
  · rw [(good_dil hγ H.edge hq).2, hc _ (mul_pos hq ha), eq_inv_mul_iff_mul_eq₀ hq.ne']

theorem Good.shift (H : Good γ h) (b : ℝ) : Good γ (shift h b) := by
  refine ⟨good_add H.edge continuous_const, fun s => ?_⟩
  have G := H.grow s
  have hne := ofReal_exp_ne (γ / 2 * b)
  have hnt : ENNReal.ofReal (Real.exp (γ / 2 * b)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [show len γ s (IGBlueprint.shift h b) = fun a => ENNReal.ofReal (Real.exp (γ / 2 * b)) * len γ s h a from funext (len_shift H.edge b s)]
  refine ⟨fun x => ENNReal.mul_lt_top hnt.lt_top (G.fin x), (ENNReal.continuous_const_mul hnt).comp_continuousOn G.cont,
    fun x hx y hy hxy => (ENNReal.mul_lt_mul_iff_right hne hnt).2 (G.mono hx hy hxy), ?_, ?_⟩
  · have := ENNReal.Tendsto.const_mul G.zero (Or.inr hnt)
    rwa [mul_zero] at this
  · have := ENNReal.Tendsto.const_mul G.top (Or.inr hnt)
    rwa [ENNReal.mul_top hne] at this

/-! ## The zoom -/

theorem near_chg (he : near 1 h = near 1 h') {c R : ℝ} (hc : 0 < c) (hcR : R * c ≤ 1) :
    near R (chg γ hWin (mulChart c) h) = near R (chg γ hWin (mulChart c) h') := by
  have h1 : Conf (mulChart c) hWin hWin := conf_mul_half hc
  have h2 : Conf (mulChart c) (ballWin hWin R) (ballWin hWin 1) := by
    refine ⟨h1.diff.mono fun z hz => (mem_ballH.1 hz).2, h1.inj.mono fun z hz => (mem_ballH.1 hz).2, fun z hz => ?_⟩
    have hz := mem_ballH.1 hz
    refine mem_ballH.2 ⟨?_, h1.maps hz.2⟩
    show ‖(c : ℂ) * z‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    calc c * ‖z‖ < c * R := mul_lt_mul_of_pos_left hz.1 hc
      _ ≤ 1 := by rw [mul_comm]; exact hcR
  have hR := S11ZG.ballWin_le hWin R
  have h3 := S11ZG.ballWin_le hWin 1
  unfold near at he ⊢
  rw [S03S2.rest_chg γ h1 hR, S03S2.rest_chg γ h1 hR, ← S03S2.chg_rest γ h2 h3 h, he, S03S2.chg_rest γ h2 h3 h']

/-- **The zoom of a field which is good near the root**: it is the good field plus `b` in its unit chart, on radius `R`. -/
theorem zoom_near (H : Lm γ h) (H' : Good γ h') (he : near 1 h = near 1 h') {r R δ b : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδr : δ ≤ r)
    (hR : 0 < R) (hRδ : R * δ ≤ 1) (hm : ENNReal.ofReal (Real.exp (-(γ / 2) * b)) < len γ s h' δ) :
    zoomScale γ (.len s) r b h < δ ∧ near R (zoom γ (.len s) r b h) = near R (unitChart γ (.len s) (shift h' b)) := by
  have hE := ofReal_exp_ne (-(γ / 2) * b)
  obtain ⟨c, h0, hcm, hc⟩ := H'.level s hE ENNReal.ofReal_ne_top
  have hcδ : c < δ := by
    by_contra hn
    exact absurd hm (not_lt.2 (hcm ▸ len_mono γ s h' (not_lt.1 hn)))
  have hS : zoomScale γ (.len s) r b h = c := by
    refine scaleOf_single h0 ((ENNReal.ofReal_lt_ofReal_iff (hδ.trans_le hδr)).2 (hcδ.trans_le hδr)) fun a ha har => ?_
    have har := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).1 har
    rw [size_ball H har]
    rcases lt_or_ge a 1 with h1 | h1
    · rw [len_local H H'.edge.lim he h1]; exact hc a ha
    · refine ⟨fun e => ?_, fun e => absurd h1 (not_le.2 (e ▸ hcδ.trans hδ1))⟩
      have h2 := len_mono γ s h (hδ1.le.trans h1)
      rw [len_local H H'.edge.lim he hδ1] at h2
      exact absurd hm (not_lt.2 (h2.trans e.le))
  refine ⟨hS ▸ hcδ, ?_⟩
  have h1 : unitChart γ (.len s) (shift h' b) = rescale γ c 0 (shift h' b) := by
    refine unit_eq h0 fun a ha => ?_
    rw [len_shift H'.edge, ← hc a ha]
    have e1 : ENNReal.ofReal (Real.exp (γ / 2 * b)) * ENNReal.ofReal (Real.exp (-(γ / 2) * b)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    constructor
    · intro e; exact (ENNReal.mul_right_inj (ofReal_exp_ne (γ / 2 * b)) ENNReal.ofReal_ne_top).1 (e.trans e1.symm)
    · intro e; rw [e, e1]
  have h2 : rescale γ c 0 (shift h' b) = shift (chg γ hWin (mulChart c) h') b := by
    unfold rescale
    rw [show chg γ hWin (mulChart c) (shift h' b) = shift (chg γ hWin (mulChart c) h') b from
      S03S2.chg_add γ (conf_mul_half h0) h' continuousOn_const, ← neg_zero, S04L4.shift_zero]
  rw [h1, h2]
  unfold zoom rescale
  rw [hS]
  unfold shift
  rw [S11ZG.near_add, S11ZG.near_add, near_chg he h0 ((mul_le_mul_of_nonneg_left hcδ.le hR.le).trans hRδ)]

end MoT.S11ZA2
