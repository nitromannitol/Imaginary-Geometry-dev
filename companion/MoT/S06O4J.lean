import MoT.S06O4I
import MoT.S06O4G

/-!
# 6.O4, part J: the two frames satisfy the assumptions of part G; the cross term
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open Anc6 (Frame.ker Frame.win Frame.model Frame.mean FreeEnd rightStrip mixKer)
open S03F1 (potT Ker pair)
open S06O2 (LogB MeanOK pt2 dep dep_pos dep_le_one pk pk_eq)
open Lib.N21_2Fin (IsPush exists_push)

variable {D : Anc6.Frame} {F : ℂ → ℂ} {U V : ℂ}

theorem st {z : ℂ} : z ∈ points quantumStrip ↔ z ∈ stripArea := by rw [S06O2.points_strip]

/-! ## Bounds at the cut -/

theorem EdgeOK.congrOn {u v : ℂ → ℝ} (hu : EdgeOK u) (h : ∀ z ∈ stripArea, 0 ≤ z.re → v z = u z) : EdgeOK v := by
  refine ⟨hu.cont.congr fun z hz => h z hz.1 hz.2, ?_⟩
  obtain ⟨C, δ, hδ, hb⟩ := hu.bdd
  exact ⟨C, δ, hδ, fun t ht y hy => by rw [h _ (S06O2.pt2_strip hy) ht.1]; exact hb t ht y hy⟩

/-- Logarithmic size near the cut. -/
def LogE (u : ℂ → ℝ) : Prop := ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Icc 0 δ, ∀ y ∈ Ioo 0 π,
  |u (pt2 t y)| ≤ c * (1 + |t| + |Real.log (dep y)|)

theorem LogE.add {u v : ℂ → ℝ} (hu : LogE u) (hv : LogE v) : LogE fun z => u z + v z := by
  obtain ⟨c, δ, h1, h2, h3, h4⟩ := hu
  obtain ⟨c', δ', h1', h2', h3', h4'⟩ := hv
  refine ⟨c + c', min δ δ', by positivity, lt_min h2 h2', (min_le_left _ _).trans h3, fun t ht y hy => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (h4 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ y hy) (h4' t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ y hy)

theorem LogB.logE {u : ℂ → ℝ} (hu : LogB u) : LogE u := by
  obtain ⟨-, c, hc, h⟩ := hu
  exact ⟨c, 1, hc, one_pos, le_rfl, fun t _ y hy => h t y hy⟩

theorem LogE.edge {u : ℂ → ℝ} (hu : LogE u) (hc : ContinuousOn u {z | z ∈ stripArea ∧ 0 ≤ z.re}) : EdgeOK u := by
  obtain ⟨c, δ, h1, h2, h3, h4⟩ := hu
  refine ⟨hc, 4 * c, δ, h2, fun t ht y hy => (h4 t ht y hy).trans ?_⟩
  have hd := dep_pos hy
  rw [abs_of_nonpos (Real.log_nonpos hd.le (dep_le_one y)), abs_of_nonneg ht.1, Real.rpow_def_of_pos hd]
  have e : Real.log (dep y) * -(1 / 4) = -Real.log (dep y) / 4 := by ring
  rw [e]
  have h5 := Real.add_one_le_exp (-Real.log (dep y) / 4)
  have h6 := ht.2
  calc c * (1 + t + -Real.log (dep y)) ≤ c * (4 * Real.exp (-Real.log (dep y) / 4)) :=
        mul_le_mul_of_nonneg_left (by linarith) h1
    _ = _ := by ring

/-! ## The chart -/

theorem ker_ca {ζ w : ℂ} (h1 : ζ ∈ points D.win) (h2 : w ∈ points D.win) (h : ζ ≠ w) :
    ContinuousAt (fun r : ℂ × ℂ => D.ker r.1 r.2) (ζ, w) := by
  simp only [ker_eq]
  exact (((continuous_fst.sub continuous_snd).norm.continuousAt.log (norm_ne_zero_iff.2 (sub_ne_zero.2 h))).neg).sub
    ((sec_cont D).norm.continuousAt.log (norm_ne_zero_iff.2 (sec_ne D h1 h2)))

theorem sep_pt (h : Conf F quantumStrip D.win) {w : ℂ} (hw : w ∈ stripArea) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ stripArea, c * min 1 ‖z - w‖ ≤ ‖F z - F w‖ := by
  have hd : DifferentiableOn ℂ F stripArea := by have := h.diff; rwa [S06O2.points_strip] at this
  have hi : InjOn F stripArea := by have := h.inj; rwa [S06O2.points_strip] at this
  obtain ⟨k, hD⟩ := S06O1.distortion_strip hd hi (comp_ne h)
  have h1 : 0 < S06O1.depth w := dep_pos (y := w.im) hw
  refine ⟨_, mul_pos (Real.exp_pos (-(k * S06O1.size w))) (Real.rpow_pos_of_pos h1 k), fun z hz => ?_⟩
  rw [norm_sub_rev z, norm_sub_rev (F z)]
  exact hD.sep w hw z hz

theorem ker_logE (h : Conf F quantumStrip D.win) {w : ℂ} (hw : w ∈ points D.win) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hs : ∀ z ∈ stripArea, 0 ≤ z.re → z.re ≤ δ → r ≤ ‖F z - w‖) : LogE fun z => D.ker (F z) w := by
  obtain ⟨C, hC, h1⟩ := ker_bd D (isCompact_singleton (x := w)) (singleton_subset_iff.2 hw) hr
  obtain ⟨k, hk, h2⟩ := grow h
  refine ⟨C * k, δ, by positivity, hδ, hδ1, fun t ht y hy => ?_⟩
  refine (h1 w rfl _ (h.maps (S06O2.pt2_mem hy)) (hs _ (S06O2.pt2_strip hy) ht.1 ht.2)).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h2 t y hy) hC

theorem ker_cont (h : Conf F quantumStrip D.win) {w : ℂ} (hw : w ∈ points D.win) {z : ℂ} (hz : z ∈ stripArea) (hne : F z ≠ w) :
    ContinuousAt (fun z => D.ker (F z) w) z := by
  have h1 : ContinuousAt F z := (h.diff.differentiableAt (quantumStrip.isOpen.mem_nhds (st.2 hz))).continuousAt
  exact Tendsto.comp (g := fun r : ℂ × ℂ => D.ker r.1 r.2) (f := fun z => (F z, w))
    (ker_ca (h.maps (st.2 hz)) hw hne).tendsto (h1.tendsto.prodMk_nhds tendsto_const_nhds)

theorem adj_ok (h : FreeEnd D F U V) : LogB fun z => adj D (F z) := by
  cases D with
  | half => exact S06O2.logB_const 0
  | disk =>
    have h1 : (0 : ℂ) ∉ F '' stripArea := by have := h.zero rfl; rwa [S06O2.points_strip] at this
    refine cast (congrArg LogB (funext fun z => ?_)) (S06O2.logB_log h.conf (comp_ne h.conf) h1)
    simp [adj]

theorem mean_ok (h : FreeEnd D F U V) (γ r : ℝ) : LogB fun z => D.mean γ r U V (F z) + corr γ F z := by
  have hC := comp_ne h.conf
  have hf : ∀ p ∈ frontier (points D.win), p ∉ F '' stripArea := by
    rintro p hp ⟨z, hz, rfl⟩
    have h1 := h.conf.maps (st.2 hz)
    have hop : IsOpen (points D.win) := D.win.isOpen
    exact Set.disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hop) hp h1
  have h1 := (S06O2.logB_log h.conf hC (hf U h.tip)).mul (2 / γ)
  have h2 := (S06O2.logB_log h.conf hC (hf V h.force)).mul (-(r / γ))
  have h4 := S06O2.logB_corr h.conf hC γ
  cases D with
  | half =>
    refine cast (congrArg LogB (funext fun z => ?_)) ((h1.add h2).add h4)
    simp only [Frame.mean]; ring
  | disk =>
    refine cast (congrArg LogB (funext fun z => ?_)) (((h1.add h2).add ((adj_ok h).mul (-(Q γ - (r - 2) / (2 * γ))))).add h4)
    simp only [Frame.mean, adj]; ring

/-- Bounds for the mixed kernel near the cut. -/
theorem mix_logE {w : ℂ} (hw : 0 < w.re) : LogE fun z => -mixKer z w := by
  set q := Real.exp (-(w.re / 2)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := exp_neg_lt (by linarith)
  have hv : ‖Complex.exp (-w)‖ = q * q := by
    rw [Complex.norm_exp, hq, ← Real.exp_add, Complex.neg_re]; congr 1; ring
  have hqq : q * q < q := by nlinarith
  set r := min (1 - q) (q - q * q)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hl : ∀ x : ℝ, r ≤ x → x ≤ 2 → |Real.log x| ≤ |Real.log r| + Real.log 2 := fun x h1 h2 => by
    have h3 := Real.log_le_log hr h1
    have h4 := Real.log_le_log (hr.trans_le h1) h2
    have h5 := Real.log_nonneg one_le_two
    have h6 := neg_abs_le (Real.log r)
    have h7 := abs_nonneg (Real.log r)
    rw [abs_le]; constructor <;> linarith
  set A := |Real.log r| + Real.log 2
  have hA : 0 ≤ A := by have := Real.log_nonneg one_le_two; positivity
  refine ⟨4 * A, min 1 (w.re / 2), by positivity, lt_min one_pos (by linarith), min_le_left _ _, fun t ht y hy => ?_⟩
  set u := Complex.exp (-pt2 t y)
  set v := Complex.exp (-w)
  have hu : ‖u‖ = Real.exp (-t) := by rw [Complex.norm_exp]; rfl
  have hu1 : ‖u‖ ≤ 1 := by rw [hu, Real.exp_le_one_iff]; linarith [ht.1]
  have hu2 : q ≤ ‖u‖ := by rw [hu, hq]; exact Real.exp_le_exp.2 (by linarith [ht.2.trans (min_le_right _ _)])
  have hvq : ‖v‖ = q * q := hv
  have h1 : ∀ v' : ℂ, ‖v'‖ = q * q → r ≤ ‖1 - u * v'‖ ∧ ‖1 - u * v'‖ ≤ 2 ∧ r ≤ ‖u - v'‖ ∧ ‖u - v'‖ ≤ 2 := fun v' h => by
    have a1 := norm_sub_norm_le (1 : ℂ) (u * v')
    have a2 := norm_sub_le (1 : ℂ) (u * v')
    have a3 := norm_sub_norm_le u v'
    have a4 := norm_sub_le u v'
    have a5 : ‖u * v'‖ ≤ q * q := by rw [norm_mul, h]; exact mul_le_of_le_one_left (by positivity) hu1
    rw [norm_one] at a1 a2
    have b1 : r ≤ 1 - q := min_le_left _ _
    have b2 : r ≤ q - q * q := min_le_right _ _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨a1, a2, a3, a4⟩ := h1 v hvq
  obtain ⟨b1, b2, b3, b4⟩ := h1 (star v) (by rw [norm_star]; exact hvq)
  have e : |-mixKer (pt2 t y) w| ≤ 4 * A := by
    rw [abs_neg]
    show |Real.log ‖1 - u * star v‖ + Real.log ‖1 - u * v‖ - Real.log ‖u - v‖ - Real.log ‖u - star v‖| ≤ _
    have c1 := abs_le.1 (hl _ b1 b2)
    have c2 := abs_le.1 (hl _ a1 a2)
    have c3 := abs_le.1 (hl _ a3 a4)
    have c4 := abs_le.1 (hl _ b3 b4)
    rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]
  refine e.trans (le_mul_of_one_le_right (by positivity) ?_)
  linarith [abs_nonneg t, abs_nonneg (Real.log (dep y))]

theorem mix_ca {z w : ℂ} (hz : z ∈ stripArea) (hz0 : 0 ≤ z.re) (hw : w ∈ points rightStrip) (hne : z ≠ w) :
    ContinuousAt (fun z => mixKer z w) z := by
  have hw' := right_iff.1 hw
  have hu : ‖Complex.exp (-z)‖ ≤ 1 := by rw [Complex.norm_exp, Real.exp_le_one_iff]; simpa using hz0
  have hv : ‖Complex.exp (-w)‖ < 1 := by rw [Complex.norm_exp, Real.exp_lt_one_iff]; simpa using hw'.2
  have h1 : ∀ v : ℂ, ‖v‖ < 1 → 1 - Complex.exp (-z) * v ≠ 0 := fun v h e => by
    have h2 : ‖Complex.exp (-z) * v‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg v, norm_nonneg (Complex.exp (-z))]
    rw [← sub_eq_zero.1 e, norm_one] at h2; exact lt_irrefl _ h2
  have him : (Complex.exp (-z)).im < 0 := by
    rw [Complex.exp_im, Complex.neg_im, Real.sin_neg]
    have := mul_pos (Real.exp_pos (-z).re) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
    linarith
  have h3 : Complex.exp (-z) - Complex.exp (-w) ≠ 0 := fun e => by
    refine hne ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (sub_eq_zero.1 e)
    have hre : z.re = w.re := by have := congrArg Complex.re hn; simpa using this
    have himm : -z.im = -w.im + n * (2 * π) := by have := congrArg Complex.im hn; simpa using this
    have h4 : (n : ℝ) = 0 := by
      have hp := Real.pi_pos
      have h5 : (n : ℝ) < 1 := by by_contra h; nlinarith [hz.1, hz.2, hw'.1.1, hw'.1.2, not_lt.1 h]
      have h6 : (-1 : ℝ) < n := by by_contra h; nlinarith [hz.1, hz.2, hw'.1.1, hw'.1.2, not_lt.1 h]
      have h5' : n < 1 := by exact_mod_cast h5
      have h6' : -1 < n := by exact_mod_cast h6
      have : n = 0 := by omega
      simp [this]
    rw [h4] at himm
    exact Complex.ext hre (by linarith)
  have h4 : Complex.exp (-z) - star (Complex.exp (-w)) ≠ 0 := fun e => by
    have h5 := congrArg Complex.im e
    have h6 := exp_im hw
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h5
    linarith
  have c : Continuous fun z : ℂ => Complex.exp (-z) := by fun_prop
  have l : ∀ {f : ℂ → ℂ}, Continuous f → f z ≠ 0 → ContinuousAt (fun z => Real.log ‖f z‖) z := fun hf h0 =>
    hf.norm.continuousAt.log (norm_ne_zero_iff.2 h0)
  exact (((l (f := fun z => 1 - Complex.exp (-z) * star (Complex.exp (-w))) (by fun_prop) (h1 _ (by rwa [norm_star]))).add
    (l (f := fun z => 1 - Complex.exp (-z) * Complex.exp (-w)) (by fun_prop) (h1 _ hv))).sub
    (l (f := fun z => Complex.exp (-z) - Complex.exp (-w)) (by fun_prop) h3)).sub
    (l (f := fun z => Complex.exp (-z) - star (Complex.exp (-w))) (by fun_prop) h4)

/-- **Both frames satisfy the assumptions of part G.** -/
theorem cutKer (h : FreeEnd D F U V) : CutKer (pk F D.ker) fun z => adj D (F z) := by
  have hF := h.conf
  have hA := adj_ok h
  have hAc : ContinuousOn (fun z => adj D (F z)) {z | z ∈ stripArea ∧ 0 ≤ z.re} := hA.1.mono fun z hz => st.2 hz.1
  have hin : ∀ {z w : ℂ}, z ∈ stripArea → w ∈ stripArea → z ≠ w → F z ≠ F w := fun hz hw hne e =>
    hne (hF.inj (st.2 hz) (st.2 hw) e)
  refine ⟨fun z w => ?_, S06O2.rough_pk D.model hF (comp_ne hF), fun z hz w hw hne => ?_, hA, fun w hw h0 => ?_, fun w hw => ?_⟩
  · unfold S06O2.pk
    by_cases h1 : (z, w) ∈ stripArea ×ˢ stripArea
    · rw [indicator_of_mem h1, indicator_of_mem (show (w, z) ∈ stripArea ×ˢ stripArea from ⟨h1.2, h1.1⟩)]
      exact D.model.ker.symm _ _
    · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 : (w, z) ∈ stripArea ×ˢ stripArea => h1 ⟨h2.2, h2.1⟩]
  · have hz' := st.1 hz
    have hw' := st.1 hw
    have h1 : ContinuousAt (fun r : ℂ × ℂ => D.ker (F r.1) (F r.2)) (z, w) := by
      have c1 : ContinuousAt F z := (hF.diff.differentiableAt (quantumStrip.isOpen.mem_nhds hz)).continuousAt
      have c2 : ContinuousAt F w := (hF.diff.differentiableAt (quantumStrip.isOpen.mem_nhds hw)).continuousAt
      exact Tendsto.comp (g := fun r : ℂ × ℂ => D.ker r.1 r.2) (f := fun r : ℂ × ℂ => (F r.1, F r.2))
        (ker_ca (hF.maps hz) (hF.maps hw) (hin hz' hw' hne)).tendsto
        ((c1.tendsto.comp (continuous_fst.tendsto (z, w))).prodMk_nhds (c2.tendsto.comp (continuous_snd.tendsto (z, w))))
    refine h1.congr ?_
    have h2 : stripArea ×ˢ stripArea ∈ 𝓝 (z, w) :=
      prod_mem_nhds (S06O1.isOpen_strip.mem_nhds hz') (S06O1.isOpen_strip.mem_nhds hw')
    filter_upwards [h2] with r hr
    exact (pk_eq hr.1 hr.2).symm
  · have hw' := st.1 hw
    have hn : ∀ z : ℂ, 0 ≤ z.re → z ≠ w := fun z hz e => by rw [e] at hz; linarith
    have e : ∀ z ∈ stripArea, 0 ≤ z.re → pk F D.ker z w + adj D (F z) = D.ker (F z) (F w) + adj D (F z) := fun z hz _ => by
      rw [pk_eq hz hw']
    have h1 : F w ∉ F '' points rightStrip := by
      rintro ⟨z, hz, e⟩
      exact hin (right_iff.1 hz).1 hw' (hn z (right_iff.1 hz).2.le) e
    refine ⟨(frame_ker h (hF.maps hw) h1).congr fun z hz => e z (right_iff.1 hz).1 (right_iff.1 hz).2.le, ?_⟩
    obtain ⟨c, hc, h2⟩ := sep_pt hF hw'
    have h3 : LogE fun z => D.ker (F z) (F w) :=
      ker_logE hF (hF.maps hw) (r := c * min 1 (-w.re)) (mul_pos hc (lt_min one_pos (by linarith))) one_pos le_rfl
        fun z hz h0' _ => (mul_le_mul_of_nonneg_left (min_le_min_left _ (by
          have := Complex.abs_re_le_norm (z - w)
          rw [Complex.sub_re] at this
          exact (by linarith : -w.re ≤ z.re - w.re).trans ((le_abs_self _).trans this))) hc.le).trans (h2 z hz)
    refine ((h3.add (LogB.logE hA)).edge ?_).congrOn e
    exact ContinuousOn.add (fun z hz => (ker_cont hF (hF.maps hw) hz.1 (hin hz.1 hw' (hn z hz.2))).continuousWithinAt) hAc
  · obtain ⟨c, hr⟩ := frame_mix h hw
    have hw0 := (right_iff.1 hw).2
    have hwS := right_strip hw
    have hw' := st.1 hwS
    refine ⟨c, hr.congr fun z hz => ?_, ?_⟩
    · by_cases hzw : z = w
      · simp [hzw]
      · rw [Function.update_of_ne hzw, Function.update_of_ne hzw, pk_eq (right_iff.1 hz).1 hw']
    obtain ⟨c', hc', h2⟩ := sep_pt hF hw'
    have hδ : 0 < min 1 (w.re / 2) := lt_min one_pos (by linarith)
    have h3 : LogE fun z => D.ker (F z) (F w) :=
      ker_logE hF (hF.maps hwS) (r := c' * min 1 (w.re / 2)) (mul_pos hc' hδ) hδ (min_le_left _ _)
        fun z hz h0' h1' => (mul_le_mul_of_nonneg_left (min_le_min_left _ (by
          have := Complex.abs_re_le_norm (z - w)
          rw [Complex.sub_re, abs_sub_comm] at this
          have h4 := h1'.trans (min_le_right _ _)
          exact (by linarith : w.re / 2 ≤ w.re - z.re).trans ((le_abs_self _).trans this))) hc'.le).trans (h2 z hz)
    obtain ⟨C, δ, hC, hδ0, hδ1, h4⟩ := (h3.add (LogB.logE hA)).add (mix_logE hw0)
    have h5 : LogE (Function.update (fun z => pk F D.ker z w + adj D (F z) - mixKer z w) w c) := by
      refine ⟨C, min δ (w.re / 2), hC, lt_min hδ0 (by linarith), (min_le_left _ _).trans hδ1, fun t ht y hy => ?_⟩
      have hne : pt2 t y ≠ w := fun e => by
        have h6 : t = w.re := congrArg Complex.re e
        linarith [ht.2.trans (min_le_right _ _)]
      rw [Function.update_of_ne hne, pk_eq (S06O2.pt2_strip hy) hw']
      exact h4 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ y hy
    refine h5.edge fun z hz => ?_
    by_cases hzw : z = w
    · subst hzw
      have h6 := (hr.cont).continuousAt (rightStrip.isOpen.mem_nhds hw)
      refine ContinuousAt.continuousWithinAt (h6.congr ?_)
      filter_upwards [S06O1.isOpen_strip.mem_nhds hw'] with x hx
      by_cases hxz : x = z
      · simp [hxz]
      · rw [Function.update_of_ne hxz, Function.update_of_ne hxz, pk_eq hx hw']
    · have h6 : ContinuousAt (fun z => D.ker (F z) (F w) + adj D (F z) - mixKer z w) z :=
        ((ker_cont hF (hF.maps hwS) hz.1 (hin hz.1 hw' hzw)).add
          (hA.1.continuousAt (quantumStrip.isOpen.mem_nhds (st.2 hz.1)))).sub (mix_ca hz.1 hz.2 hw hzw)
      refine ContinuousAt.continuousWithinAt (h6.congr ?_)
      filter_upwards [S06O1.isOpen_strip.mem_nhds hz.1, isOpen_compl_singleton.mem_nhds hzw] with x hx hxw
      rw [Function.update_of_ne hxw, pk_eq hx hw']

end MoT.S06O4
