import IGBlueprint.Lib.N9_4CutLocal
import Mathlib.Analysis.Complex.PhragmenLindelof

/-! The side derivative of a free chord is at least one (node 9.4, the clipped limit). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N9_4
open IGBlueprint QuantumZipper.CA

local notation "QH" => QuantumZipper.H
local notation "QHbar" => QuantumZipper.Hbar

/-- A self map of the upper half plane which is real on the boundary ray of sign `σ`
does not increase (for `σ = 1`) or decrease (for `σ = -1`) arguments. -/
theorem arg_compare {F : ℂ → ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hFc : ContinuousOn F QHbar) (hFd : DifferentiableOn ℂ F QH)
    (hFH : ∀ w ∈ QH, F w ∈ QH) (hFb : ∀ w ∈ QHbar, F w ∈ QHbar)
    (hF0 : ∀ w ∈ QHbar, w ≠ 0 → F w ≠ 0)
    (hray : ∀ u : ℝ, 0 < σ * u → (F u).im = 0 ∧ 0 < σ * (F u).re)
    {w : ℂ} (hw : w ∈ QH) : σ * (arg (F w) - arg w) ≤ 0 := by
  have hexpim : ∀ ζ : ℂ, (exp ζ).im = Real.exp ζ.re * Real.sin ζ.im := fun ζ => exp_im ζ
  have hbar : ∀ ζ : ℂ, ζ.im ∈ Icc 0 Real.pi → exp ζ ∈ QHbar := fun ζ hζ => by
    show 0 ≤ (exp ζ).im
    rw [hexpim]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hζ)
  have hopen : ∀ ζ : ℂ, ζ.im ∈ Ioo 0 Real.pi → exp ζ ∈ QH := fun ζ hζ => by
    show 0 < (exp ζ).im
    rw [hexpim]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hζ)
  have hQHo : IsOpen QH := isOpen_lt continuous_const continuous_im
  set φ : ℂ → ℂ := fun ζ => exp (-(σ : ℂ) * I * (log (F (exp ζ)) - ζ)) with hφ
  have hnorm : ∀ ζ : ℂ, ‖φ ζ‖ = Real.exp (σ * (arg (F (exp ζ)) - ζ.im)) := fun ζ => by
    rw [hφ]; simp only
    rw [norm_exp]
    congr 1
    simp [mul_re, mul_im, log_im, sub_re, sub_im]
  have hclos : closure (im ⁻¹' Ioo 0 Real.pi) = im ⁻¹' Icc 0 Real.pi := by
    rw [closure_preimage_im, closure_Ioo Real.pi_pos.ne]
  have hd : DiffContOnCl ℂ φ (im ⁻¹' Ioo 0 Real.pi) := by
    constructor
    · intro ζ hζ
      have h1 := hopen ζ hζ
      have h2 := hFH _ h1
      have hF1 : DifferentiableAt ℂ (fun ζ => F (exp ζ)) ζ :=
        (hFd.differentiableAt (hQHo.mem_nhds h1)).comp ζ differentiableAt_exp
      have h3 : F (exp ζ) ∈ slitPlane := Or.inr (ne_of_gt h2)
      have h4 := hF1.clog h3
      exact ((((h4.sub differentiableAt_id).const_mul (-(σ : ℂ) * I)).cexp)).differentiableWithinAt
    · rw [hclos]
      have h1 : ContinuousOn (fun ζ => F (exp ζ)) (im ⁻¹' Icc 0 Real.pi) :=
        hFc.comp continuous_exp.continuousOn fun ζ hζ => hbar ζ hζ
      have h2 : ContinuousOn (fun ζ => log (F (exp ζ))) (im ⁻¹' Icc 0 Real.pi) := by
        intro ζ hζ
        have hz := hbar ζ hζ
        have hne := hF0 _ hz (exp_ne_zero ζ)
        have hbarF := hFb _ hz
        have hlog : ContinuousWithinAt log {z : ℂ | 0 ≤ z.im} (F (exp ζ)) := by
          by_cases hs : F (exp ζ) ∈ slitPlane
          · exact (continuousAt_clog hs).continuousWithinAt
          · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
            have hre : (F (exp ζ)).re < 0 :=
              lt_of_le_of_ne hs.1 fun h => hne (Complex.ext h hs.2)
            exact continuousWithinAt_log_of_re_neg_of_im_zero hre hs.2
        exact ContinuousWithinAt.comp (f := fun ζ => F (exp ζ)) hlog (h1 ζ hζ) fun x hx => hFb _ (hbar x hx)
      exact continuous_exp.comp_continuousOn
        (continuousOn_const.mul (h2.sub continuousOn_id))
  have harg : ∀ z ∈ QHbar, 0 ≤ arg z ∧ arg z ≤ Real.pi := fun z hz =>
    ⟨arg_nonneg_iff.2 hz, arg_le_pi z⟩
  have hbound : ∀ ζ : ℂ, ζ.im ∈ Ioo 0 Real.pi → ‖φ ζ‖ ≤ Real.exp Real.pi := fun ζ hζ => by
    rw [hnorm, Real.exp_le_exp]
    have h1 := harg _ (hFb _ (hbar ζ (Ioo_subset_Icc_self hζ)))
    rcases hσ with h | h <;> subst h <;> linarith [hζ.1, hζ.2, h1.1, h1.2]
  have hedge : ∀ ζ : ℂ, ζ.im = 0 ∨ ζ.im = Real.pi → ‖φ ζ‖ ≤ 1 := by
    intro ζ hζ
    rw [hnorm, ← Real.exp_zero, Real.exp_le_exp]
    have hmem : ζ.im ∈ Icc 0 Real.pi := by
      rcases hζ with h | h <;> rw [h]
      · exact left_mem_Icc.2 Real.pi_pos.le
      · exact right_mem_Icc.2 Real.pi_pos.le
    have h1 := harg _ (hFb _ (hbar ζ hmem))
    have hre : exp ζ = ((Real.exp ζ.re * Real.cos ζ.im : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [exp_re, ofReal_re]
      · rw [exp_im, ofReal_im]
        rcases hζ with h | h <;> simp [h]
    have key : ∀ u : ℝ, exp ζ = u → 0 < σ * u → arg (F (exp ζ)) =
        if σ = 1 then 0 else Real.pi := by
      intro u hu hsu
      obtain ⟨him, hpos⟩ := hray u hsu
      have hFu : F (exp ζ) = ((F u).re : ℂ) := by
        rw [hu]; exact Complex.ext (by simp) (by simp [him])
      rw [hFu]
      rcases hσ with h | h
      · rw [if_pos h, arg_ofReal_of_nonneg (by rw [h] at hpos; linarith)]
      · rw [if_neg (by rw [h]; norm_num), arg_ofReal_of_neg (by rw [h] at hpos; linarith)]
    rcases hζ with h | h
    · rcases hσ with hs | hs
      · have h2 := key (Real.exp ζ.re) (by rw [hre, h, Real.cos_zero, mul_one])
          (by rw [hs, one_mul]; exact Real.exp_pos _)
        rw [if_pos hs] at h2
        rw [h2, h, sub_zero, mul_zero]
      · subst hs; rw [h]; linarith [h1.1]
    · rcases hσ with hs | hs
      · subst hs; rw [h]; linarith [h1.2]
      · have h2 := key (-Real.exp ζ.re) (by rw [hre, h, Real.cos_pi, mul_neg_one])
          (by rw [hs]; simp [Real.exp_pos])
        rw [if_neg (by rw [hs]; norm_num)] at h2
        rw [h2, h, sub_self, mul_zero]
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw
    have : (0 : ℝ) < (0 : ℂ).im := hw
    simp at this
  have hlogw : (log w).im ∈ Icc 0 Real.pi := by
    rw [log_im]; exact harg w (le_of_lt (show (0 : ℝ) < w.im from hw))
  have hPL : ‖φ (log w)‖ ≤ 1 := by
    refine PhragmenLindelof.horizontal_strip hd ?_ (fun z hz => hedge z (Or.inl hz))
      (fun z hz => hedge z (Or.inr hz)) hlogw.1 hlogw.2
    refine ⟨0, by rw [sub_zero, div_self Real.pi_pos.ne']; exact one_pos, 0, ?_⟩
    refine Asymptotics.IsBigO.of_bound (Real.exp Real.pi)
      (Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
    simpa using hbound z hz
  rw [hnorm, exp_log hw0, log_im, ← Real.exp_zero, Real.exp_le_exp] at hPL
  exact hPL

/-- **The side derivative of a free chord is at least one.** -/
theorem one_le_sideD {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hfree : Disjoint c.realTrace s.ray) (hdisj : Disjoint c.trace s.physicalRay)
    {x : ℝ} (hx : x ∈ s.ray) : 1 ≤ sideD c x := by
  obtain ⟨-, hq, hqs, -, -, hent, hext, hbase, -⟩ := N7_4.incident_side_of_free hs hc hfree
  have hD := N7_2Pocket.sideD_eq_single hs hc hdisj hx
  set q := incident c s.sign with hqdef
  set F := localCoord q.chart with hF
  have hcc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hi : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have hU := hq.2.2.2.2.1.1.1.1
  have h00 : q.chart (pt 0) = pt 0 := hent
  have hpole : q.chart pole = pole := hext
  have h0cl : pt (0 : ℂ) ∈ closure half :=
    pt_mem_closure_half.2 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
  have hQHbar : ∀ z : ℂ, z ∈ QH → z ∈ QHbar := fun z hz => le_of_lt (show (0:ℝ) < z.im from hz)
  have hQHo : IsOpen QH := isOpen_lt continuous_const continuous_im
  have hpcl : pole ∈ closure half := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun t => ?_
      simp
    have this : Tendsto (fun t : ℝ => pt (t * I)) atTop (𝓝 pole) :=
      OnePoint.tendsto_coe_infty.comp (by rwa [coclosedCompact_eq_cocompact])
    exact mem_closure_of_tendsto this (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact pt_half_iff.2 (show 0 < ((t : ℂ) * I).im by simpa using ht))
  have hne : ∀ z ∈ QHbar, q.chart (pt z) ≠ pole := by
    intro z hz h
    have := hi (pt_mem_closure_half.2 hz) hpcl (h.trans hpole.symm)
    exact OnePoint.coe_ne_infty _ this
  have hptF : ∀ z ∈ QHbar, q.chart (pt z) = pt (F z) := by
    intro z hz
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 (hne z hz)
    have : F z = a := by
      show value (q.chart (pt z)) = a
      rw [← ha]; rfl
    rw [this]; exact ha.symm
  have hccp : ContinuousOn (fun z : ℂ => q.chart (pt z)) QHbar :=
    hcc.comp OnePoint.continuous_coe.continuousOn fun z hz => pt_mem_closure_half.2 hz
  have hFc : ContinuousOn F QHbar := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (N4_5.continuousAt_value (hne z hz)) (hccp z hz)
  have hFdom : ∀ z ∈ QH, F z ∈ points q.dom := by
    intro z hz
    have hm : q.chart (pt z) ∈ onSphere q.dom := by
      rw [← N9_8.image_half hq]; exact ⟨pt z, pt_half_iff.2 hz, rfl⟩
    obtain ⟨w, hw, he⟩ := hm
    have : F z = w := by
      show value (q.chart (pt z)) = w
      rw [← he]; rfl
    exact this ▸ hw
  have hFH : ∀ w ∈ QH, F w ∈ QH := fun w hw => (N9_8.dom_subset hq (hFdom w hw)).1
  have hFb : ∀ w ∈ QHbar, F w ∈ QHbar := by
    intro w hw
    have hcl : w ∈ closure QH := by
      rw [show closure QH = QHbar from Complex.closure_setOfPred_lt_im 0]; exact hw
    have h1 := ((hFc w hw).mono hQHbar).mem_closure_image hcl
    have h2 : closure (F '' QH) ⊆ QHbar := by
      refine closure_minimal ?_ (isClosed_le continuous_const continuous_im)
      rintro _ ⟨v, hv, rfl⟩
      exact hQHbar _ (hFH v hv)
    exact h2 h1
  have hF0 : ∀ w ∈ QHbar, w ≠ 0 → F w ≠ 0 := by
    intro w hw hw0 h
    have h1 : q.chart (pt w) = q.chart (pt 0) := by rw [hptF w hw, h, h00]
    exact hw0 (OnePoint.coe_injective (hi (pt_mem_closure_half.2 hw) h0cl h1))
  have hFd : DifferentiableOn ℂ F QH := by
    intro w hw
    exact (hU.2.2.2.2 w (pt_half_iff.2 hw) (hne w (hQHbar w hw))).differentiableWithinAt
  obtain ⟨hat, -, hinv, -⟩ := N7_4.atReal_realInv_props hq hqs hbase hent hext
  have hFray : ∀ u ∈ s.ray, F u = (q.atReal u : ℂ) := by
    intro u hu
    show value (q.chart (pt u)) = _
    rw [show pt (u : ℂ) = realPt u from rfl, (hat u hu).2]; rfl
  have hray : ∀ u : ℝ, 0 < s.sign * u → (F u).im = 0 ∧ 0 < s.sign * (F u).re := by
    intro u hu
    rw [hFray u hu]
    exact ⟨ofReal_im _, by rw [ofReal_re]; exact (hat u hu).1⟩
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  -- the point on the boundary of the half plane
  set u := q.realInv x with hu
  have hus : u ∈ s.ray := (hinv x hx).1
  have hFu : F u = x := by rw [hFray u hus, (hinv x hx).2]
  have hRBC := N6_6.base_conformal hq (hqs.symm ▸ hus)
  set G := schwarzReflect F with hG
  have hu0 : (0 : ℝ) < |u| := abs_pos.2 (by
    intro h0
    have : 0 < s.sign * u := hus
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this)
  have hub : (u : ℂ) ∈ ball (u : ℂ) |u| := mem_ball_self hu0
  have hGd := hRBC.differentiableOn_schwarzReflect
  have hpos := hRBC.deriv_schwarzReflect_pos hub
  have hGF : ∀ z : ℂ, 0 ≤ z.im → G z = F z := fun z hz => by
    rw [hG]; unfold schwarzReflect; rw [if_pos hz]
  have hGat : HasDerivAt G (deriv G u) (u : ℂ) :=
    (hGd.differentiableAt (isOpen_ball.mem_nhds hub)).hasDerivAt
  set a : ℝ := (deriv G u).re with ha
  have ha0 : 0 < a := hpos.2
  have hderG : deriv G u = (a : ℂ) := Complex.ext rfl (by rw [ofReal_im]; exact hpos.1)
  have hGu : G u = x := by rw [hGF _ (by simp), hFu]
  -- derivative of the inverse coordinate
  have hxb : realPt x ∈ q.base := hbase ▸ ⟨x, hx, rfl⟩
  obtain ⟨d, hd, hder⟩ := N6_6.realInv_hasDerivAt hq hxb
  have hrayo : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have had : a * d = 1 := by
    have h1 : HasDerivAt (fun t : ℝ => (G t).re) a u := hGat.real_of_complex
    have h2 := h1.comp x hder
    have h3 : (fun y => (G (q.realInv y : ℂ)).re) =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [hrayo.mem_nhds hx] with y hy
      rw [hGF _ (by simp), hFray _ (hinv y hy).1, (hinv y hy).2, ofReal_re]
    exact h2.unique ((hasDerivAt_id x).congr_of_eventuallyEq h3)
  have hx0 : x ≠ 0 := by
    intro h0
    have : 0 < s.sign * x := hx
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hu0' : u ≠ 0 := abs_pos.1 hu0
  -- the vertical derivative of the argument difference
  set L : ℝ → ℂ := fun y => log ((s.sign : ℂ) * G (u + y * I)) - log ((s.sign : ℂ) * (u + y * I))
    with hL
  have hline : HasDerivAt (fun y : ℝ => (u : ℂ) + y * I) I 0 := by
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 0 := ofRealCLM.hasDerivAt
    simpa using (h1.mul_const I).const_add (u : ℂ)
  have hGline : HasDerivAt (fun y : ℝ => G (u + y * I)) ((a : ℂ) * I) 0 := by
    have h1 : HasDerivAt G (a : ℂ) ((u : ℂ) + (0 : ℝ) * I) := by
      simpa [hderG] using hGat
    exact h1.comp 0 hline
  have hsx : (s.sign : ℂ) * G (u + (0 : ℝ) * I) = ((s.sign * x : ℝ) : ℂ) := by
    simp [hGu]
  have hsu : (s.sign : ℂ) * (u + (0 : ℝ) * I) = ((s.sign * u : ℝ) : ℂ) := by simp
  have h1 : HasDerivAt (fun y : ℝ => log ((s.sign : ℂ) * G (u + y * I)))
      ((s.sign : ℂ) * ((a : ℂ) * I) / ((s.sign * x : ℝ) : ℂ)) 0 := by
    rw [← hsx]
    exact (hGline.const_mul (s.sign : ℂ)).clog_real
      (by rw [hsx]; exact ofReal_mem_slitPlane.2 hx)
  have h2 : HasDerivAt (fun y : ℝ => log ((s.sign : ℂ) * (u + y * I)))
      ((s.sign : ℂ) * I / ((s.sign * u : ℝ) : ℂ)) 0 := by
    rw [← hsu]
    exact (hline.const_mul (s.sign : ℂ)).clog_real
      (by rw [hsu]; exact ofReal_mem_slitPlane.2 hus)
  have hsgn0 : s.sign ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hIm : HasDerivAt (fun y => (L y).im) (a / x - 1 / u) 0 := by
    have h3 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.sub h2)
    have he : imCLM ((s.sign : ℂ) * ((a : ℂ) * I) / ((s.sign * x : ℝ) : ℂ)
        - (s.sign : ℂ) * I / ((s.sign * u : ℝ) : ℂ)) = a / x - 1 / u := by
      have hs' : (s.sign : ℂ) ≠ 0 := ofReal_ne_zero.2 hsgn0
      have e1 : (s.sign : ℂ) * ((a : ℂ) * I) / ((s.sign * x : ℝ) : ℂ)
          = ((a / x : ℝ) : ℂ) * I := by
        push_cast; rw [mul_div_mul_left _ _ hs']; ring
      have e2 : (s.sign : ℂ) * I / ((s.sign * u : ℝ) : ℂ) = ((1 / u : ℝ) : ℂ) * I := by
        push_cast; rw [mul_div_mul_left _ _ hs']; ring
      rw [e1, e2, ← sub_mul, ← ofReal_sub]
      simp
    rw [he] at h3
    exact h3
  have hL0 : (L 0).im = 0 := by
    rw [hL]; simp only [hsx, hsu, sub_im, log_im]
    rw [arg_ofReal_of_nonneg (le_of_lt hx), arg_ofReal_of_nonneg (le_of_lt hus), sub_zero]
  have hsign : ∀ᶠ y in 𝓝[>] (0:ℝ), s.sign * (L y).im ≤ 0 := by
    have hz : ∀ y : ℝ, 0 < y → (u : ℂ) + y * I ∈ QH := fun y hy => by
      show 0 < ((u : ℂ) + y * I).im
      simpa using hy
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hzH := hz y hy
    have hzim : ((u : ℂ) + y * I).im ≠ 0 := ne_of_gt (show 0 < ((u:ℂ) + y * I).im from hzH)
    have h4 := arg_compare hσ hFc hFd hFH hFb hF0 hray hzH
    have hGz : G (u + y * I) = F (u + y * I) := hGF _ (le_of_lt hzH)
    have hargs : ∀ z ∈ QH, arg ((s.sign : ℂ) * z) = arg z - (if s.sign = 1 then 0 else Real.pi) := by
      intro z hz'
      rcases hσ with h | h
      · rw [if_pos h, h]; simp
      · rw [if_neg (by rw [h]; norm_num), h]
        have : ((-1 : ℝ) : ℂ) * z = -z := by push_cast; ring
        rw [this, arg_neg_eq_arg_sub_pi_of_im_pos hz']
    have h5 : (L y).im = arg (F (u + y * I)) - arg (u + y * I) := by
      rw [hL]; simp only [sub_im, log_im, hGz]
      rw [hargs _ (hFH _ hzH), hargs _ hzH]; ring
    rw [h5]; exact h4
  have hder0 : s.sign * (a / x - 1 / u) ≤ 0 := by
    have h3 := (hIm.const_mul s.sign).tendsto_slope_zero_right
    refine le_of_tendsto h3 ?_
    filter_upwards [hsign, self_mem_nhdsWithin] with y hy hy0
    simp only [zero_add, hL0, mul_zero, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt hy0)) hy
  have hsx0 : 0 < s.sign * x := hx
  have hsu0 : 0 < s.sign * u := hus
  have hsq : s.sign * s.sign = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hkey : s.sign * a * u ≤ s.sign * x := by
    have h3 : s.sign * (a / x - 1 / u) * ((s.sign * x) * (s.sign * u)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hder0 (mul_pos hsx0 hsu0).le
    have h4 : s.sign * (a / x - 1 / u) * ((s.sign * x) * (s.sign * u))
        = (s.sign * s.sign) * (s.sign * a * u - s.sign * x) := by
      field_simp
    rw [h4, hsq, one_mul] at h3
    linarith
  have hratio : x * d / u = (s.sign * x) / (s.sign * a * u) := by
    have hd' : d = a⁻¹ := eq_inv_of_mul_eq_one_right had
    rw [hd']; field_simp
  rw [hD, hder.deriv, ← hu, hratio, abs_of_pos (div_pos hsx0 (by
    rw [mul_right_comm]; exact mul_pos hsu0 ha0)), one_le_div (by
    rw [mul_right_comm]; exact mul_pos hsu0 ha0)]
  exact hkey

/-- The inverse coordinate ratio of a free chord is at most the ratio of the positions. -/
theorem sideRatio_le_div {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hfree : Disjoint c.realTrace s.ray) (hdisj : Disjoint c.trace s.physicalRay)
    {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (hxy : |x| < |y|) :
    sideRatio c x y ≤ |x| / |y| := by
  rw [N7_2Pocket.sideRatio_eq_single hs hc hdisj hx hy]
  set g := (incident c s.sign).realInv with hg
  obtain ⟨hHpos, -, hderiv⟩ := N7_2Pocket.full_ray_realInv_props hs hc hdisj
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have hsq : s.sign * s.sign = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hxt : ∀ z : ℝ, s.sign * (s.sign * z) = z := fun z => by rw [← mul_assoc, hsq, one_mul]
  have htx : 0 < s.sign * x := hx
  have hty : 0 < s.sign * y := hy
  have hsabs : |s.sign| = 1 := by rcases hσ with h | h <;> rw [h] <;> simp
  have habs : ∀ z : ℝ, 0 < s.sign * z → |z| = s.sign * z := fun z hz => by
    rw [← abs_of_pos hz, abs_mul, hsabs, one_mul]
  have hlt : s.sign * x < s.sign * y := by rw [← habs x htx, ← habs y hty]; exact hxy
  -- `log (H t / t)` is nondecreasing
  set H : ℝ → ℝ := fun t => s.sign * g (s.sign * t) with hH
  have hHp : ∀ t, 0 < t → 0 < H t := fun t ht => hHpos t ht
  have hHd : ∀ t, 0 < t → ∃ d, HasDerivAt H d t ∧ H t ≤ d * t := by
    intro t ht
    have hty' : s.sign * t ∈ s.ray := by
      show 0 < s.sign * (s.sign * t)
      rw [hxt]; exact ht
    obtain ⟨d, hd, hqd⟩ := hderiv t ht
    have h1 : HasDerivAt (fun t => s.sign * t) s.sign t := by
      simpa using (hasDerivAt_id t).const_mul s.sign
    have h2 : HasDerivAt H (s.sign * (d * s.sign)) t := (hqd.comp t h1).const_mul s.sign
    have h3 : s.sign * (d * s.sign) = d := by
      rw [mul_comm d, hxt]
    rw [h3] at h2
    refine ⟨d, h2, ?_⟩
    have h4 := one_le_sideD hs hc hfree hdisj hty'
    rw [N7_2Pocket.sideD_eq_single hs hc hdisj hty'] at h4
    rw [hqd.deriv, ← hg] at h4
    have h5 : g (s.sign * t) = s.sign * H t := by simp only [hH]; rw [hxt]
    have hHt := hHp t ht
    have hd0 : 0 < d := hd
    have h6 : |s.sign * t * d / g (s.sign * t)| = t * d / H t := by
      rw [h5, abs_div, abs_mul, abs_mul, abs_mul, hsabs, one_mul, one_mul,
        abs_of_pos ht, abs_of_pos hd0, abs_of_pos hHt]
    rw [h6, one_le_div hHt] at h4
    linarith [mul_comm t d]
  have hmono : MonotoneOn (fun t => H t / t) (Ioi 0) := by
    have hD : ∀ t, 0 < t → ∃ e, HasDerivAt (fun t => H t / t) e t ∧ 0 ≤ e := by
      intro t ht
      obtain ⟨d, hd, hle⟩ := hHd t ht
      refine ⟨_, hd.div (hasDerivAt_id t) ht.ne', div_nonneg ?_ (sq_nonneg _)⟩
      simp only [id_eq, mul_one]
      linarith
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · intro t ht
      obtain ⟨e, he, -⟩ := hD t ht
      exact he.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      obtain ⟨e, he, -⟩ := hD t ht
      exact he.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      obtain ⟨e, he, he0⟩ := hD t ht
      rw [he.deriv]; exact he0
  have h1 := hmono (mem_Ioi.2 htx) (mem_Ioi.2 hty) hlt.le
  have hHx := hHp _ htx
  have hHy := hHp _ hty
  have hrat : |g x / g y| = H (s.sign * x) / H (s.sign * y) := by
    have heq : H (s.sign * x) / H (s.sign * y) = g x / g y := by
      simp only [hH, hxt]
      rw [mul_div_mul_left _ _ (N6_6Pocket.sign_ne_zero s)]
    rw [← heq, abs_of_pos (div_pos hHx hHy)]
  rw [hrat, habs x htx, habs y hty, div_le_div_iff₀ hHy hty]
  simp only at h1
  rw [div_le_div_iff₀ htx hty] at h1
  linarith

end IGBlueprint.Lib.N9_4
