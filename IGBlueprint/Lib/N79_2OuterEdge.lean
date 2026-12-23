import IGBlueprint.Lib.N27_3_Flat
import IGBlueprint.Lib.N62_4WindowReflection
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl

/-! The boundary angle on the right edge of a strip.

`g` maps the strip `0 < re w < m` holomorphically into the unit disk without zeros,
has period `2πi`, and has a limit on the unit circle at every point of the edge
`re w = m`. Then the argument of `g`, continued from the value `0` at `m`, has a
limit at every edge point, which is a continuous strictly increasing function of the
height (Schwarz reflection). This is the fact behind `AnnularCut.edgeAngle`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N79_2

def strip (m : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 m}

theorem isOpen_strip (m : ℝ) : IsOpen (strip m) := isOpen_Ioo.preimage continuous_re

theorem convex_strip (m : ℝ) : Convex ℝ (strip m) :=
  (convex_Ioo 0 m).linear_preimage reLm

theorem neBot_edge {m : ℝ} (hm : 0 < m) (y : ℝ) : (𝓝[strip m] ((m : ℂ) + y * I)).NeBot := by
  have h : Tendsto (fun x : ℝ => (x : ℂ) + y * I) (𝓝[<] m) (𝓝[strip m] ((m : ℂ) + y * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_ofReal.add continuous_const).tendsto m).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hm] with x hx
      simpa [strip] using hx
  exact h.neBot

/-- A logarithm of `g` on the strip which vanishes at the edge point `m`. -/
theorem exists_strip_lift {m : ℝ} (hm : 0 < m) {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (strip m))
    (h0 : ∀ w ∈ strip m, g w ≠ 0) (h1 : Tendsto g (𝓝[strip m] (m : ℂ)) (𝓝 1)) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (strip m) ∧ (∀ w ∈ strip m, exp (L w) = g w) ∧
      Tendsto L (𝓝[strip m] (m : ℂ)) (𝓝 0) := by
  classical
  have hne : (strip m).Nonempty := ⟨(m / 2 : ℝ), by
    show ((m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m
    rw [ofReal_re]; exact ⟨by linarith, by linarith⟩⟩
  have : ContractibleSpace (strip m) := (convex_strip m).contractibleSpace hne
  have : LocallyPathConnectedSpace (strip m) := (isOpen_strip m).locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := N27_3.exists_log_lift (X := strip m)
    ⟨(strip m).restrict g, hd.continuousOn.restrict⟩ (fun x => h0 x x.2)
  set L : ℂ → ℂ := fun w => if h : w ∈ strip m then F ⟨w, h⟩ else 0 with hL
  have hLe : ∀ w ∈ strip m, exp (L w) = g w := fun w hw => by
    simp only [hL, dif_pos hw]; exact hF ⟨w, hw⟩
  have hLc : ContinuousOn L (strip m) := by
    rw [continuousOn_iff_continuous_restrict]
    refine F.continuous.congr fun x => ?_
    simp only [restrict_apply, hL, dif_pos x.2, Subtype.coe_eta]
  have hLd : DifferentiableOn ℂ L (strip m) := fun w hw => by
    have hwn := (isOpen_strip m).mem_nhds hw
    have hcont : ContinuousAt L w := hLc.continuousAt hwn
    have hdiff : DifferentiableAt ℂ (fun z => log (g z / g w) + L w) w := by
      refine (((hd.differentiableAt hwn).div_const _).clog ?_).add_const _
      rw [div_self (h0 w hw)]; exact one_mem_slitPlane
    refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hsmall : ∀ᶠ z in 𝓝 w, ‖L z - L w‖ < π := by
      have := (hcont.tendsto.sub_const (L w)).norm
      rw [sub_self, norm_zero] at this
      exact this.eventually_lt_const Real.pi_pos
    filter_upwards [hsmall, hwn] with z hz hzm
    have h : exp (L z - L w) = g z / g w := by rw [exp_sub, hLe z hzm, hLe w hw]
    have hi := (abs_im_le_norm (L z - L w)).trans_lt hz
    rw [abs_lt] at hi
    rw [← h, log_exp hi.1 hi.2.le]; ring
  -- near `m` the logarithm differs from the principal one by a constant
  obtain ⟨r, hr, hrg⟩ := (Metric.tendsto_nhdsWithin_nhds.1 h1) (1 / 2) (by norm_num)
  set S := strip m ∩ ball (m : ℂ) r with hS
  have hSo : IsOpen S := (isOpen_strip m).inter isOpen_ball
  have hSc : IsPreconnected S := ((convex_strip m).inter (convex_ball _ _)).isPreconnected
  have hslit : ∀ z ∈ S, g z ∈ slitPlane := fun z hz => by
    have h := hrg hz.1 (mem_ball.1 hz.2)
    rw [dist_eq_norm] at h
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have h2 := (abs_re_le_norm (g z - 1)).trans_lt h
    rw [sub_re, one_re, abs_lt] at h2
    linarith [h2.1]
  have hdiffS : DifferentiableOn ℂ (fun z => L z - log (g z)) S :=
    (hLd.mono inter_subset_left).sub ((hd.mono inter_subset_left).clog hslit)
  have hderiv : EqOn (deriv fun z => L z - log (g z)) 0 S := fun z hz => by
    have hzn := (isOpen_strip m).mem_nhds hz.1
    have hLz := (hLd.differentiableAt hzn).hasDerivAt
    have hgz := (hd.differentiableAt hzn).hasDerivAt
    have hg' : deriv g z = g z * deriv L z := by
      have h2 : HasDerivAt g (exp (L z) * deriv L z) z :=
        hLz.cexp.congr_of_eventuallyEq (by
          filter_upwards [hzn] with v hv using (hLe v hv).symm)
      rw [h2.deriv, hLe z hz.1]
    have h3 := hLz.sub (hgz.clog (hslit z hz))
    rw [Pi.zero_apply]
    refine h3.deriv.trans ?_
    rw [hg', mul_div_cancel_left₀ _ (h0 z hz.1), sub_self]
  obtain ⟨c, hc⟩ := hSo.exists_is_const_of_deriv_eq_zero hSc hdiffS hderiv
  have hSn : S ∈ 𝓝[strip m] (m : ℂ) := inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)
  have hne' : (𝓝[strip m] (m : ℂ)).NeBot := by
    have := neBot_edge hm 0
    simpa using this
  have hlog : Tendsto (fun z => log (g z)) (𝓝[strip m] (m : ℂ)) (𝓝 0) := by
    have := h1.clog one_mem_slitPlane
    rwa [log_one] at this
  have hLlim : Tendsto L (𝓝[strip m] (m : ℂ)) (𝓝 c) := by
    have := hlog.add_const c
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hSn] with z hz
    rw [← hc z hz]; ring
  have hec : exp c = 1 := by
    refine tendsto_nhds_unique ((continuous_exp.tendsto c).comp hLlim) (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (hLe z hz).symm
  refine ⟨fun z => L z - c, hLd.sub_const c, fun w hw => ?_, ?_⟩
  · rw [exp_sub, hec, div_one, hLe w hw]
  · have := hLlim.sub_const c
    rwa [sub_self] at this

theorem periodic_int {m : ℝ} {g : ℂ → ℂ} (hper : ∀ w ∈ strip m, g (w + (2 * π : ℝ) * I) = g w)
    (k : ℤ) : ∀ w ∈ strip m, g (w + (k * (2 * π) : ℝ) * I) = g w := by
  have hmem {w : ℂ} (hw : w ∈ strip m) (t : ℝ) : w + (t : ℂ) * I ∈ strip m := by
    simpa [strip] using hw
  induction k using Int.induction_on with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    have h := hper _ (hmem hw ((n : ℤ) * (2 * π)))
    rw [ih w hw] at h
    rw [← h]; congr 1; push_cast; ring
  | pred n ih =>
    intro w hw
    have h := hper _ (hmem hw (((-n - 1 : ℤ) : ℝ) * (2 * π)))
    rw [show w + (((((-n - 1 : ℤ) : ℝ) * (2 * π)) : ℝ) : ℂ) * I + ((2 * π : ℝ) : ℂ) * I =
      w + ((((-n : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) * I by push_cast; ring, ih w hw] at h
    exact h.symm

/-- **The boundary angle on the right edge.** -/
theorem edge_angle {m : ℝ} (hm : 0 < m) {g L : ℂ → ℂ} (hLd : DifferentiableOn ℂ L (strip m))
    (hLe : ∀ w ∈ strip m, exp (L w) = g w) (hL0 : Tendsto L (𝓝[strip m] (m : ℂ)) (𝓝 0))
    (hlt : ∀ w ∈ strip m, ‖g w‖ < 1) (hper : ∀ w ∈ strip m, g (w + (2 * π : ℝ) * I) = g w)
    (hb : ∀ y ∈ Ioo (0 : ℝ) (2 * π), ∃ a ∈ Ioo (0 : ℝ) (2 * π),
      Tendsto g (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 (exp ((a : ℂ) * I))))
    {e : ℝ → ℝ} (he : e = fun y : ℝ => (limUnder (𝓝[strip m] ((m : ℂ) + y * I)) L).im) :
    Continuous e ∧ StrictMono e ∧ e 0 = 0 ∧
      (∀ y ∈ Ioo (0 : ℝ) (2 * π), e y ∈ Ioo 0 (2 * π)) ∧
      ∀ y : ℝ, Tendsto g (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 (exp ((e y : ℂ) * I))) := by
  have hg1 : Tendsto g (𝓝[strip m] (m : ℂ)) (𝓝 1) := by
    have h := (continuous_exp.tendsto 0).comp hL0
    rw [exp_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hLe z hz
  -- the modulus tends to one at every edge point
  have hmod (y : ℝ) : Tendsto (fun w => ‖g w‖) (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 1) := by
    set k := toIcoDiv Real.two_pi_pos 0 y with hk
    set t := toIcoMod Real.two_pi_pos 0 y with ht
    have htm : t ∈ Ico (0 : ℝ) (2 * π) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 y
      rwa [zero_add] at this
    have hyt : y = t + k * (2 * π) := by
      have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 y
      rw [zsmul_eq_mul] at this
      exact this.symm
    have hsh : Tendsto (fun w : ℂ => w + ((((-k : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) * I)
        (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝[strip m] ((m : ℂ) + t * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (continuous_id.add (continuous_const
          (y := ((((-k : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) * I))).tendsto ((m : ℂ) + y * I)
        refine (h.mono_left nhdsWithin_le_nhds).trans (le_of_eq (congrArg 𝓝 ?_))
        change (m : ℂ) + y * I + _ = _
        rw [hyt]; push_cast; ring
      · filter_upwards [self_mem_nhdsWithin] with w hw
        simpa [strip] using hw
    have hbase : ∃ c : ℂ, ‖c‖ = 1 ∧ Tendsto g (𝓝[strip m] ((m : ℂ) + t * I)) (𝓝 c) := by
      rcases htm.1.eq_or_lt with h | h
      · refine ⟨1, norm_one, ?_⟩
        rw [← h]; simpa using hg1
      · obtain ⟨a, -, ha⟩ := hb t ⟨h, htm.2⟩
        exact ⟨_, norm_exp_ofReal_mul_I a, ha⟩
    obtain ⟨c, hc, hlim⟩ := hbase
    have h := (hlim.comp hsh).norm
    rw [hc] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact congrArg norm (periodic_int hper (-k) w hw)
  -- reflection near a height
  have hloc (x₀ : ℝ) : ∃ δ > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x₀ : ℂ) δ) ∧
      (∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), e t = (G t).re ∧ (G t).im = 0 ∧
        Tendsto L (𝓝[strip m] ((m : ℂ) + t * I)) (𝓝 (I * G t)) ∧ 0 < (deriv G t).re) := by
    set δ := m / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    set U := ball (x₀ : ℂ) δ with hU
    set Φ : ℂ → ℂ := fun z => -I * L ((m : ℂ) + I * z) with hΦ
    have hsym : MapsTo conj U U := fun z hz => QuantumZipper.CA.conj_mem_ball_ofReal hz
    have hmaps : ∀ z ∈ U, 0 < z.im → (m : ℂ) + I * z ∈ strip m := fun z hz hpos => by
      have h := (abs_im_le_norm (z - x₀)).trans_lt (mem_ball_iff_norm.1 hz)
      rw [sub_im, ofReal_im, sub_zero, abs_of_pos hpos] at h
      show ((m : ℂ) + I * z).re ∈ Ioo 0 m
      have hre : ((m : ℂ) + I * z).re = m - z.im := by simp [sub_eq_add_neg]
      rw [hre]
      exact ⟨by rw [hδ] at h; linarith, by linarith⟩
    set V : Set ℂ := U ∩ {z | 0 < z.im} with hV
    have hΦd : DifferentiableOn ℂ Φ V := fun z hz => by
      have hL := hLd.differentiableAt ((isOpen_strip m).mem_nhds (hmaps z hz.1 hz.2))
      have hin : DifferentiableAt ℂ (fun z : ℂ => (m : ℂ) + I * z) z :=
        (differentiableAt_id.const_mul I).const_add _
      exact ((hL.comp z hin).const_mul (-I)).differentiableWithinAt
    have him : ∀ z, (Φ z).im = -(L ((m : ℂ) + I * z)).re := fun z => by simp [hΦ]
    have hΦpos : ∀ z ∈ V, 0 < (Φ z).im := fun z hz => by
      have hs := hmaps z hz.1 hz.2
      have h := hlt _ hs
      rw [← hLe _ hs, norm_exp, Real.exp_lt_one_iff] at h
      rw [him]; linarith
    have hin (t : ℝ) : Tendsto (fun z : ℂ => (m : ℂ) + I * z) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
        (𝓝[strip m] ((m : ℂ) + t * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := ((continuous_const.add (continuous_const.mul continuous_id)) :
          Continuous fun z : ℂ => (m : ℂ) + I * z).tendsto (t : ℂ)
        rw [mul_comm (t : ℂ) I]
        exact h.mono_left nhdsWithin_le_nhds
      · have hsmall : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ), z.im < m := by
          have h := continuous_im.tendsto (t : ℂ)
          rw [ofReal_im] at h
          exact (h.mono_left nhdsWithin_le_nhds).eventually_lt_const hm
        filter_upwards [hsmall, self_mem_nhdsWithin] with z hz hz'
        show ((m : ℂ) + I * z).re ∈ Ioo 0 m
        have hre : ((m : ℂ) + I * z).re = m - z.im := by simp [sub_eq_add_neg]
        have hz0 : 0 < z.im := hz'
        rw [hre]; exact ⟨by linarith, by linarith⟩
    have hlim : ∀ y : ℝ, (y : ℂ) ∈ U →
        Tendsto (fun z => (Φ z).im) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (𝓝 0) := fun y _ => by
      have h := ((hmod y).comp (hin y)).log one_ne_zero
      rw [Real.log_one] at h
      have h' := h.neg
      rw [neg_zero] at h'
      refine h'.congr' ?_
      have hsmall : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (y : ℂ), (m : ℂ) + I * z ∈ strip m :=
        (hin y).eventually self_mem_nhdsWithin
      filter_upwards [hsmall] with z hz
      simp only [Function.comp_apply, him, ← hLe _ hz, norm_exp, Real.log_exp]
    obtain ⟨G, hGd, hGeq, hGreal, hGsym⟩ :=
      N62_4.exists_window_reflection isOpen_ball hsym hΦd hlim
    refine ⟨δ, hδ0, G, hGd, fun t ht => ?_⟩
    have htU : (t : ℂ) ∈ U := by
      rw [hU, mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hG0 : (G t).im = 0 := hGreal _ htU (ofReal_im t)
    have hGc : ContinuousAt G t := (hGd.differentiableAt (isOpen_ball.mem_nhds htU)).continuousAt
    have hback : Tendsto (fun w : ℂ => -I * (w - m)) (𝓝[strip m] ((m : ℂ) + t * I)) (𝓝 (t : ℂ)) := by
      have h2 : -I * ((m : ℂ) + t * I - m) = t := by
        linear_combination (-(t : ℂ)) * I_mul_I
      exact ((continuous_const.mul (continuous_id.sub continuous_const) :
        Continuous fun w : ℂ => -I * (w - m)).tendsto' _ _ h2).mono_left nhdsWithin_le_nhds
    have hLt : Tendsto L (𝓝[strip m] ((m : ℂ) + t * I)) (𝓝 (I * G t)) := by
      refine ((hGc.tendsto.comp hback).const_mul I).congr' ?_
      have hnear : ∀ᶠ w in 𝓝[strip m] ((m : ℂ) + t * I), -I * (w - m) ∈ U :=
        hback.eventually (isOpen_ball.mem_nhds htU)
      filter_upwards [hnear, self_mem_nhdsWithin] with w hwU hw
      have hpos : 0 < (-I * (w - m)).im := by
        have : (-I * (w - m)).im = m - w.re := by simp
        rw [this]; exact sub_pos.2 hw.2
      have h := hGeq ⟨hwU, hpos⟩
      have h2 : (m : ℂ) + I * (-I * (w - m)) = w := by
        linear_combination (m - w) * I_mul_I
      simp only [Function.comp_apply, h, hΦ, h2]
      linear_combination (-(L w)) * I_mul_I
    have het : e t = (G t).re := by
      have := neBot_edge hm t
      rw [he]
      simp only [hLt.limUnder_eq, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    have hder : 0 < (deriv G t).re := by
      obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 isOpen_ball (t : ℂ) htU
      have him0 : (deriv G (t : ℂ)).im = 0 :=
        QuantumZipper.FieldLawler.fl3Refl_deriv_real hr (hGd.mono hrsub)
          fun z hz => hGsym z (hrsub hz)
      have hpos : ∀ z ∈ ball (t : ℂ) r, 0 < z.im → 0 < (G z).im := fun z hz hzi => by
        rw [hGeq ⟨hrsub hz, hzi⟩]; exact hΦpos z ⟨hrsub hz, hzi⟩
      have hne : deriv G (t : ℂ) ≠ 0 :=
        QuantumZipper.FieldLawler.fl3Refl_deriv_ne_zero hr (hGd.mono hrsub) hG0
          (fun z hz => hpos z hz.2 hz.1)
      have hge : 0 ≤ (deriv G (t : ℂ)).re := by
        have hdG := (hGd.differentiableAt (isOpen_ball.mem_nhds htU)).hasDerivAt
        have hline : HasDerivAt (fun s : ℝ => (t : ℂ) + s * I) I 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (t : ℂ)
        have hcomp : HasDerivAt (fun s : ℝ => G ((t : ℂ) + s * I)) (deriv G (t : ℂ) * I) 0 := by
          have h0 : (t : ℂ) + ((0 : ℝ) : ℂ) * I = t := by simp
          exact HasDerivAt.comp (0 : ℝ) (h₂ := G) (by rw [h0]; exact hdG) hline
        have himd := (imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp)
        have hs := himd.tendsto_slope_zero_right
        have hval : imCLM (deriv G (t : ℂ) * I) = (deriv G (t : ℂ)).re := by simp
        rw [hval] at hs
        refine ge_of_tendsto hs ?_
        filter_upwards [Ioo_mem_nhdsGT hr] with s hs'
        have hz : (t : ℂ) + s * I ∈ ball (t : ℂ) r := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
            Real.norm_eq_abs, abs_of_pos hs'.1]
          exact hs'.2
        have h := hpos _ hz (by simpa using hs'.1)
        simp only [Function.comp_apply, imCLM_apply, zero_add, ofReal_zero, zero_mul, add_zero, hG0,
          sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 hs'.1.le) h.le
      exact hge.lt_of_ne' fun h => hne (Complex.ext h him0)
    exact ⟨het, hG0, hLt, hder⟩
  have hderiv (x : ℝ) : ∃ d > 0, HasDerivAt e d x := by
    obtain ⟨δ, hδ, G, hGd, hG⟩ := hloc x
    have hx : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
    refine ⟨_, (hG x hx).2.2.2, ?_⟩
    have hxU : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
    have hdG := (hGd.differentiableAt (isOpen_ball.mem_nhds hxU)).hasDerivAt
    refine hdG.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hG t ht).1
  have hcont : Continuous e := continuous_iff_continuousAt.2 fun x =>
    (hderiv x).choose_spec.2.continuousAt
  have hmono : StrictMono e := strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := hderiv x
    rwa [h.deriv]
  have he0 : e 0 = 0 := by
    have := neBot_edge hm 0
    have h : Tendsto L (𝓝[strip m] ((m : ℂ) + (0 : ℝ) * I)) (𝓝 0) := by simpa using hL0
    rw [he]
    simp only [h.limUnder_eq, zero_im]
  have hlimg (y : ℝ) : Tendsto g (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 (exp ((e y : ℂ) * I))) := by
    obtain ⟨δ, hδ, G, -, hG⟩ := hloc y
    have hy : y ∈ Ioo (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
    obtain ⟨het, hG0, hLt, -⟩ := hG y hy
    have h := (continuous_exp.tendsto _).comp hLt
    have hGy : G y = (e y : ℂ) := by
      rw [het]; exact Complex.ext (by simp) (by simpa using hG0)
    rw [hGy, mul_comm I] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using hLe w hw
  refine ⟨hcont, hmono, he0, fun y hy => ?_, hlimg⟩
  have hpos : 0 < e y := he0 ▸ hmono hy.1
  refine ⟨hpos, lt_of_not_ge fun h => ?_⟩
  obtain ⟨z, hz, hez⟩ := intermediate_value_Icc hy.1.le hcont.continuousOn
    (show 2 * π ∈ Icc (e 0) (e y) from ⟨by rw [he0]; positivity, h⟩)
  have hz0 : 0 < z := by
    refine hz.1.lt_of_ne fun h0 => ?_
    rw [← h0, he0] at hez
    linarith [Real.pi_pos]
  have hz2 : z < 2 * π := hz.2.trans_lt hy.2
  obtain ⟨a, ha, hlim⟩ := hb z ⟨hz0, hz2⟩
  have := neBot_edge hm z
  have h1 := tendsto_nhds_unique (hlimg z) hlim
  rw [hez] at h1
  have h2 : exp (((2 * π : ℝ) : ℂ) * I) = 1 := by
    rw [ofReal_mul, ofReal_ofNat]; exact exp_two_pi_mul_I
  rw [h2] at h1
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h1.symm
  have h3 := congrArg Complex.im hn
  simp at h3
  have h4 : (0 : ℝ) < n := by
    have := ha.1
    rw [h3] at this
    exact pos_of_mul_pos_left this (by positivity)
  have h5 : (n : ℝ) < 1 := by
    have := ha.2
    rw [h3] at this
    nlinarith [Real.pi_pos]
  have h6 : (0 : ℤ) < n := by exact_mod_cast h4
  have h7 : n < 1 := by exact_mod_cast h5
  omega

#print axioms exists_strip_lift
#print axioms edge_angle

end IGBlueprint.Lib.N79_2
