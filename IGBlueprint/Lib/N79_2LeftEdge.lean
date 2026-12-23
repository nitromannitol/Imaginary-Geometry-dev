import IGBlueprint.Lib.N79_2OuterEdge

/-! The boundary angle on the left edge of a strip.

`G` maps the strip `0 < re w < m` holomorphically into the punctured unit disk, is injective modulo
`2πi`, and `‖G‖ → 1` on the edge `re w = 0`. Then a logarithm `L` of `G` extends holomorphically across
that edge (Schwarz reflection), the angle `θ y = im (L (y i))` is differentiable with negative
derivative, `θ (y + 2π) = θ y - 2π`, and `L' → θ'` on the edge. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N79_2

/-- Reflection of the logarithm across the left edge. -/
theorem left_reflect {m : ℝ} (hm : 0 < m) {G L : ℂ → ℂ} (hLd : DifferentiableOn ℂ L (strip m))
    (hLe : ∀ w ∈ strip m, exp (L w) = G w) (hlt : ∀ w ∈ strip m, ‖G w‖ < 1)
    (hmod : ∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 1)) (x₀ : ℝ) :
    ∃ δ > 0, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball ((x₀ : ℂ) * I) δ) ∧
      EqOn H L (ball ((x₀ : ℂ) * I) δ ∩ strip m) ∧
      (∀ w ∈ ball ((x₀ : ℂ) * I) δ, w.re ≤ 0 → 0 ≤ (H w).re) ∧
      (∀ t : ℝ, (t : ℂ) * I ∈ ball ((x₀ : ℂ) * I) δ → (H ((t : ℂ) * I)).re = 0 ∧
        (deriv H ((t : ℂ) * I)).im = 0 ∧ (deriv H ((t : ℂ) * I)).re < 0) := by
  set U := ball (-(x₀ : ℂ)) m with hU
  have hUx : U = ball (((-x₀ : ℝ)) : ℂ) m := by rw [hU, ofReal_neg]
  set Φ : ℂ → ℂ := fun z => -I * L (-I * z) with hΦ
  have hsym : MapsTo conj U U := fun z hz => by
    rw [hUx] at hz ⊢; exact QuantumZipper.CA.conj_mem_ball_ofReal hz
  have hre' (z : ℂ) : (-I * z).re = z.im := by simp
  have hmaps : ∀ z ∈ U, 0 < z.im → -I * z ∈ strip m := fun z hz hpos => by
    have h := (abs_im_le_norm (z - -(x₀ : ℂ))).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_im, neg_im, ofReal_im, neg_zero, sub_zero, abs_of_pos hpos] at h
    show (-I * z).re ∈ Ioo 0 m
    rw [hre']
    exact ⟨hpos, h⟩
  set V : Set ℂ := U ∩ {z | 0 < z.im} with hV
  have hΦd : DifferentiableOn ℂ Φ V := fun z hz => by
    have hL := hLd.differentiableAt ((isOpen_strip m).mem_nhds (hmaps z hz.1 hz.2))
    have hin : DifferentiableAt ℂ (fun z : ℂ => -I * z) z := differentiableAt_id.const_mul _
    exact ((hL.comp z hin).const_mul (-I)).differentiableWithinAt
  have him : ∀ z, (Φ z).im = -(L (-I * z)).re := fun z => by simp [hΦ]
  have hΦpos : ∀ z ∈ V, 0 < (Φ z).im := fun z hz => by
    have hs := hmaps z hz.1 hz.2
    have h := hlt _ hs
    rw [← hLe _ hs, norm_exp, Real.exp_lt_one_iff] at h
    rw [him]; linarith
  have hin (t : ℝ) : Tendsto (fun z : ℂ => -I * z) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝[strip m] (((-t : ℝ) : ℂ) * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_const_mul (-I)).tendsto (t : ℂ)
      rw [show -I * (t : ℂ) = ((-t : ℝ) : ℂ) * I by push_cast; ring] at h
      exact h.mono_left nhdsWithin_le_nhds
    · have hsmall : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ), z.im < m := by
        have h := continuous_im.tendsto (t : ℂ)
        rw [ofReal_im] at h
        exact (h.mono_left nhdsWithin_le_nhds).eventually_lt_const hm
      filter_upwards [hsmall, self_mem_nhdsWithin] with z hz hz'
      show (-I * z).re ∈ Ioo 0 m
      rw [hre']; exact ⟨hz', hz⟩
  have hlim : ∀ y : ℝ, (y : ℂ) ∈ U →
      Tendsto (fun z => (Φ z).im) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (𝓝 0) := fun y _ => by
    have h := ((hmod (-y)).comp (hin y)).log one_ne_zero
    rw [Real.log_one] at h
    have h' := h.neg
    rw [neg_zero] at h'
    refine h'.congr' ?_
    have hsmall : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (y : ℂ), -I * z ∈ strip m :=
      (hin y).eventually self_mem_nhdsWithin
    filter_upwards [hsmall] with z hz
    simp only [Function.comp_apply, him, ← hLe _ hz, norm_exp, Real.log_exp]
  obtain ⟨R, hRd, hReq, hRreal, hRsym⟩ :=
    N62_4.exists_window_reflection isOpen_ball hsym hΦd hlim
  set H : ℂ → ℂ := fun w => I * R (I * w) with hH
  have hmapU (w : ℂ) (hw : w ∈ ball ((x₀ : ℂ) * I) m) : I * w ∈ U := by
    rw [hU, mem_ball, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hw
    have e : I * w - -(x₀ : ℂ) = I * (w - x₀ * I) := by
      linear_combination (x₀ : ℂ) * I_mul_I
    rwa [e, norm_mul, norm_I, one_mul]
  have hHd : DifferentiableOn ℂ H (ball ((x₀ : ℂ) * I) m) := fun w hw => by
    have h := hRd.differentiableAt (isOpen_ball.mem_nhds (hmapU w hw))
    exact ((h.comp w (differentiableAt_id.const_mul I)).const_mul I).differentiableWithinAt
  have himI (w : ℂ) : (I * w).im = w.re := by simp
  have hIre (w : ℂ) : (I * w).re = -w.im := by simp
  refine ⟨m, hm, H, hHd, ?_, ?_, ?_⟩
  · intro w ⟨hw, hws⟩
    have hz : I * w ∈ V := ⟨hmapU w hw, by
      show 0 < (I * w).im
      rw [himI]; exact hws.1⟩
    have h := hReq hz
    have e : -I * (I * w) = w := by linear_combination (-w) * I_mul_I
    simp only [hH, h, hΦ, e]
    linear_combination (-(L w)) * I_mul_I
  · intro w hw hwre
    have hz := hmapU w hw
    have e : (H w).re = -(R (I * w)).im := by simp only [hH, hIre]
    rw [e, neg_nonneg]
    rcases hwre.lt_or_eq with h | h
    · have hcz : conj (I * w) ∈ V := ⟨hsym hz, by
        show 0 < (conj (I * w)).im
        rw [conj_im, himI]; linarith⟩
      have h1 := hΦpos _ hcz
      rw [← hReq hcz, hRsym _ hz, conj_im] at h1
      linarith
    · exact (hRreal _ hz (by rw [himI]; exact h)).le
  · intro t ht
    have htU := hmapU _ ht
    have e : I * ((t : ℂ) * I) = ((-t : ℝ) : ℂ) := by
      push_cast; linear_combination (t : ℂ) * I_mul_I
    rw [e] at htU
    have hR0 : (R ((-t : ℝ) : ℂ)).im = 0 := hRreal _ htU (ofReal_im _)
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 isOpen_ball (((-t : ℝ)) : ℂ) htU
    have hd0 : (deriv R ((-t : ℝ) : ℂ)).im = 0 :=
      QuantumZipper.FieldLawler.fl3Refl_deriv_real hr (hRd.mono hrsub)
        fun z hz => hRsym z (hrsub hz)
    have hpos : ∀ z ∈ ball (((-t : ℝ)) : ℂ) r, 0 < z.im → 0 < (R z).im := fun z hz hzi => by
      rw [hReq ⟨hrsub hz, hzi⟩]; exact hΦpos z ⟨hrsub hz, hzi⟩
    have hne : deriv R ((-t : ℝ) : ℂ) ≠ 0 :=
      QuantumZipper.FieldLawler.fl3Refl_deriv_ne_zero hr (hRd.mono hrsub) hR0
        (fun z hz => hpos z hz.2 hz.1)
    have hge : 0 ≤ (deriv R ((-t : ℝ) : ℂ)).re := by
      set c : ℂ := ((-t : ℝ) : ℂ) with hc
      have hdR := (hRd.differentiableAt (isOpen_ball.mem_nhds htU)).hasDerivAt
      have hline : HasDerivAt (fun s : ℝ => c + s * I) I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add c
      have hcomp : HasDerivAt (fun s : ℝ => R (c + s * I)) (deriv R c * I) 0 := by
        have h0 : c + ((0 : ℝ) : ℂ) * I = c := by simp
        exact HasDerivAt.comp (0 : ℝ) (h₂ := R) (by rw [h0]; exact hdR) hline
      have himd := (imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp)
      have hs := himd.tendsto_slope_zero_right
      have hval : imCLM (deriv R c * I) = (deriv R c).re := by simp
      rw [hval] at hs
      refine ge_of_tendsto hs ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs'
      have hz : c + s * I ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_eq_abs, abs_of_pos hs'.1]
        exact hs'.2
      have h := hpos _ hz (by simpa [hc] using hs'.1)
      simp only [Function.comp_apply, imCLM_apply, zero_add, ofReal_zero, zero_mul, add_zero, hR0,
        sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hs'.1.le) h.le
    have hderR : 0 < (deriv R ((-t : ℝ) : ℂ)).re := hge.lt_of_ne' fun h => hne (Complex.ext h hd0)
    have hHder : deriv H ((t : ℂ) * I) = -deriv R ((-t : ℝ) : ℂ) := by
      have hdR := (hRd.differentiableAt (isOpen_ball.mem_nhds htU)).hasDerivAt
      have h1 : HasDerivAt (fun w : ℂ => I * w) I ((t : ℂ) * I) := by
        simpa using (hasDerivAt_id ((t : ℂ) * I)).const_mul I
      have h2 := (HasDerivAt.comp ((t : ℂ) * I) (h₂ := R) (by rw [e]; exact hdR) h1).const_mul I
      refine h2.deriv.trans ?_
      linear_combination (deriv R ((-t : ℝ) : ℂ)) * I_mul_I
    refine ⟨?_, ?_, ?_⟩
    · simp only [hH, e, hIre, hR0, neg_zero]
    · rw [hHder, neg_im, hd0, neg_zero]
    · rw [hHder, neg_re]; linarith

/-- **The boundary angle on the left edge.** -/
theorem left_edge {m : ℝ} (hm : 0 < m) {G L : ℂ → ℂ} (hLd : DifferentiableOn ℂ L (strip m))
    (hLe : ∀ w ∈ strip m, exp (L w) = G w) (hlt : ∀ w ∈ strip m, ‖G w‖ < 1)
    (hper : ∀ w ∈ strip m, G (w + (2 * π : ℝ) * I) = G w)
    (hinj : ∀ w ∈ strip m, ∀ w' ∈ strip m, G w = G w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I)
    (hmod : ∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 1)) :
    ∃ θ θ' : ℝ → ℝ, Continuous θ ∧ Continuous θ' ∧ StrictAnti θ ∧ (∀ y, HasDerivAt θ (θ' y) y) ∧
      (∀ y, θ' y < 0) ∧ (∀ y, θ (y + 2 * π) = θ y - 2 * π) ∧
      (∀ y : ℝ, Tendsto L (𝓝[strip m] ((y : ℂ) * I)) (𝓝 ((θ y : ℂ) * I))) ∧
      (∀ y : ℝ, Tendsto (deriv L) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (θ' y : ℂ))) := by
  have hne (y : ℝ) : (𝓝[strip m] ((y : ℂ) * I)).NeBot := by
    have h : Tendsto (fun x : ℝ => (x : ℂ) + y * I) (𝓝[>] 0) (𝓝[strip m] ((y : ℂ) * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun x : ℝ => (x : ℂ) + y * I) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) + y * I)) :=
          (continuous_ofReal.add (continuous_const (y := (y : ℂ) * I))).tendsto 0
        rw [ofReal_zero, zero_add] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hm] with x hx
        simpa [strip] using hx
    exact h.neBot
  -- the facts at one height, seen through one reflected function
  have hloc (x₀ : ℝ) : ∃ δ > 0, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball ((x₀ : ℂ) * I) δ) ∧
      (∀ w ∈ ball ((x₀ : ℂ) * I) δ, w.re ≤ 0 → 0 ≤ (H w).re) ∧
      EqOn H L (ball ((x₀ : ℂ) * I) δ ∩ strip m) ∧
      ∀ t : ℝ, (t : ℂ) * I ∈ ball ((x₀ : ℂ) * I) δ →
        Tendsto L (𝓝[strip m] ((t : ℂ) * I)) (𝓝 (H ((t : ℂ) * I))) ∧
        Tendsto (deriv L) (𝓝[strip m] ((t : ℂ) * I)) (𝓝 (deriv H ((t : ℂ) * I))) ∧
        (H ((t : ℂ) * I)).re = 0 ∧ (deriv H ((t : ℂ) * I)).im = 0 ∧
        (deriv H ((t : ℂ) * I)).re < 0 ∧ ContinuousAt (deriv H) ((t : ℂ) * I) := by
    obtain ⟨δ, hδ, H, hHd, hHL, hHpos, hHr⟩ := left_reflect hm hLd hLe hlt hmod x₀
    refine ⟨δ, hδ, H, hHd, hHpos, hHL, fun t ht => ?_⟩
    have hbn := isOpen_ball.mem_nhds ht
    have hcH : ContinuousAt H ((t : ℂ) * I) := (hHd.differentiableAt hbn).continuousAt
    have hcD : ContinuousAt (deriv H) ((t : ℂ) * I) :=
      ((hHd.deriv isOpen_ball).differentiableAt hbn).continuousAt
    have hev : ∀ᶠ w in 𝓝[strip m] ((t : ℂ) * I), w ∈ ball ((x₀ : ℂ) * I) δ ∩ strip m :=
      inter_mem (nhdsWithin_le_nhds hbn) self_mem_nhdsWithin
    obtain ⟨h1, h2, h3⟩ := hHr t ht
    refine ⟨(hcH.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun w hw => hHL hw),
      (hcD.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun w hw => ?_), h1, h2, h3, hcD⟩
    have ho : IsOpen (ball ((x₀ : ℂ) * I) δ ∩ strip m) := isOpen_ball.inter (isOpen_strip m)
    exact Filter.EventuallyEq.deriv_eq (hHL.eventuallyEq_of_mem (ho.mem_nhds hw))
  set θ : ℝ → ℝ := fun y => (limUnder (𝓝[strip m] ((y : ℂ) * I)) L).im with hθ
  set θ' : ℝ → ℝ := fun y => (limUnder (𝓝[strip m] ((y : ℂ) * I)) (deriv L)).re with hθ'
  have hat (x₀ : ℝ) : ∃ δ > 0, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball ((x₀ : ℂ) * I) δ) ∧
      ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), H ((t : ℂ) * I) = (θ t : ℂ) * I ∧
        deriv H ((t : ℂ) * I) = (θ' t : ℂ) ∧ θ' t < 0 ∧
        Tendsto L (𝓝[strip m] ((t : ℂ) * I)) (𝓝 ((θ t : ℂ) * I)) ∧
        Tendsto (deriv L) (𝓝[strip m] ((t : ℂ) * I)) (𝓝 (θ' t : ℂ)) ∧
        ContinuousAt (deriv H) ((t : ℂ) * I) := by
    obtain ⟨δ, hδ, H, hHd, -, -, hH⟩ := hloc x₀
    refine ⟨δ, hδ, H, hHd, fun t ht => ?_⟩
    have htb : (t : ℂ) * I ∈ ball ((x₀ : ℂ) * I) δ := by
      rw [mem_ball, dist_eq_norm, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hL1, hL2, h1, h2, h3, hc⟩ := hH t htb
    have := hne t
    have e1 : H ((t : ℂ) * I) = (θ t : ℂ) * I := by
      simp only [hθ, hL1.limUnder_eq]
      exact Complex.ext (by simp [h1]) (by simp)
    have e2 : deriv H ((t : ℂ) * I) = (θ' t : ℂ) := by
      simp only [hθ', hL2.limUnder_eq]
      exact Complex.ext (by simp) (by simp [h2])
    refine ⟨e1, e2, ?_, e1 ▸ hL1, e2 ▸ hL2, hc⟩
    rw [e2, ofReal_re] at h3
    exact h3
  have hmid (y δ : ℝ) (hδ : 0 < δ) : y ∈ Ioo (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
  have hder (y : ℝ) : HasDerivAt θ (θ' y) y := by
    obtain ⟨δ, hδ, H, hHd, hH⟩ := hat y
    have hy := hH y (hmid y δ hδ)
    have hyb : (y : ℂ) * I ∈ ball ((y : ℂ) * I) δ := mem_ball_self hδ
    have hdH := (hHd.differentiableAt (isOpen_ball.mem_nhds hyb)).hasDerivAt
    rw [hy.2.1] at hdH
    have hline : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I y := by
      simpa using (hasDerivAt_id y).ofReal_comp.mul_const I
    have hcomp := HasDerivAt.comp y (h₂ := H) hdH hline
    have himd := (imCLM.hasFDerivAt.comp_hasDerivAt y hcomp)
    have hval : imCLM ((θ' y : ℂ) * I) = θ' y := by simp
    rw [hval] at himd
    refine himd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hmid y δ hδ)] with t ht
    simp only [Function.comp_apply, imCLM_apply, (hH t ht).1]
    simp
  have hneg (y : ℝ) : θ' y < 0 := by
    obtain ⟨δ, hδ, H, -, hH⟩ := hat y
    exact (hH y (hmid y δ hδ)).2.2.1
  have hcont : Continuous θ := continuous_iff_continuousAt.2 fun y => (hder y).continuousAt
  have hcont' : Continuous θ' := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨δ, hδ, H, -, hH⟩ := hat y
    have hy := hH y (hmid y δ hδ)
    have h : ContinuousAt (fun t : ℝ => (deriv H ((t : ℂ) * I)).re) y := by
      have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) * I) y :=
        (continuous_ofReal.mul continuous_const).continuousAt
      exact continuous_re.continuousAt.comp (ContinuousAt.comp_of_eq hy.2.2.2.2.2 h1 rfl)
    refine h.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hmid y δ hδ)] with t ht
    rw [(hH t ht).2.1, ofReal_re]
  have hanti : StrictAnti θ := strictAnti_of_deriv_neg fun y => by
    rw [(hder y).deriv]; exact hneg y
  have hlim (y : ℝ) : Tendsto L (𝓝[strip m] ((y : ℂ) * I)) (𝓝 ((θ y : ℂ) * I)) := by
    obtain ⟨δ, hδ, H, -, hH⟩ := hat y
    exact (hH y (hmid y δ hδ)).2.2.2.1
  have hlim' (y : ℝ) : Tendsto (deriv L) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (θ' y : ℂ)) := by
    obtain ⟨δ, hδ, H, -, hH⟩ := hat y
    exact (hH y (hmid y δ hδ)).2.2.2.2.1
  -- the period of the logarithm
  have hsh (w : ℂ) (hw : w ∈ strip m) : w + (2 * π : ℝ) * I ∈ strip m := by
    simpa [strip] using hw
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ w ∈ strip m, L (w + (2 * π : ℝ) * I) = L w + k * (2 * π * I) := by
    have hdL : DifferentiableOn ℂ (fun w => L (w + (2 * π : ℝ) * I) - L w) (strip m) := fun w hw =>
      (((hLd.differentiableAt ((isOpen_strip m).mem_nhds (hsh w hw))).comp w
        (differentiableAt_id.add_const _)).sub
        (hLd.differentiableAt ((isOpen_strip m).mem_nhds hw))).differentiableWithinAt
    have he1 (w : ℂ) (hw : w ∈ strip m) : exp (L (w + (2 * π : ℝ) * I) - L w) = 1 := by
      rw [exp_sub, hLe _ (hsh w hw), hLe w hw, hper w hw, div_self]
      rw [← hLe w hw]; exact exp_ne_zero _
    have hz : EqOn (deriv fun w => L (w + (2 * π : ℝ) * I) - L w) 0 (strip m) := fun w hw => by
      have h := (hdL.differentiableAt ((isOpen_strip m).mem_nhds hw)).hasDerivAt
      have h2 := h.cexp
      have h3 : HasDerivAt (fun w => exp (L (w + (2 * π : ℝ) * I) - L w)) 0 w := by
        refine (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_strip m).mem_nhds hw] with v hv using he1 v hv
      have h4 := h2.unique h3
      rw [Pi.zero_apply]
      exact (mul_eq_zero.1 h4).resolve_left (exp_ne_zero _)
    obtain ⟨c, hc⟩ := (isOpen_strip m).exists_is_const_of_deriv_eq_zero
      (convex_strip m).isPreconnected hdL hz
    have h0 : ((m / 2 : ℝ) : ℂ) ∈ strip m := by
      show ((m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩
    have hec : exp c = 1 := by rw [← hc _ h0]; exact he1 _ h0
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 hec
    exact ⟨k, fun w hw => by rw [← hk, ← hc w hw]; ring⟩
  have hθper (y : ℝ) : θ (y + 2 * π) = θ y + k * (2 * π) := by
    have h1 : Tendsto (fun w : ℂ => w + (2 * π : ℝ) * I) (𝓝[strip m] ((y : ℂ) * I))
        (𝓝[strip m] (((y + 2 * π : ℝ) : ℂ) * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (continuous_add_const (((2 * π : ℝ) : ℂ) * I)).tendsto ((y : ℂ) * I)
        rw [show (y : ℂ) * I + ((2 * π : ℝ) : ℂ) * I = ((y + 2 * π : ℝ) : ℂ) * I by
          push_cast; ring] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using hsh w hw
    have h2 := (hlim (y + 2 * π)).comp h1
    have h3 : Tendsto (fun w => L (w + (2 * π : ℝ) * I)) (𝓝[strip m] ((y : ℂ) * I))
        (𝓝 ((θ y : ℂ) * I + k * (2 * π * I))) := by
      refine ((hlim y).add_const _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hk w hw).symm
    have := hne y
    have h4 := congrArg Complex.im (tendsto_nhds_unique h2 h3)
    simpa using h4
  have hk0 : k < 0 := by
    have h := hanti (show (0 : ℝ) < 0 + 2 * π by linarith [Real.pi_pos])
    rw [hθper] at h
    have h2 : (k : ℝ) < 0 := by
      by_contra h3
      have := mul_nonneg (not_lt.1 h3) Real.two_pi_pos.le
      linarith
    exact_mod_cast h2
  -- injectivity forces degree one
  have hk1 : k = -1 := by
    by_contra hk1
    have hk2 : (k : ℝ) ≤ -2 := by
      have : k ≤ -2 := by omega
      exact_mod_cast this
    obtain ⟨y, hy, hθy⟩ : ∃ y ∈ Icc (0 : ℝ) (2 * π), θ y = θ 0 - 2 * π := by
      refine intermediate_value_Icc' Real.two_pi_pos.le hcont.continuousOn ⟨?_, ?_⟩
      · have h := hθper 0
        rw [zero_add] at h
        rw [h]
        nlinarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    have hy0 : 0 < y := by
      refine hy.1.lt_of_ne fun h => ?_
      rw [← h] at hθy
      linarith [Real.pi_pos]
    have hy2 : y < 2 * π := by
      refine hy.2.lt_of_ne fun h => ?_
      have h1 := hθper 0
      rw [zero_add, ← h, hθy] at h1
      nlinarith [Real.pi_pos]
    set d := min y (2 * π - y) / 3 with hd
    have hd0 : 0 < d := by
      have : 0 < min y (2 * π - y) := lt_min hy0 (by linarith)
      positivity
    -- images of two small half balls overlap
    have hopen (x₀ : ℝ) : ∀ r > 0, ∃ ε > 0, ∀ ζ : ℂ, ‖ζ - (θ x₀ : ℂ) * I‖ < ε → ζ.re < 0 →
        ∃ w ∈ strip m, ‖w - (x₀ : ℂ) * I‖ < r ∧ L w = ζ := by
      intro r hr
      obtain ⟨δ, hδ, H, hHd, hHpos, hHL, hH⟩ := hloc x₀
      have hxb : (x₀ : ℂ) * I ∈ ball ((x₀ : ℂ) * I) δ := mem_ball_self hδ
      obtain ⟨hL1, -, -, -, h3, -⟩ := hH x₀ hxb
      have := hne x₀
      have hval : H ((x₀ : ℂ) * I) = (θ x₀ : ℂ) * I := tendsto_nhds_unique hL1 (hlim x₀)
      have han : AnalyticAt ℂ H ((x₀ : ℂ) * I) := hHd.analyticAt (isOpen_ball.mem_nhds hxb)
      have hsd := han.hasStrictDerivAt
      have hdne : deriv H ((x₀ : ℂ) * I) ≠ 0 := fun h => by
        rw [h, zero_re] at h3; exact lt_irrefl _ h3
      set s := min (min r δ) m with hs
      have hs0 : 0 < s := lt_min (lt_min hr hδ) hm
      have himg : H '' ball ((x₀ : ℂ) * I) s ∈ 𝓝 ((θ x₀ : ℂ) * I) := by
        rw [← hval, ← hsd.map_nhds_eq hdne]
        exact image_mem_map (ball_mem_nhds _ hs0)
      obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 himg
      refine ⟨ε, hε, fun ζ hζ hζre => ?_⟩
      obtain ⟨w, hw, hwζ⟩ := hεsub (mem_ball_iff_norm.2 hζ)
      have hwδ : w ∈ ball ((x₀ : ℂ) * I) δ :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw
      have hwn := mem_ball_iff_norm.1 hw
      have hwre : 0 < w.re := by
        by_contra h
        have := hHpos w hwδ (not_lt.1 h)
        rw [hwζ] at this
        linarith
      have hwm : w.re < m := by
        have h := (abs_re_le_norm (w - (x₀ : ℂ) * I)).trans_lt
          (lt_of_lt_of_le hwn (min_le_right _ _))
        have e : (w - (x₀ : ℂ) * I).re = w.re := by simp
        rw [e] at h
        exact lt_of_le_of_lt (le_abs_self _) h
      refine ⟨w, ⟨hwre, hwm⟩, lt_of_lt_of_le hwn ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
      rw [← hHL ⟨hwδ, hwre, hwm⟩, hwζ]
    obtain ⟨ε1, hε1, h1⟩ := hopen 0 d hd0
    obtain ⟨ε2, hε2, h2⟩ := hopen y d hd0
    set e := min ε1 ε2 / 2 with he
    have he0 : 0 < e := by
      have : 0 < min ε1 ε2 := lt_min hε1 hε2
      positivity
    have hn : ‖(-(e : ℂ))‖ = e := by rw [norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos he0]
    obtain ⟨w1, hw1, hw1d, hL1⟩ := h1 ((θ 0 : ℂ) * I - e) (by
      rw [show (θ 0 : ℂ) * I - e - (θ 0 : ℂ) * I = -(e : ℂ) by ring, hn]
      exact lt_of_lt_of_le (half_lt_self (lt_min hε1 hε2)) (min_le_left _ _)) (by simpa using he0)
    obtain ⟨w2, hw2, hw2d, hL2⟩ := h2 ((θ y : ℂ) * I - e) (by
      rw [show (θ y : ℂ) * I - e - (θ y : ℂ) * I = -(e : ℂ) by ring, hn]
      exact lt_of_lt_of_le (half_lt_self (lt_min hε1 hε2)) (min_le_right _ _)) (by simpa using he0)
    have hG : G w1 = G w2 := by
      rw [← hLe _ hw1, ← hLe _ hw2, hL1, hL2, hθy]
      have e2 : (((θ 0 - 2 * π : ℝ)) : ℂ) * I - e = ((θ 0 : ℂ) * I - e) - 2 * π * I := by
        push_cast; ring
      rw [e2, exp_sub _ (2 * π * I), exp_two_pi_mul_I, div_one]
    obtain ⟨j, hj⟩ := hinj w1 hw1 w2 hw2 hG
    have hclose : |j * (2 * π) - y| < 2 * d := by
      have h := norm_sub_le (w2 - (y : ℂ) * I) (w1 - ((0 : ℝ) : ℂ) * I)
      have e3 : w2 - (y : ℂ) * I - (w1 - ((0 : ℝ) : ℂ) * I) = ((j * (2 * π) - y : ℝ) : ℂ) * I := by
        rw [hj]; push_cast; ring
      rw [e3, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h
      linarith
    have hdy : 3 * d ≤ y := by rw [hd]; linarith [min_le_left y (2 * π - y)]
    have hdy' : 3 * d ≤ 2 * π - y := by rw [hd]; linarith [min_le_right y (2 * π - y)]
    rw [abs_lt] at hclose
    have hj0 : (0 : ℝ) < j := by
      refine pos_of_mul_pos_left (show (0 : ℝ) < j * (2 * π) by linarith [hclose.1]) Real.two_pi_pos.le
    have hj1 : (j : ℝ) < 1 := by
      have h : (j : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hclose.2]
      exact lt_of_mul_lt_mul_right h Real.two_pi_pos.le
    have h3 : (0 : ℤ) < j := by exact_mod_cast hj0
    have h4 : j < 1 := by exact_mod_cast hj1
    omega
  refine ⟨θ, θ', hcont, hcont', hanti, hder, hneg, fun y => ?_, hlim, hlim'⟩
  rw [hθper, hk1]
  push_cast; ring

#print axioms left_edge

end IGBlueprint.Lib.N79_2
