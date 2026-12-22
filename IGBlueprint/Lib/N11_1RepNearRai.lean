import IGBlueprint.Lib.N11_1FinClo

/-! # Node 11.1, `Near`: a gate read in a chart which can be reflected at the rails -/

set_option autoImplicit false
noncomputable section

open Filter Topology Set Function Metric
open QuantumZipper (H isOpen_H)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open IGBlueprint.Lib.N11_1FinRail

namespace IGBlueprint.Lib.N11_1RepNear

/-- A reflected chart at the real point `x`. -/
structure Fr (Y : ℂ → ℂ) (x r : ℝ) (Yh : ℂ → ℂ) : Prop where
  pos : 0 < r
  diff : DifferentiableOn ℂ Yh (ball (x : ℂ) r)
  inj : InjOn Yh (ball (x : ℂ) r)
  eq : EqOn Yh Y (ball (x : ℂ) r ∩ H)
  real : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → (Yh t).im = 0
  up : ∀ z ∈ ball (x : ℂ) r ∩ H, 0 < (Y z).im

variable {Y Yh Yh' : ℂ → ℂ} {x x' r r' : ℝ}

theorem ev_pos {g : ℝ → ℝ} {c : ℝ} (hg : HasDerivAt g c 0) (hc : 0 < c) (h0 : g 0 = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t (ht : 0 < t) => ht.ne')
  filter_upwards [h1.eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, h0, sub_zero, sub_zero] at ht
  exact (div_pos_iff_of_pos_right ht0).1 ht

theorem im_path {f : ℂ → ℂ} {c p v : ℂ} (hf : HasDerivAt f c p) :
    HasDerivAt (fun t : ℝ => (f (p + t * v)).im) (c * v).im 0 := by
  have h1 : HasDerivAt (fun t : ℂ => p + t * v) v ((0 : ℝ) : ℂ) := by
    simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const v).const_add p
  have h2 : HasDerivAt f c (p + ((0 : ℝ) : ℂ) * v) := by simpa using hf
  have h3 := (h2.comp ((0 : ℝ) : ℂ) h1).comp_ofReal
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3)

theorem Fr.der (h : Fr Y x r Yh) : 0 < (deriv Yh x).re ∧ (deriv Yh x).im = 0 := by
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self h.pos
  have hd := (h.diff.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj hx
  have hnear : ∀ v : ℂ, ∀ᶠ t : ℝ in 𝓝 0, (x : ℂ) + t * v ∈ ball (x : ℂ) r := fun v => by
    have : ContinuousAt (fun t : ℝ => (x : ℂ) + t * v) 0 := by fun_prop
    exact this.eventually_mem (isOpen_ball.mem_nhds (by simpa using h.pos))
  have him : (deriv Yh x).im = 0 := by
    have h1 := im_path (v := 1) hd
    have h2 : (fun t : ℝ => (Yh ((x : ℂ) + t * 1)).im) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hnear 1] with t ht
      have e : (x : ℂ) + t * 1 = ((x + t : ℝ) : ℂ) := by push_cast; ring
      rw [e] at ht ⊢
      exact h.real _ ht
    have h3 := h1.congr_of_eventuallyEq h2.symm
    simpa using h3.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  refine ⟨lt_of_le_of_ne ?_ fun h0 => hne (Complex.ext h0.symm him), him⟩
  have h1 := im_path (v := Complex.I) hd
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t (ht : 0 < t) => ht.ne')
  have h3 : 0 ≤ (deriv Yh x * Complex.I).im := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [nhdsWithin_le_nhds (hnear Complex.I), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have hH : (x : ℂ) + t * Complex.I ∈ H := by
      show 0 < ((x : ℂ) + t * Complex.I).im
      simpa using ht0
    have h4 : (Yh ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).im = 0 := by
      have := h.real x hx
      simpa using this
    rw [slope_def_field, h4, sub_zero, sub_zero, h.eq ⟨ht, hH⟩]
    exact div_nonneg (h.up _ ⟨ht, hH⟩).le ht0.le
  simpa using h3

/-- The inverse of a reflected chart keeps the upper side. -/
theorem Fr.inv (h : Fr Y x r Yh) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∃ u ∈ ball (x : ℂ) r ∩ H, ‖u - x‖ < ε ∧ Yh u = Yh x + t * Complex.I := by
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self h.pos
  have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj hx
  obtain ⟨h1, h2⟩ := h.der
  have hs : HasStrictDerivAt Yh (deriv Yh x) x :=
    (h.diff.analyticAt (isOpen_ball.mem_nhds hx)).hasStrictDerivAt
  set g := hs.localInverse Yh (deriv Yh x) x hne with hg
  have hgd : HasStrictDerivAt g (deriv Yh x)⁻¹ (Yh x) := hs.to_localInverse hne
  have hgx : g (Yh x) = x := (hs.hasStrictFDerivAt_equiv hne).localInverse_apply_image
  have hgr : ∀ᶠ y in 𝓝 (Yh x), Yh (g y) = y := (hs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have h3 : HasDerivAt (fun t : ℝ => (g (Yh x + t * Complex.I)).im) _ 0 := im_path (v := Complex.I) hgd.hasDerivAt
  have h4 : 0 < ((deriv Yh x)⁻¹ * Complex.I).im := by
    have : 0 < ((deriv Yh x)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos h1 (Complex.normSq_pos.2 hne)
    simpa using this
  have h5 := ev_pos h3 h4 (by simp [hgx])
  have hp : Tendsto (fun t : ℝ => Yh x + t * Complex.I) (𝓝[>] 0) (𝓝 (Yh x)) := by
    have : ContinuousAt (fun t : ℝ => Yh x + t * Complex.I) 0 := by fun_prop
    have h6 := this.tendsto
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h6
    exact h6.mono_left nhdsWithin_le_nhds
  have hgc : Tendsto g (𝓝 (Yh x)) (𝓝 (x : ℂ)) := by
    have := hgd.hasDerivAt.continuousAt.tendsto
    rwa [hgx] at this
  filter_upwards [h5, hp.eventually hgr, (hgc.comp hp).eventually (ball_mem_nhds _ h.pos),
    (hgc.comp hp).eventually (ball_mem_nhds _ hε)] with t a1 a2 a3 a4
  exact ⟨g (Yh x + t * Complex.I), ⟨a3, a1⟩, by simpa [dist_eq_norm] using a4, a2⟩

/-- Two rail points with the same value come from two inner points with the same value. -/
theorem Fr.cross (h : Fr Y x r Yh) (h' : Fr Y x' r' Yh') (hxx : x ≠ x') (he : Yh x = Yh' x') :
    ∃ u ∈ ball (x : ℂ) r ∩ H, ∃ u' ∈ ball (x' : ℂ) r' ∩ H, u ≠ u' ∧ Y u = Y u' := by
  have hε : 0 < |x - x'| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hxx); positivity
  obtain ⟨t, ⟨u, hu, hu1, hu2⟩, u', hu', hu1', hu2'⟩ := ((h.inv hε).and (h'.inv hε)).exists
  refine ⟨u, hu, u', hu', fun e => ?_, ?_⟩
  · rw [← e] at hu1'
    have h1 : ‖((x - x' : ℝ) : ℂ)‖ ≤ ‖u - x‖ + ‖u - x'‖ := by
      have : ((x - x' : ℝ) : ℂ) = (u - x') - (u - x) := by push_cast; ring
      rw [this, add_comm]; exact norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  · rw [← h.eq hu, ← h'.eq hu', hu2, hu2', he]

theorem tall_closure : tall ⊆ closure (box J 0 1) := by
  have h1 : box J 0 1 = J ×ℂ Ioo 0 1 := by
    ext w
    rw [Complex.mem_reProdIm]
    rfl
  rw [h1, Complex.closure_reProdIm, closure_Ioo (by norm_num)]
  exact fun z hz => ⟨subset_closure hz.1, hz.2⟩

variable {P : ℂ → ℂ} {O : Set ℂ} {l a : ℂ → ℝ}

/-- **The gate in the chart.** -/
theorem rail_ext (hP : Rail P) (hO : ∀ z ∈ box J 0 1, P z ∈ O) (hd : DifferentiableOn ℂ Y O)
    (hi : InjOn Y O) (hu : ∀ z ∈ O, 0 < (Y z).im)
    (hf : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = 1) → ∃ r Yh, Fr Y (P p).re r Yh ∧ ball (((P p).re : ℝ) : ℂ) r ∩ H ⊆ O) :
    ∃ Pt : ℂ → ℂ, Rail Pt ∧ EqOn Pt (Y ∘ P) (box J 0 1) := by
  have hreal : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = 1) → P p = (((P p).re : ℝ) : ℂ) := fun p h1 h2 =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hP.real p h1 h2)
  have hrt : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = 1) → p ∈ tall := fun p h1 h2 =>
    ⟨h1, by rcases h2 with h | h <;> rw [h] <;> norm_num⟩
  have hlr : ∀ (p : ℂ) (r : ℝ) (Yh : ℂ → ℂ), p.re ∈ J → (p.im = 0 ∨ p.im = 1) → Fr Y (P p).re r Yh →
      Tendsto (Y ∘ P) (𝓝[box J 0 1] p) (𝓝 (Yh (((P p).re : ℝ) : ℂ))) := fun p r Yh h1 h2 h3 => by
    have h4 : Tendsto P (𝓝[box J 0 1] p) (𝓝 (((P p).re : ℝ) : ℂ)) := by
      have := (hP.cont p (hrt p h1 h2)).mono box_tall
      rw [ContinuousWithinAt, hreal p h1 h2] at this
      simpa using this
    have h5 := (h3.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h3.pos))).tendsto.comp h4
    refine h5.congr' ?_
    filter_upwards [h4.eventually (ball_mem_nhds _ h3.pos), self_mem_nhdsWithin] with z hz hz'
    exact h3.eq ⟨hz, hP.up z hz'⟩
  have hin : ∀ z ∈ box J 0 1, Tendsto (Y ∘ P) (𝓝[box J 0 1] z) (𝓝 (Y (P z))) := fun z hz =>
    ((hd.continuousOn.comp hP.diff.continuousOn hO) z hz)
  have hcases : ∀ z ∈ tall, z ∈ box J 0 1 ∨ (z.im = 0 ∨ z.im = 1) := fun z hz => by
    by_contra hcon
    push Not at hcon
    exact hcon.1 ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm hcon.2.1), lt_of_le_of_ne hz.2.2 hcon.2.2⟩
  have e1 : ∀ z ∈ box J 0 1, extendFrom (box J 0 1) (Y ∘ P) z = Y (P z) := fun z hz =>
    extendFrom_eq (subset_closure hz) (hin z hz)
  have e2 : ∀ (p : ℂ) (r : ℝ) (Yh : ℂ → ℂ), p.re ∈ J → (p.im = 0 ∨ p.im = 1) → Fr Y (P p).re r Yh →
      extendFrom (box J 0 1) (Y ∘ P) p = Yh (((P p).re : ℝ) : ℂ) := fun p r Yh h1 h2 h3 =>
    extendFrom_eq (tall_closure (hrt p h1 h2)) (hlr p r Yh h1 h2 h3)
  have him0 : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = 1) → (extendFrom (box J 0 1) (Y ∘ P) p).im = 0 := fun p h1 h2 => by
    obtain ⟨r, Yh, h3, -⟩ := hf p h1 h2
    rw [e2 p r Yh h1 h2 h3]
    exact h3.real _ (mem_ball_self h3.pos)
  refine ⟨extendFrom (box J 0 1) (Y ∘ P), ⟨?_, ?_, ?_, ?_, him0⟩, e1⟩
  · refine continuousOn_extendFrom tall_closure fun z hz => ?_
    rcases hcases z hz with h | h
    · exact ⟨_, hin z h⟩
    · obtain ⟨r, Yh, h3, -⟩ := hf z hz.1 h
      exact ⟨_, hlr z r Yh hz.1 h h3⟩
  · exact (hd.comp hP.diff hO).congr e1
  · intro z hz w hw e
    rcases hcases z hz with h | h <;> rcases hcases w hw with h' | h'
    · rw [e1 z h, e1 w h'] at e
      exact hP.inj hz hw (hi (hO z h) (hO w h') e)
    · have := him0 w hw.1 h'
      rw [← e, e1 z h] at this
      exact absurd this (hu _ (hO z h)).ne'
    · have := him0 z hz.1 h
      rw [e, e1 w h'] at this
      exact absurd this (hu _ (hO w h')).ne'
    · obtain ⟨r, Yh, h3, h4⟩ := hf z hz.1 h
      obtain ⟨r', Yh', h3', h4'⟩ := hf w hw.1 h'
      rw [e2 z r Yh hz.1 h h3, e2 w r' Yh' hw.1 h' h3'] at e
      by_contra hne
      obtain ⟨u, hu, u', hu', h5, h6⟩ := h3.cross h3' (fun h0 => hne (hP.inj hz hw (by
        rw [hreal z hz.1 h, hreal w hw.1 h', h0]))) e
      exact h5 (hi (h4 hu) (h4' hu') h6)
  · intro z hz
    rw [e1 z hz]
    exact hu _ (hO z hz)

/-- The lift in the chart. -/
theorem lft_ext {Pt : ℂ → ℂ} (hP : Rail P) (he : EqOn Pt (Y ∘ P) (box J 0 1)) (hO : ∀ z ∈ box J 0 1, P z ∈ O)
    (hOo : IsOpen O) (hd : DifferentiableOn ℂ Y O) (hlc : ContinuousOn l O) (hl : ∀ z ∈ O, IsArg (l z) (deriv Y z))
    (ha : Lft P a) (h0 : ∀ p : ℂ, p.re ∈ J → p.im = 0 → Tendsto l (𝓝[O] (((P p).re : ℝ) : ℂ)) (𝓝 0)) :
    Lft Pt fun z => l (P z) + a z where
  cont := (hlc.comp hP.diff.continuousOn hO).add ha.cont
  arg z hz := by
    have hbo : IsOpen (box J 0 1) := isOpen_box isOpen_J 0 1
    have h1 : Pt =ᶠ[𝓝 z] Y ∘ P := by filter_upwards [hbo.mem_nhds hz] with w hw using he hw
    rw [h1.deriv_eq, deriv_comp z (hd.differentiableAt (hOo.mem_nhds (hO z hz)))
      (hP.diff.differentiableAt (hbo.mem_nhds hz))]
    exact (hl _ (hO z hz)).mul (ha.arg z hz)
  rail x hx := by
    have h1 : P (x : ℂ) = (((P (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hP.real x (by simpa using hx) (by simp))
    have h2 : Tendsto P (𝓝[box J 0 1] (x : ℂ)) (𝓝[O] (((P (x : ℂ)).re : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hO z hz⟩
      rw [← h1]
      exact (hP.cont (x : ℂ) ⟨by simpa using hx, by simp⟩).mono box_tall
    simpa using ((h0 x (by simpa using hx) (by simp)).comp h2).add (ha.rail x hx)

end IGBlueprint.Lib.N11_1RepNear
