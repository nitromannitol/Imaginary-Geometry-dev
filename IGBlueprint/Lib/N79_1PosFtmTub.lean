import IGBlueprint.Lib.N79_1PosFtmBnd
import IGBlueprint.Lib.N79_1PosFldCut
import IGBlueprint.Lib.N79_1PosLanWrd
import IGBlueprint.Lib.N80_3FinUnt
import IGBlueprint.Lib.N17_2Chart

/-! # `TubeMeanStep`: the argument of a tube, the inverse of its chart at the edges

`tub_arg`: the argument of any tube which fits is bounded in the narrower band by a constant which depends on the slope and the width only, and has the
limits of the word at the two true edges. The chart of the tube is the chart of the unit parallelogram, moved and dilated (`stripChart_unique`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Ftm

open IGBlueprint IGBlueprint.Lib.N4_5
open IGBlueprint.Lib.N79_1PosLan (Cht cban cht_of closure_band)
open IGBlueprint.Lib.N80_3Fin (spot spot_band chart_spot lift_spot local_spot hasDeriv_spot spot_inj par_tube)

/-! ### The inverse at the boundary -/

theorem inv_lim {f : SphereMap} (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {D : Set ℂ} {g : ℂ → ℂ}
    (hg : ∀ w ∈ D, g w ∈ H ∧ f (pt (g w)) = pt w) {x w₀ : ℂ} (hx : pt x ∈ closure half) (h : f (pt x) = pt w₀) :
    Tendsto g (𝓝[D] w₀) (𝓝[H] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨fun S hS => ?_, eventually_nhdsWithin_of_forall fun w hw => (hg w hw).1⟩
  obtain ⟨O, hOS, hO, hxO⟩ := _root_.mem_nhds_iff.1 hS
  have hO' : IsOpen (pt '' O) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hO
  have hK : IsCompact (closure half \ pt '' O) := isClosed_closure.isCompact.diff hO'
  have hcl : IsClosed (f '' (closure half \ pt '' O)) := (hK.image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have hn : pt w₀ ∉ f '' (closure half \ pt '' O) := by
    rintro ⟨p, hp, e⟩
    rw [← h] at e
    exact hp.2 (hi hp.1 hx e ▸ ⟨x, hxO, rfl⟩)
  have h1 : ∀ᶠ w : ℂ in 𝓝 w₀, pt w ∉ f '' (closure half \ pt '' O) :=
    OnePoint.continuous_coe.continuousAt.eventually (hcl.isOpen_compl.mem_nhds hn)
  show ∀ᶠ w in 𝓝[D] w₀, g w ∈ S
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwD
  obtain ⟨h2, h3⟩ := hg w hwD
  by_contra hS'
  refine hw ⟨pt (g w), ⟨subset_closure ⟨_, h2, rfl⟩, ?_⟩, h3⟩
  rintro ⟨z, hz, e⟩
  obtain rfl : z = g w := OnePoint.coe_injective e
  exact hS' (hOS hz)

variable {I : AnnularCut} {m : Bool → ℝ} {j : Bool} {η δ : ℝ} {f : SphereMap}

/-- The inverse coordinate of a chart of the band. -/
theorem inv_spec (h : Cht I m j δ f) :
    (∀ w ∈ band I m j δ, localCoord (InverseOn f half) w ∈ H ∧ f (pt (localCoord (InverseOn f half) w)) = pt w ∧
      localCoord f (localCoord (InverseOn f half) w) = w) ∧
    ∀ z ∈ H, localCoord f z ∈ band I m j δ ∧ localCoord (InverseOn f half) (localCoord f z) = z := by
  have hb := h.chart.1.1.2.2.1
  have h1 : ∀ w ∈ band I m j δ, localCoord (InverseOn f half) w ∈ H ∧ f (pt (localCoord (InverseOn f half) w)) = pt w := fun w hw => by
    have h2 : ∃ x, x ∈ half ∧ f x = pt w := hb.surjOn ⟨w, hw, rfl⟩
    have h3 : InverseOn f half (pt w) ∈ half ∧ f (InverseOn f half (pt w)) = pt w := Classical.epsilon_spec h2
    obtain ⟨⟨z, hz, e⟩, h5⟩ := h3
    have e1 : localCoord (InverseOn f half) w = z := by show value (InverseOn f half (pt w)) = z; rw [← e]; rfl
    rw [e1, e]; exact ⟨hz, h5⟩
  have h2 : ∀ w ∈ band I m j δ, localCoord f (localCoord (InverseOn f half) w) = w := fun w hw => by
    show value (f (pt _)) = w; rw [(h1 w hw).2]; rfl
  refine ⟨fun w hw => ⟨(h1 w hw).1, (h1 w hw).2, h2 w hw⟩, fun z hz => ?_⟩
  obtain ⟨w, hw, e⟩ := hb.mapsTo ⟨z, hz, rfl⟩
  have e1 : localCoord f z = w := by show value (f (pt z)) = w; rw [← e]; rfl
  rw [e1]
  refine ⟨hw, OnePoint.coe_injective (hb.injOn ⟨_, (h1 w hw).1, rfl⟩ ⟨z, hz, rfl⟩ ?_)⟩
  exact (h1 w hw).2.trans e

/-- A point of the frontier other than the goal is the value at a real point. -/
theorem real_param (h : Cht I m j δ f) {w : ℂ} (hw : w ∈ cban I m j δ) (hn : w ∉ band I m j δ)
    (hg : w ≠ (I.modulus : ℂ) + goal I m j * Complex.I) : ∃ x : ℝ, f (pt x) = pt w := by
  have hb := h.chart.1.1.2.2.1
  have h1 : pt w ∈ f '' closure half := by
    have h2 : IsClosed (f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn h.chart.1.2).isClosed
    have h3 : pt '' band I m j δ ⊆ f '' closure half := by rw [← hb.image_eq]; exact image_mono subset_closure
    have h4 := closure_minimal h3 h2
    rw [closure_band h.mod h.pos] at h4
    exact h4 ⟨w, hw, rfl⟩
  obtain ⟨p, hp, e⟩ := h1
  induction p using OnePoint.rec with
  | infty =>
    have h2 : f pole = pt w := e
    rw [h.chart.2.2] at h2
    exact absurd (OnePoint.coe_injective h2).symm hg
  | coe z =>
    have hz1 : 0 ≤ z.im := by
      have h1 : IsClosed ((pt '' {z : ℂ | z.im < 0})ᶜ) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
      have h2 : half ⊆ (pt '' {z : ℂ | z.im < 0})ᶜ := by
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
        obtain rfl : w = z := OnePoint.coe_injective e
        exact lt_asymm (show 0 < w.im from hz) hw
      by_contra hn
      exact closure_minimal h2 h1 hp ⟨z, not_le.1 hn, rfl⟩
    have hz2 : ¬ 0 < z.im := fun hz => by
      obtain ⟨u, hu, e'⟩ := hb.mapsTo ⟨z, hz, rfl⟩
      have : pt u = pt w := e'.trans e
      exact hn (OnePoint.coe_injective this ▸ hu)
    refine ⟨z.re, ?_⟩
    have : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simpa using le_antisymm hz1 (not_lt.1 hz2))
    rw [this]; exact e

/-! ### Comparison with the unit chart -/

theorem tub_move {p : PairParameters} (hI : 0 < I.modulus) (hη : 0 < η) {f₀ : SphereMap} {A₀ : ℂ → ℝ} {x₁ x₂ y₁ y₂ : ℝ}
    (h : Fine 1 0 (m j) (2 * η) f₀ A₀ x₁ x₂ y₁ y₂) {T : Tube} (hT : T.fits p I m η j) :
    ∃ l : ℝ, 0 < l ∧ (∀ z ∈ Hb, localCoord T.chart z = spot I j (localCoord f₀ (l * z))) ∧ ∀ z ∈ H, T.arg z = A₀ (l * z) := by
  have hC := cht_of hI hη hT
  have hc := chart_spot h.chord hI j
  have hinj : InjOn (atInfinity (spot I j) ∘ f₀) (closure half) := (spot_inj hI j).comp_injOn (Fine.injOn h)
  have e0 : atInfinity (spot I j) (pt (mid 0 (m j) 0)) = pt (mark I j * Complex.I) := by
    show pt (spot I j (mid 0 (m j) 0)) = _
    congr 1; unfold spot mid mark; simp
  have e1 : atInfinity (spot I j) (pt (mid 0 (m j) 1)) = pt ((I.modulus : ℂ) + goal I m j * Complex.I) := by
    show pt (spot I j (mid 0 (m j) 1)) = _
    congr 1
    have : goal I m j = mark I j + m j * I.modulus := rfl
    rw [this]; unfold spot mid mark; push_cast; ring
  rw [par_tube, spot_band hI, e0, e1] at hc
  obtain ⟨l, hl, he⟩ := IGBlueprint.Lib.N17_2Chart.stripChart_unique (by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e) ⟨hC.chart, hC.inj⟩ ⟨hc, hinj⟩
  have hreg := (reg_of h.chord (Fine.injOn h))
  have hlH : ∀ z ∈ H, (l : ℂ) * z ∈ H := fun z hz => by
    show 0 < ((l : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hl hz
  have hlb : ∀ z ∈ Hb, (l : ℂ) * z ∈ Hb := fun z hz => by
    show 0 ≤ ((l : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_nonneg hl.le hz
  have hF : ∀ z ∈ Hb, localCoord T.chart z = spot I j (localCoord f₀ (l * z)) := fun z hz => by
    show value (T.chart (pt z)) = _
    rw [he (pt_mem_closure_half hz)]
    show value (atInfinity (spot I j) (f₀ (pt (l * z)))) = _
    rw [← hreg.2 _ (hlb z hz)]; rfl
  refine ⟨l, hl, hF, ?_⟩
  -- both are arguments of the derivative with the same limit at 0
  have hder : ∀ z ∈ H, deriv (localCoord T.chart) z = (l * I.modulus : ℝ) * deriv (localCoord f₀) (l * z) := fun z hz => by
    have h1 := ((hreg.1.diff _ (hlH z hz)).differentiableAt (isOpen_QH.mem_nhds (hlH z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (l : ℂ) * z) (l : ℂ) z := by simpa using (hasDerivAt_id z).const_mul (l : ℂ)
    have h3 := ((h1.comp z h2).const_mul (I.modulus : ℂ)).add_const (((if j then I.force else I.driver : ℝ) : ℂ) * Complex.I)
    have h4 : localCoord T.chart =ᶠ[𝓝 z] fun z => (I.modulus : ℂ) * localCoord f₀ (l * z) + ((if j then I.force else I.driver : ℝ) : ℂ) * Complex.I := by
      filter_upwards [isOpen_QH.mem_nhds hz] with w hw using hF w (H_sub hw)
    rw [(h3.congr_of_eventuallyEq h4).deriv]; push_cast; ring
  have hd : ∀ z ∈ H, ∃ k : ℤ, T.arg z - A₀ (l * z) = k * (2 * π) := fun z hz => by
    have h1 := hT.2.1.2 z hz
    rw [hder z hz] at h1
    have h2 := h.lift.2 _ (hlH z hz)
    refine N79_2.argOf_sub h1 ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hl hI).ne') h2.1, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hl hI)]
    conv_lhs => rw [h2.2]
    push_cast; ring
  have hcm : Continuous fun z : ℂ => (l : ℂ) * z := by fun_prop
  have hcont : ContinuousOn (fun z => T.arg z - A₀ (l * z)) H := hT.2.1.1.sub (h.lift.1.comp hcm.continuousOn hlH)
  have h0 : Tendsto (fun z => T.arg z - A₀ (l * z)) (𝓝[H] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => (l : ℂ) * z) (𝓝[H] 0) (𝓝[H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hlH⟩
      have := hcm.tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have := hT.2.2.1.sub (h.start.comp h1)
    rwa [sub_self] at this
  intro z hz
  have h1 : Tendsto (fun z => T.arg z - A₀ (l * z)) (𝓝[H] 0) (𝓝 (T.arg z - A₀ (l * z))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using two_pi_const isPreconnected_QH hcont hd hz hw
  have := half_neBot 0
  rw [Complex.ofReal_zero] at this
  linarith [tendsto_nhds_unique h1 h0]

/-- **The argument of a tube.** -/
theorem tub_arg (m : Bool → ℝ) (j : Bool) (hη : 0 < η) : ∃ C : ℝ, ∀ (p : PairParameters) (I : AnnularCut), 0 < I.modulus → ∀ T : Tube, T.fits p I m η j →
    (∀ z ∈ H, localCoord T.chart z ∈ band I m j (15 / 8 * η) → |T.arg z| ≤ C) ∧ ∃ E : Set ℝ, E.Finite ∧
      (∀ x ∉ E, (localCoord T.chart x).re = 0 → Tendsto T.arg (𝓝[H] (x : ℂ)) (𝓝 (-(π / 2)))) ∧
      ∀ x ∉ E, (localCoord T.chart x).re = I.modulus → Tendsto T.arg (𝓝[H] (x : ℂ)) (𝓝 (if 0 < x then π / 2 else -(3 * π / 2))) := by
  obtain ⟨f₀, A₀, x₁, x₂, y₁, y₂, h⟩ := par_chart one_pos (show 0 < 2 * η by linarith) 0 (m j)
  obtain ⟨C, hC⟩ := Fine.arg_bound (b' := 15 / 8 * η) h (by linarith)
  refine ⟨C, fun p I hI T hT => ?_⟩
  obtain ⟨l, hl, hF, hA⟩ := tub_move hI hη h hT
  have hre : ∀ x : ℝ, (localCoord T.chart x).re = I.modulus * (localCoord f₀ ((l * x : ℝ) : ℂ)).re := fun x => by
    rw [hF x (by simp)]; unfold spot; push_cast; simp
  have hlim : ∀ (x : ℝ) (L : ℝ), Tendsto A₀ (𝓝[H] ((l * x : ℝ) : ℂ)) (𝓝 L) → Tendsto T.arg (𝓝[H] (x : ℂ)) (𝓝 L) := fun x L hL => by
    have h1 : Tendsto (fun z : ℂ => (l : ℂ) * z) (𝓝[H] (x : ℂ)) (𝓝[H] ((l * x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
      · have : Continuous fun z : ℂ => (l : ℂ) * z := by fun_prop
        have := this.tendsto (x : ℂ)
        rw [← Complex.ofReal_mul] at this; exact this.mono_left nhdsWithin_le_nhds
      · show 0 < ((l : ℂ) * z).im
        rw [Complex.im_ofReal_mul]; exact mul_pos hl hz
    refine (hL.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hA z hz).symm
  refine ⟨fun z hz hb => ?_, (fun x : ℝ => l * x) ⁻¹' ends x₁ x₂ y₁ y₂, ends_finite.preimage (mul_right_injective₀ hl.ne').injOn, fun x hx h0 => ?_, fun x hx h0 => ?_⟩
  · rw [hA z hz]
    refine hC _ (by show 0 < ((l : ℂ) * z).im; rw [Complex.im_ofReal_mul]; exact mul_pos hl hz) ?_
    rw [hF z (H_sub hz), ← spot_band hI, ← par_tube] at hb
    obtain ⟨w, hw, e⟩ := hb
    have : w = localCoord f₀ (l * z) := by
      unfold spot at e
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hI.ne') (add_right_cancel e)
    rwa [← this]
  · rw [hre, mul_eq_zero, or_iff_right hI.ne'] at h0
    exact hlim x _ (Fine.left_lim h (Fine.of_left h one_pos hx h0))
  · rw [hre] at h0
    have h1 : (localCoord f₀ ((l * x : ℝ) : ℂ)).re = 1 := mul_left_cancel₀ hI.ne' (h0.trans (mul_one _).symm)
    have h2 := hlim x _ (Fine.right_arg h one_pos hx h1)
    have h3 : (0 < l * x) ↔ 0 < x := mul_pos_iff_of_pos_left hl
    simpa only [h3] using h2

end IGBlueprint.Lib.N79_1Pos.Ftm
