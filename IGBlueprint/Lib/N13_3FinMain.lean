import IGBlueprint.Lib.N13_3FinQ

/-!
# Node 13.3: uniqueness of the law with the two conditional laws

`main`: if the exchange with the share `θ` is symmetric at every label, then a law with the conditional law `Bal` has
the conditional law with density `a` given the label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace IGBlueprint.Lib.N13_3Fin.Sys

variable {X S E : Type} [MeasurableSpace X] [MeasurableSpace S] {T : Sys X S E} (h : T.Ok)
include h

variable {ν : Measure X}

/-- The law is absolutely continuous with respect to its mixture. -/
theorem ac_bind [IsProbabilityMeasure ν] (h0 : ∀ᵐ x ∂ν, x ∈ T.X₀) (hB : T.Bal ν) : ν ≪ ν.bind T.kb := by
  have := h.pb
  have := h.ps
  have := h.pg
  refine Measure.AbsolutelyContinuous.mk fun N hN h1 => ?_
  have m1 : Measurable fun w : X × S => N.indicator (1 : X → ℝ≥0∞) w.1 :=
    (measurable_one.indicator hN).comp measurable_fst
  have h2 := hB.2 _ m1
  have h3 : ∫⁻ w, N.indicator (1 : X → ℝ≥0∞) w.1 ∂ν ⊗ₘ T.ks = ν N := by
    rw [Measure.lintegral_compProd m1]
    simp only [lintegral_const, measure_univ, mul_one]
    exact lintegral_indicator_one hN
  rw [← h3, h2]
  have h4 : ∀ᵐ x ∂ν, T.kb x N = 0 := by
    rw [Measure.bind_apply hN T.kb.aemeasurable, lintegral_eq_zero_iff (T.kb.measurable_coe hN)] at h1
    exact h1
  have h5 : ∀ᵐ w ∂ν ⊗ₘ T.ks, T.kb w.1 N = 0 := by
    refine (Measure.ae_compProd_iff ?_).2 (h4.mono fun x hx => Filter.Eventually.of_forall fun _ => hx)
    exact ((T.kb.measurable_coe hN).comp measurable_fst) (measurableSet_singleton 0)
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [h5, ae_Gd h h0] with w h6 h7
  have h8 := h.dm w h7 h6
  have h9 : ∫⁻ y, T.b (y, w.2) * N.indicator (1 : X → ℝ≥0∞) y ∂T.kg w = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    have h10 : ∀ᵐ y ∂T.kg w, y ∉ N := measure_eq_zero_iff_ae_notMem.1 h8
    filter_upwards [h10] with y hy
    rw [indicator_of_notMem hy, mul_zero]
  show (T.q w)⁻¹ * ∫⁻ y, T.b (y, w.2) * N.indicator (1 : X → ℝ≥0∞) y ∂T.kg w = 0
  rw [h9, mul_zero]

/-- The two points have the same weight. -/
theorem same_weight [IsProbabilityMeasure ν] (h0 : ∀ᵐ x ∂ν, x ∈ T.X₀) (hB : T.Bal ν)
    (hs : ∀ x ∈ T.X₀, Sym ((Sg T.ks T.kg (T.kb x)).withDensity T.θ)) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hν : ν = (ν.bind T.kb).withDensity f) :
    ∀ᵐ z ∂Sg T.ks T.kg (ν.bind T.kb), f z.1.1 * (T.a z.1.1)⁻¹ = f z.2 * (T.a z.2)⁻¹ := by
  have := h.pb
  have := h.ps
  have := h.pg
  have hm := bind_sym h h0 hs
  have := fin_θ h (ν.bind T.kb)
  have m1 : Measurable fun z : (X × S) × X => f z.1.1 := hf.comp (measurable_fst.comp measurable_fst)
  have m2 : Measurable fun z : (X × S) × X => (T.a z.1.1)⁻¹ := (h.ma.comp (measurable_fst.comp measurable_fst)).inv
  have m3 : Measurable fun z => T.l z + T.l (sw z) := (ml h).add ((ml h).comp measurable_sw)
  have m4 : Measurable fun z : (X × S) × X => T.q z.1 := (mq h).comp measurable_fst
  have h1 := sym_TT h h0 hB
  rw [TT_eq h hf hν] at h1
  have h2 := hm.unique (mm (mm (mm m1 m2) m3) m4.inv) h1
  have h3 := q_fin h hB hf hν
  have h4 : ∀ᵐ z ∂(Sg T.ks T.kg (ν.bind T.kb)).withDensity T.θ, f z.1.1 = 0 ∨ T.q z.1 < ⊤ :=
    (withDensity_absolutelyContinuous _ _).ae_le (h3.mono fun z hz => or_iff_not_imp_left.2 hz)
  have h5 := hm.ae (p := fun z => f z.1.1 = 0 ∨ T.q z.1 < ⊤)
    ((m1 (measurableSet_singleton 0)).union (measurableSet_lt m4 measurable_const)) h4
  filter_upwards [ae_of_θ h h2, ae_of_θ h h4, ae_of_θ h h5, ae_W h (bind_X₀ h h0)] with z a1 a2 a3 a4
  replace a1 : f z.1.1 * (T.a z.1.1)⁻¹ * (T.l z + T.l (sw z)) * (T.q z.1)⁻¹ =
    f z.2 * (T.a z.2)⁻¹ * (T.l (sw z) + T.l z) * (T.q (z.2, z.1.2))⁻¹ := a1
  replace a3 : f z.2 = 0 ∨ T.q (z.2, z.1.2) < ⊤ := a3
  rw [q_eq h a4.2.1 a4.1 a4.2.2] at a1 a3
  rcases a2 with a2 | a2
  · rcases a3 with a3 | a3
    · rw [a2, a3, zero_mul, zero_mul]
    · rw [add_comm (T.l (sw z)), mul_assoc, mul_assoc (f z.2 * _)] at a1
      exact (ENNReal.mul_left_inj (mul_ne_zero (ls_pos h z) (ENNReal.inv_ne_zero.2 a3.ne))
        (ENNReal.mul_ne_top (ls_top h z) (ENNReal.inv_ne_top.2 (q_pos h _)))).1 a1
  · rw [add_comm (T.l (sw z)), mul_assoc, mul_assoc (f z.2 * _)] at a1
    exact (ENNReal.mul_left_inj (mul_ne_zero (ls_pos h z) (ENNReal.inv_ne_zero.2 a2.ne))
      (ENNReal.mul_ne_top (ls_top h z) (ENNReal.inv_ne_top.2 (q_pos h _)))).1 a1

/-- A weight that is the same for the two points is constant at every label. -/
theorem const_weight {x₀ : X} (hx : x₀ ∈ T.X₀) {g : X → ℝ≥0∞} (hg : Measurable g)
    (h1 : ∀ᵐ z ∂Sg T.ks T.kg (T.kb x₀), g z.1.1 = g z.2) : ∃ c, ∀ᵐ x ∂T.kb x₀, g x = c := by
  have := h.pb
  have := h.ps
  have := h.pg
  have h2 := (Sg_ae _ (measurableSet_eq_fun (hg.comp (measurable_fst.comp measurable_fst))
    (hg.comp measurable_snd))).1 h1
  have h3 : ∀ᵐ x ∂T.kb x₀, (x ∈ T.X₀ ∧ T.e x = T.e x₀) ∧ ∀ᵐ s ∂T.ks x, ∀ᵐ y ∂T.kg (x, s), g x = g y :=
    (h.hb x₀ hx).and h2
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := h3.exists
  refine ⟨g x, h3.mono fun y hy => ?_⟩
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
  obtain ⟨μ, hμ, ac1, ac2⟩ := h.ov x y hx1 hy1 (hx2.trans hy2.symm)
  have b1 : ∀ᵐ s ∂μ, ∀ᵐ w ∂T.kg (x, s), g x = g w := ac1.ae_le hx3
  have b2 : ∀ᵐ s ∂μ, ∀ᵐ w ∂T.kg (y, s), g y = g w := ac2.ae_le hy3
  have b3 : ∀ᵐ s ∂μ, (x, s) ∈ T.Gd := ac1.ae_le (h.hs x hx1)
  have b4 : ∀ᵐ s ∂μ, (y, s) ∈ T.Gd := ac2.ae_le (h.hs y hy1)
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := (b1.and (b2.and (b3.and b4))).exists
  rw [h.eg x y s hs3 hs4 (hx2.trans hy2.symm)] at hs1
  obtain ⟨w, hw1, hw2⟩ := (hs1.and hs2).exists
  exact hw2.trans hw1.symm

/-- **Uniqueness.** -/
theorem main [IsProbabilityMeasure ν] (h0 : ∀ᵐ x ∂ν, x ∈ T.X₀) (hB : T.Bal ν)
    (hs : ∀ x ∈ T.X₀, Sym ((Sg T.ks T.kg (T.kb x)).withDensity T.θ)) :
    (∀ᵐ x ∂ν, T.q0 x < ⊤) ∧ ν = (ν.bind T.kb).withDensity fun x => T.a x * (T.q0 x)⁻¹ := by
  have := h.pb
  have := h.ps
  have := h.pg
  set f := ν.rnDeriv (ν.bind T.kb) with hfd
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hν : ν = (ν.bind T.kb).withDensity f := (Measure.withDensity_rnDeriv_eq _ _ (ac_bind h h0 hB)).symm
  have h1 := Sg_ae_bind ν T.kb (measurableSet_eq_fun
    ((mm hf h.ma.inv).comp (measurable_fst.comp measurable_fst)) ((mm hf h.ma.inv).comp measurable_snd))
    (same_weight h h0 hB hs hf hν)
  have mI : Measurable fun x => ∫⁻ y, f y ∂T.kb x := hf.lintegral_kernel
  have h2 : ∀ᵐ x ∂ν, ∫⁻ y, f y ∂T.kb x = 1 := by
    have key : ∀ D : Set X, MeasurableSet D → (∀ x ∈ T.X₀, ∀ y ∈ T.X₀, T.e y = T.e x → (y ∈ D ↔ x ∈ D)) →
        ∫⁻ x in D, ∫⁻ y, f y ∂T.kb x ∂ν = ∫⁻ _ in D, 1 ∂ν := fun D hD hDs => by
      rw [← sat_int h h0 hD hDs hf, setLIntegral_one]
      conv_rhs => rw [hν, withDensity_apply _ hD]
    have sat : ∀ x ∈ T.X₀, ∀ y ∈ T.X₀, T.e y = T.e x → T.kb y = T.kb x := fun x hx y hy hxy => h.eb y x hy hx hxy
    have k1 := key _ (measurableSet_lt mI measurable_const) (fun x hx y hy hxy => by
      show ∫⁻ w, f w ∂T.kb y < 1 ↔ ∫⁻ w, f w ∂T.kb x < 1
      rw [sat x hx y hy hxy])
    have k2 := key _ (measurableSet_lt measurable_const mI) (fun x hx y hy hxy => by
      show 1 < ∫⁻ w, f w ∂T.kb y ↔ 1 < ∫⁻ w, f w ∂T.kb x
      rw [sat x hx y hy hxy])
    refine ae_eq_of_order mI measurable_const k1 k2 (ne_of_eq_of_ne k1 ?_) ?_
    all_goals rw [setLIntegral_one]; exact measure_ne_top _ _
  have h3 : ∀ᵐ x ∂ν, T.q0 x < ⊤ ∧ ∀ᵐ y ∂T.kb x, f y = T.a y * (T.q0 y)⁻¹ := by
    filter_upwards [h0, h1, h2] with x hx a1 a2
    obtain ⟨c, hc⟩ := const_weight h hx (mm hf h.ma.inv) a1
    have a3 : ∀ᵐ y ∂T.kb x, f y = c * T.a y := hc.mono fun y hy => by
      rw [← hy]
      show f y = f y * (T.a y)⁻¹ * T.a y
      rw [mul_assoc, ENNReal.inv_mul_cancel (h.a0 _) (h.at' _), mul_one]
    have a4 : c * T.q0 x = 1 := by
      rw [← a2, lintegral_congr_ae a3, lintegral_const_mul _ h.ma]; rfl
    have a5 : T.q0 x ≠ ⊤ := fun ht => by
      rw [ht] at a4
      rcases eq_or_ne c 0 with rfl | hc0
      · simp at a4
      · rw [ENNReal.mul_top hc0] at a4; exact ENNReal.top_ne_one a4
    refine ⟨a5.lt_top, ?_⟩
    filter_upwards [a3, h.hb x hx] with y a6 a7
    rw [a6, q0_eq h a7.1 hx a7.2, mul_comm, ENNReal.eq_inv_of_mul_eq_one_left a4]
  refine ⟨h3.mono fun _ hx => hx.1, hν.trans (withDensity_congr_ae ?_)⟩
  exact ae_bind (measurableSet_eq_fun hf (mm h.ma (mq0 h).inv)) (h3.mono fun _ hx => hx.2)

end IGBlueprint.Lib.N13_3Fin.Sys
