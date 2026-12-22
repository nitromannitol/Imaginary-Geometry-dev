import IGBlueprint.Lib.N13_3FinSys

/-!
# Node 13.3: the reference law

`bind_sym`: if the shared law of the exchange is symmetric for the reference law at every label, then so is its
mixture. `Q_step`: if a law has both conditional laws, then the exchange with the share `θ` is symmetric at almost
every label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace IGBlueprint.Lib.N13_3Fin

theorem mm {Y : Type} [MeasurableSpace Y] {f g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun y => f y * g y := hf.mul hg

theorem wd_mul {Y : Type} [MeasurableSpace Y] (m : Measure Y) {f g : Y → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) : (m.withDensity f).withDensity g = m.withDensity fun y => f y * g y :=
  (withDensity_mul m hf hg).symm

theorem wd_inv {Y : Type} [MeasurableSpace Y] {m : Measure Y} {r : Y → ℝ≥0∞} (hr : Measurable r)
    (h : ∀ᵐ y ∂m, r y ≠ 0 ∧ r y ≠ ⊤) : (m.withDensity r).withDensity (fun y => (r y)⁻¹) = m := by
  refine (wd_mul m hr hr.inv).trans ((withDensity_congr_ae (h.mono fun y hy => ?_)).trans withDensity_one)
  exact ENNReal.mul_inv_cancel hy.1 hy.2

namespace Sys

variable {X S E : Type} [MeasurableSpace X] [MeasurableSpace S] {T : Sys X S E} (h : T.Ok)
include h

/-- The law with the share, for a mixture of labels. -/
theorem θ_bind (μ : Measure X) [SFinite μ] {Λ : (X × S) × X → ℝ≥0∞} (hΛ : Measurable Λ) :
    ∫⁻ z, Λ z ∂(Sg T.ks T.kg (μ.bind T.kb)).withDensity T.θ =
      ∫⁻ x, ∫⁻ z, T.θ z * Λ z ∂Sg T.ks T.kg (T.kb x) ∂μ := by
  have := h.pb
  have := h.ps
  have := h.pg
  rw [wd_lint (mθ h) hΛ, Sg_bind _ _ (mm (mθ h) hΛ)]

theorem bind_sym {μ : Measure X} [SFinite μ] (hμ : ∀ᵐ x ∂μ, x ∈ T.X₀)
    (hs : ∀ x ∈ T.X₀, Sym ((Sg T.ks T.kg (T.kb x)).withDensity T.θ)) :
    Sym ((Sg T.ks T.kg (μ.bind T.kb)).withDensity T.θ) := fun Λ hΛ => by
  have hΛ' : Measurable fun z => Λ (sw z) := hΛ.comp measurable_sw
  rw [θ_bind h μ hΛ, θ_bind h μ hΛ']
  refine lintegral_congr_ae (hμ.mono fun x hx => ?_)
  have h1 := hs x hx Λ hΛ
  rwa [wd_lint (mθ h) hΛ, wd_lint (mθ h) hΛ'] at h1

/-- Functions of the label come out of the integral. -/
theorem sat_int {μ : Measure X} [SFinite μ] (hμ : ∀ᵐ x ∂μ, x ∈ T.X₀) {D : Set X} (hD : MeasurableSet D)
    (hs : ∀ x ∈ T.X₀, ∀ y ∈ T.X₀, T.e y = T.e x → (y ∈ D ↔ x ∈ D)) {Λ : X → ℝ≥0∞} (hΛ : Measurable Λ) :
    ∫⁻ y in D, Λ y ∂μ.bind T.kb = ∫⁻ x in D, ∫⁻ y, Λ y ∂T.kb x ∂μ := by
  rw [← lintegral_indicator hD, ← lintegral_indicator hD,
    Measure.lintegral_bind T.kb.aemeasurable (hΛ.indicator hD).aemeasurable]
  refine lintegral_congr_ae (hμ.mono fun x hx => ?_)
  by_cases hxD : x ∈ D
  · rw [indicator_of_mem hxD]
    exact lintegral_congr_ae ((h.hb x hx).mono fun y hy => indicator_of_mem ((hs x hx y hy.1 hy.2).2 hxD) _)
  · rw [indicator_of_notMem hxD, ← lintegral_zero (μ := T.kb x)]
    exact lintegral_congr_ae ((h.hb x hx).mono fun y hy =>
      indicator_of_notMem (fun hn => hxD ((hs x hx y hy.1 hy.2).1 hn)) _)

theorem inner_lint {μ : Measure X} [SFinite μ] {Λ : (X × S) × X → ℝ≥0∞} (hΛ : Measurable Λ) {c : X → ℝ≥0∞}
    (hc : Measurable c) : ∫⁻ z, c z.1.1 * Λ z ∂Sg T.ks T.kg μ =
      ∫⁻ x, c x * ∫⁻ s, ∫⁻ y, Λ ((x, s), y) ∂T.kg (x, s) ∂T.ks x ∂μ := by
  have := h.ps
  have := h.pg
  have h1 : Measurable fun z : (X × S) × X => c z.1.1 := hc.comp (measurable_fst.comp measurable_fst)
  rw [← wd_lint h1 hΛ, ← Sg_wd _ hc, Sg_lint _ hΛ, wd_lint hc (measurable_inner hΛ)]

variable {ν : Measure X}

/-- The law of the exchange, with the reference law. -/
theorem TT_eq [IsProbabilityMeasure ν] {f : X → ℝ≥0∞} (hf : Measurable f)
    (hν : ν = (ν.bind T.kb).withDensity f) : T.TT ν = ((Sg T.ks T.kg (ν.bind T.kb)).withDensity T.θ).withDensity
      fun z => f z.1.1 * (T.a z.1.1)⁻¹ * (T.l z + T.l (sw z)) * (T.q z.1)⁻¹ := by
  have := h.pb
  have := h.ps
  have := h.pg
  have m1 : Measurable fun z : (X × S) × X => f z.1.1 := hf.comp (measurable_fst.comp measurable_fst)
  have m2 : Measurable fun z : (X × S) × X => (T.a z.1.1)⁻¹ := (h.ma.comp (measurable_fst.comp measurable_fst)).inv
  have m3 : Measurable fun z => T.l z + T.l (sw z) := (ml h).add ((ml h).comp measurable_sw)
  have m4 : Measurable fun z : (X × S) × X => (T.q z.1)⁻¹ := ((mq h).comp measurable_fst).inv
  have e1 : T.TT ν = (Sg T.ks T.kg ((ν.bind T.kb).withDensity f)).withDensity
      fun z => T.b (z.2, z.1.2) * (T.q z.1)⁻¹ := by rw [← hν]; rfl
  rw [e1, Sg_wd _ hf, wd_mul _ m1 (mm (mb2 h) m4), wd_mul _ (mθ h) (mm (mm (mm m1 m2) m3) m4)]
  refine congrArg _ (funext fun z => ?_)
  show f z.1.1 * (T.b (z.2, z.1.2) * (T.q z.1)⁻¹) =
    T.a z.1.1 * T.b (z.2, z.1.2) * (T.l z + T.l (sw z))⁻¹ *
      (f z.1.1 * (T.a z.1.1)⁻¹ * (T.l z + T.l (sw z)) * (T.q z.1)⁻¹)
  calc _ = f z.1.1 * T.b (z.2, z.1.2) * (T.q z.1)⁻¹ * (T.a z.1.1 * (T.a z.1.1)⁻¹) *
        ((T.l z + T.l (sw z)) * (T.l z + T.l (sw z))⁻¹) := by
        rw [ENNReal.mul_inv_cancel (h.a0 _) (h.at' _), ENNReal.mul_inv_cancel (ls_pos h z) (ls_top h z)]; ring
    _ = _ := by ring

/-- The share is positive. -/
theorem ae_of_θ {m : Measure ((X × S) × X)} {p : (X × S) × X → Prop} (hp : ∀ᵐ z ∂m.withDensity T.θ, p z) :
    ∀ᵐ z ∂m, p z := by
  rw [ae_withDensity_iff (mθ h)] at hp
  exact hp.mono fun z hz => hz (θ_pos h z)

theorem fin_θ (μ : Measure X) [IsProbabilityMeasure μ] : IsFiniteMeasure ((Sg T.ks T.kg μ).withDensity T.θ) := by
  have := h.ps
  have := h.pg
  refine isFiniteMeasure_withDensity (ne_of_lt ((lintegral_mono (θ_le h)).trans_lt ?_))
  simp

/-- The total mass with shields is finite where the law has mass. -/
theorem q_fin [IsProbabilityMeasure ν] (hB : T.Bal ν) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hν : ν = (ν.bind T.kb).withDensity f) : ∀ᵐ z ∂Sg T.ks T.kg (ν.bind T.kb), f z.1.1 ≠ 0 → T.q z.1 < ⊤ := by
  have := h.pb
  have := h.ps
  have := h.pg
  have m1 : Measurable fun z : (X × S) × X => f z.1.1 := hf.comp (measurable_fst.comp measurable_fst)
  have h1 : ∀ᵐ z ∂Sg T.ks T.kg ν, T.q z.1 < ⊤ := by
    have h2 : Measurable fun z : (X × S) × X => T.q z.1 := (mq h).comp measurable_fst
    exact (Measure.ae_compProd_iff (measurableSet_lt h2 measurable_const)).2
      (hB.1.mono fun w hw => Filter.Eventually.of_forall fun _ => hw)
  have h3 : Sg T.ks T.kg ν = (Sg T.ks T.kg (ν.bind T.kb)).withDensity fun z => f z.1.1 := by
    rw [← Sg_wd _ hf, ← hν]
  rw [h3, ae_withDensity_iff m1] at h1
  exact h1

theorem q0_pos (x : X) : T.q0 x ≠ 0 := fun h0 => by
  have := h.pb
  obtain ⟨y, hy⟩ := ((lintegral_eq_zero_iff h.ma).1 h0).exists
  exact h.a0 _ hy

/-- The factor between the two exchange laws. -/
def rr (T : Sys X S E) (z : (X × S) × X) : ℝ≥0∞ := (T.q0 z.1.1)⁻¹ * (T.l z + T.l (sw z)) * (T.q z.1)⁻¹

theorem mrr : Measurable T.rr :=
  mm (mm ((mq0 h).comp (measurable_fst.comp measurable_fst)).inv ((ml h).add ((ml h).comp measurable_sw)))
    ((mq h).comp measurable_fst).inv

theorem rr_eq (z : (X × S) × X) : T.a z.1.1 * (T.q0 z.1.1)⁻¹ * (T.a z.1.1)⁻¹ * (T.l z + T.l (sw z)) * (T.q z.1)⁻¹ =
    T.rr z := by
  calc _ = (T.a z.1.1 * (T.a z.1.1)⁻¹) * ((T.q0 z.1.1)⁻¹ * (T.l z + T.l (sw z)) * (T.q z.1)⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (h.a0 _) (h.at' _), one_mul]; rfl

theorem rr_sw {z : (X × S) × X} (hz : T.W z) : T.rr (sw z) = T.rr z := by
  obtain ⟨h1, h2, h3⟩ := hz
  show (T.q0 z.2)⁻¹ * (T.l (sw z) + T.l z) * (T.q (z.2, z.1.2))⁻¹ = _
  rw [q0_eq h (h.g0 _ h2) (h.g0 _ h1) h3, q_eq h h2 h1 h3, add_comm (T.l (sw z))]
  rfl

theorem q0_bind (h0 : ∀ᵐ x ∂ν, x ∈ T.X₀) (hq : ∀ᵐ x ∂ν, T.q0 x < ⊤) : ∀ᵐ x ∂ν.bind T.kb, T.q0 x < ⊤ := by
  refine ae_bind (measurableSet_lt (mq0 h) measurable_const) ?_
  filter_upwards [h0, hq] with x hx hx2
  exact (h.hb x hx).mono fun y hy => by rwa [q0_eq h hy.1 hx hy.2]

/-- **The exchange for a law with both conditional laws.** -/
theorem Q_sym [IsProbabilityMeasure ν] (h0 : ∀ᵐ x ∂ν, x ∈ T.X₀) (hB : T.Bal ν) (hq : ∀ᵐ x ∂ν, T.q0 x < ⊤)
    (hν : ν = (ν.bind T.kb).withDensity fun x => T.a x * (T.q0 x)⁻¹) :
    Sym ((Sg T.ks T.kg (ν.bind T.kb)).withDensity T.θ) := by
  have := h.pb
  have := h.ps
  have := h.pg
  have hf : Measurable fun x => T.a x * (T.q0 x)⁻¹ := mm h.ma (mq0 h).inv
  have hX := bind_X₀ h h0
  have hq1 : ∀ᵐ z ∂Sg T.ks T.kg (ν.bind T.kb), T.q0 z.1.1 < ⊤ := by
    refine (Sg_ae _ ?_).2 ((q0_bind h h0 hq).mono fun x hx =>
      Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => hx)
    exact measurableSet_lt ((mq0 h).comp (measurable_fst.comp measurable_fst)) measurable_const
  have e1 : T.TT ν = ((Sg T.ks T.kg (ν.bind T.kb)).withDensity T.θ).withDensity T.rr :=
    (TT_eq h hf hν).trans (congrArg _ (funext (rr_eq h)))
  have good : ∀ᵐ z ∂(Sg T.ks T.kg (ν.bind T.kb)).withDensity T.θ, (T.rr z ≠ 0 ∧ T.rr z ≠ ⊤) ∧ T.W z := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [hq1, q_fin h hB hf hν, ae_W h hX] with z h1 h2 h3
    have h4 : T.q z.1 < ⊤ := h2 (mul_ne_zero (h.a0 _) (ENNReal.inv_ne_zero.2 h1.ne))
    exact ⟨⟨mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.2 h1.ne) (ls_pos h z)) (ENNReal.inv_ne_zero.2 h4.ne),
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (q0_pos h _)) (ls_top h z))
        (ENNReal.inv_ne_top.2 (q_pos h _))⟩, h3⟩
  have e3 := wd_inv (mrr h) (good.mono fun _ hz => hz.1)
  rw [← e1] at e3
  rw [← e3]
  refine (sym_TT h h0 hB).density (mrr h).inv ?_
  rw [e1]
  exact (withDensity_absolutelyContinuous _ _).ae_le (good.mono fun z hz => congrArg _ (rr_sw h hz.2))

/-- **The exchange at almost every label**, for one bounded test. -/
theorem Q_step [IsProbabilityMeasure ν] (h0 : ∀ᵐ x ∂ν, x ∈ T.X₀) (hB : T.Bal ν) (hq : ∀ᵐ x ∂ν, T.q0 x < ⊤)
    (hν : ν = (ν.bind T.kb).withDensity fun x => T.a x * (T.q0 x)⁻¹) {Φ : (X × S) × X → ℝ≥0∞} (hΦ : Measurable Φ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hb : ∀ z, Φ z ≤ C) : ∀ᵐ x ∂ν, ∫⁻ z, T.θ z * Φ z ∂Sg T.ks T.kg (T.kb x) =
      ∫⁻ z, T.θ z * Φ (sw z) ∂Sg T.ks T.kg (T.kb x) := by
  have := h.pb
  have := h.ps
  have := h.pg
  have hs := Q_sym h h0 hB hq hν
  have hX := bind_X₀ h h0
  have hΦ' : Measurable fun z => Φ (sw z) := hΦ.comp measurable_sw
  have mF : ∀ {Ψ : (X × S) × X → ℝ≥0∞}, Measurable Ψ →
      Measurable fun x => ∫⁻ z, T.θ z * Ψ z ∂Sg T.ks T.kg (T.kb x) := fun hΨ => measurable_Sg T.kb ((mθ h).mul hΨ)
  have key : ∀ D : Set X, MeasurableSet D → (∀ x ∈ T.X₀, ∀ y ∈ T.X₀, T.e y = T.e x → (y ∈ D ↔ x ∈ D)) →
      ∫⁻ x in D, ∫⁻ z, T.θ z * Φ z ∂Sg T.ks T.kg (T.kb x) ∂ν =
        ∫⁻ x in D, ∫⁻ z, T.θ z * Φ (sw z) ∂Sg T.ks T.kg (T.kb x) ∂ν := fun D hD hDs => by
    have m1 : Measurable (D.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hD
    have m0 : Measurable fun z : (X × S) × X => D.indicator (1 : X → ℝ≥0∞) z.1.1 :=
      m1.comp (measurable_fst.comp measurable_fst)
    have key2 : ∀ {Ψ : (X × S) × X → ℝ≥0∞}, Measurable Ψ →
        ∫⁻ x in D, ∫⁻ z, T.θ z * Ψ z ∂Sg T.ks T.kg (T.kb x) ∂ν =
          ∫⁻ z, D.indicator 1 z.1.1 * Ψ z ∂(Sg T.ks T.kg (ν.bind T.kb)).withDensity T.θ := fun {Ψ} hΨ => by
      have m2 : Measurable fun z => T.θ z * Ψ z := mm (mθ h) hΨ
      rw [wd_lint (mθ h) (mm m0 hΨ)]
      simp only [fun z => mul_left_comm (T.θ z) (D.indicator (1 : X → ℝ≥0∞) z.1.1) (Ψ z)]
      rw [inner_lint h m2 m1]
      simp only [fun x => Sg_lint (ks := T.ks) (kg := T.kg) (T.kb x) m2]
      rw [← sat_int h h0 hD hDs (measurable_inner m2), ← lintegral_indicator hD]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ D <;> simp [hx]
    rw [key2 hΦ, key2 hΦ', hs (fun z => D.indicator 1 z.1.1 * Φ z) (mm m0 hΦ)]
    have ac : (Sg T.ks T.kg (ν.bind T.kb)).withDensity T.θ ≪ _ := withDensity_absolutelyContinuous _ _
    refine lintegral_congr_ae (ac.ae_le ((ae_W h hX).mono fun z hz => ?_))
    show D.indicator (1 : X → ℝ≥0∞) z.2 * Φ (sw z) = D.indicator 1 z.1.1 * Φ (sw z)
    have h1 := hDs _ (h.g0 _ hz.1) _ (h.g0 _ hz.2.1) hz.2.2
    by_cases h2 : z.1.1 ∈ D
    · rw [indicator_of_mem h2, indicator_of_mem (h1.2 h2)]; rfl
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 (h1.1 h3)]
  have fin : ∀ {Ψ : (X × S) × X → ℝ≥0∞} (D : Set X), (∀ z, Ψ z ≤ C) →
      ∫⁻ x in D, ∫⁻ z, T.θ z * Ψ z ∂Sg T.ks T.kg (T.kb x) ∂ν ≠ ⊤ := fun {Ψ} D hΨ => by
    refine ne_of_lt (lt_of_le_of_lt (b := ∫⁻ x in D, ∫⁻ z, C ∂Sg T.ks T.kg (T.kb x) ∂ν) ?_ ?_)
    · refine lintegral_mono fun x => lintegral_mono fun z => ?_
      exact (mul_le_mul' (θ_le h z) (hΨ z)).trans (one_mul _).le
    · simp only [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top hC.lt_top (measure_lt_top _ _)
  have sat : ∀ (G H : X → ℝ≥0∞), (∀ x ∈ T.X₀, ∀ y ∈ T.X₀, T.e y = T.e x → G y = G x ∧ H y = H x) →
      ∀ x ∈ T.X₀, ∀ y ∈ T.X₀, T.e y = T.e x → (y ∈ {x | G x < H x} ↔ x ∈ {x | G x < H x}) :=
    fun G H hGH x hx y hy hxy => by simp only [mem_ofPred_eq, hGH x hx y hy hxy]
  refine ae_eq_of_order (mF hΦ) (mF hΦ')
    (key _ (measurableSet_lt (mF hΦ) (mF hΦ')) (sat _ _ fun x hx y hy hxy => ?_))
    (key _ (measurableSet_lt (mF hΦ') (mF hΦ)) (sat _ _ fun x hx y hy hxy => ?_)) (fin _ hb) (fin _ fun z => hb _)
  all_goals rw [h.eb y x hy hx hxy]; exact ⟨rfl, rfl⟩

end Sys

end IGBlueprint.Lib.N13_3Fin
