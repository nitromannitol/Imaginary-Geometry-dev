import Mathlib

/-!
# Helpers for 2.B4: exponential laws on `[0,∞)`, and the next point of a closed set

Deterministic facts only: scaling, tilting, memorylessness and the minimum of two exponential variables, and the elementary
properties of `t ↦ min (A ∩ [t,∞))`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Pf.S02_B4a

/-! ## The exponential law as a measure on `[0,∞)` -/

noncomputable def eps (lam : ℝ) : Measure ℝ≥0 := (expMeasure lam).map Real.toNNReal

theorem isProb {lam : ℝ} (h : 0 < lam) : IsProbabilityMeasure (eps lam) := by
  have := isProbabilityMeasure_expMeasure h
  exact (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).2 this

theorem expMeasure_eq (lam : ℝ) : expMeasure lam = volume.withDensity (exponentialPDF lam) := rfl

theorem measurable_pdf (lam : ℝ) : Measurable (exponentialPDF lam) :=
  (measurable_exponentialPDFReal lam).ennreal_ofReal

theorem integral_eps {lam : ℝ} (h : 0 < lam) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂eps lam = ∫ t in Ioi (0 : ℝ), lam * Real.exp (-(lam * t)) * f t.toNNReal := by
  rw [eps, integral_map measurable_real_toNNReal.aemeasurable hf.aestronglyMeasurable, expMeasure_eq,
    integral_withDensity_eq_integral_toReal_smul (measurable_pdf lam) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem (mem_Ici.2 ht), exponentialPDF_of_nonneg ht, smul_eq_mul,
      ENNReal.toReal_ofReal (by positivity)]
  · rw [indicator_of_notMem (by simpa using ht), exponentialPDF_of_neg (not_le.1 ht)]
    simp

theorem tilt {a mu : ℝ} (ha : 0 ≤ a) (hmu : 0 < mu) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    ∫ x : ℝ≥0, Real.exp (-(a * x)) * f x ∂eps mu = mu / (mu + a) * ∫ x, f x ∂eps (mu + a) := by
  have hma : 0 < mu + a := by linarith
  rw [integral_eps hmu (by fun_prop), integral_eps hma hf, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t (le_of_lt ht)
  have he : Real.exp (-((mu + a) * t)) = Real.exp (-(mu * t)) * Real.exp (-(a * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [ht', he]
  field_simp

theorem memoryless {lam : ℝ} (h : 0 < lam) (c : ℝ≥0) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    ∫ x, (Ioi c).indicator f x ∂eps lam = Real.exp (-(lam * c)) * ∫ u, f (c + u) ∂eps lam := by
  rw [integral_eps h (hf.indicator measurableSet_Ioi), integral_eps h (by fun_prop), ← integral_const_mul]
  have h1 : ∫ t in Ioi (0 : ℝ), lam * Real.exp (-(lam * t)) * (Ioi c).indicator f t.toNNReal
      = ∫ t in Ioi (c : ℝ), lam * Real.exp (-(lam * t)) * f t.toNNReal := by
    have hc : Ioi (c : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi c.coe_nonneg
    rw [← inter_eq_self_of_subset_right hc, ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    by_cases htc : (c : ℝ) < t
    · have : c < t.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 htc
      rw [indicator_of_mem (mem_Ioi.2 htc), indicator_of_mem (mem_Ioi.2 this)]
    · have : ¬ c < t.toNNReal := fun hh => htc (Real.lt_toNNReal_iff_coe_lt.1 hh)
      rw [indicator_of_notMem (show t ∉ Ioi (c : ℝ) from htc),
        indicator_of_notMem (show t.toNNReal ∉ Ioi c from this), mul_zero]
  have h2 : ∫ t in Ioi (0 : ℝ), lam * Real.exp (-(lam * (t + c))) * f (t + c).toNNReal
      = ∫ t in Ioi (c : ℝ), lam * Real.exp (-(lam * t)) * f t.toNNReal := by
    have hp : (fun t : ℝ => t + c) ⁻¹' Ioi (c : ℝ) = Ioi 0 := by
      ext t; simp
    rw [← hp]
    exact (measurePreserving_add_right volume (c : ℝ)).setIntegral_preimage_emb
      (Homeomorph.addRight (c : ℝ)).measurableEmbedding (fun t => lam * Real.exp (-(lam * t)) * f t.toNNReal) _
  rw [h1, ← h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have e1 : (t + (c : ℝ)).toNNReal = c + t.toNNReal := by
    rw [Real.toNNReal_add (le_of_lt ht) c.coe_nonneg, Real.toNNReal_coe, add_comm]
  have he : Real.exp (-(lam * (t + c))) = Real.exp (-(lam * c)) * Real.exp (-(lam * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [e1, he]
  ring

theorem scale {lam : ℝ} (h : 0 < lam) {c : ℝ≥0} (hc : 0 < c) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂eps (c * lam) = ∫ x, f (x / c) ∂eps lam := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [integral_eps (mul_pos hc' h) hf, integral_eps h (by fun_prop)]
  have h2 := integral_comp_mul_left_Ioi (fun u : ℝ => lam * Real.exp (-(lam * u)) * f (u.toNNReal / c)) 0 hc'
  rw [mul_zero, smul_eq_mul] at h2
  have h3 : ∫ u in Ioi (0 : ℝ), lam * Real.exp (-(lam * u)) * f (u.toNNReal / c)
      = (c : ℝ) * ∫ t in Ioi (0 : ℝ),
          lam * Real.exp (-(lam * ((c : ℝ) * t))) * f (((c : ℝ) * t).toNNReal / c) := by
    rw [h2, mul_inv_cancel_left₀ hc'.ne']
  rw [h3, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have e1 : ((c : ℝ) * t).toNNReal / c = t.toNNReal := by
    rw [Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe, mul_div_cancel_left₀ _ hc.ne']
  have e2 : lam * ((c : ℝ) * t) = (c : ℝ) * lam * t := by ring
  simp only [e1, e2]
  ring

theorem singleton_null {lam : ℝ} (x : ℝ≥0) : eps lam {x} = 0 := by
  rw [eps, Measure.map_apply measurable_real_toNNReal (measurableSet_singleton x)]
  have hac : expMeasure lam ≪ volume := by
    rw [expMeasure_eq]; exact withDensity_absolutelyContinuous _ _
  have hneg : expMeasure lam (Iio 0) = 0 := by
    rw [expMeasure_eq, withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  refine measure_mono_null (t := Iio (0 : ℝ) ∪ {0} ∪ {(x : ℝ)}) (fun t ht => ?_)
    (measure_union_null (measure_union_null hneg (hac Real.volume_singleton)) (hac Real.volume_singleton))
  rcases lt_trichotomy t 0 with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · refine Or.inr ?_
    have ht' : t.toNNReal = x := ht
    rw [← ht', Real.coe_toNNReal t h.le]
    rfl

theorem tail_Ici {lam : ℝ} (h : 0 < lam) (c : ℝ≥0) :
    ∫ x, (Ici c).indicator (fun _ => (1 : ℝ)) x ∂eps lam = Real.exp (-(lam * c)) := by
  have := isProb h
  have he : (Ici c).indicator (fun _ => (1 : ℝ)) =ᵐ[eps lam] (Ioi c).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (singleton_null (lam := lam) c)] with x hx
    have hx' : x ≠ c := hx
    by_cases h1 : c < x
    · rw [indicator_of_mem (mem_Ici.2 h1.le), indicator_of_mem (mem_Ioi.2 h1)]
    · rw [indicator_of_notMem (show x ∉ Ici c from fun h2 => h1 (lt_of_le_of_ne h2 (Ne.symm hx'))),
        indicator_of_notMem (show x ∉ Ioi c from h1)]
  rw [integral_congr_ae he, memoryless h c measurable_const]
  simp

theorem integrable_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (h : ∀ x, ‖f x‖ ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ h)

/-- The minimum of two independent exponential variables is exponential, with the sum of the rates. -/
theorem integral_min {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) {f : ℝ≥0 → ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    ∫ m, ∫ l, f (min l m) ∂eps lam ∂eps mu = ∫ x, f x ∂eps (lam + mu) := by
  have := isProb hl
  have := isProb hm
  have hsplit : ∀ m l : ℝ≥0, f (min l m) = (Ioi m).indicator (fun _ => (1 : ℝ)) l * f m + (Iic m).indicator f l := by
    intro m l
    by_cases hml : m < l
    · rw [indicator_of_mem (mem_Ioi.2 hml), indicator_of_notMem (by simpa using hml), min_eq_right hml.le]
      ring
    · rw [indicator_of_notMem (by simpa using hml), indicator_of_mem (mem_Iic.2 (not_lt.1 hml)),
        min_eq_left (not_lt.1 hml)]
      ring
  have hinner : ∀ m : ℝ≥0, ∫ l, f (min l m) ∂eps lam
      = Real.exp (-(lam * m)) * f m + ∫ l, (Iic m).indicator f l ∂eps lam := by
    intro m
    simp only [hsplit m]
    have i1 : Integrable (fun l => (Ioi m).indicator (fun _ => (1 : ℝ)) l * f m) (eps lam) :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).mul_const _
    have i2 : Integrable (fun l => (Iic m).indicator f l) (eps lam) :=
      (integrable_le_one hf hb).indicator measurableSet_Iic
    rw [integral_add i1 i2, integral_mul_const, memoryless hl m measurable_const]
    simp
  simp only [hinner]
  have hJ : Measurable (Function.uncurry fun m l : ℝ≥0 => (Iic m).indicator f l) := by
    have : (Function.uncurry fun m l : ℝ≥0 => (Iic m).indicator f l)
        = {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator (fun p => f p.2) := by
      ext p
      simp only [Function.uncurry, indicator_apply, mem_Iic, mem_setOf_eq]
    rw [this]
    exact (hf.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  have hJi : Integrable (Function.uncurry fun m l : ℝ≥0 => (Iic m).indicator f l) ((eps mu).prod (eps lam)) := by
    refine integrable_le_one hJ fun p => ?_
    exact (norm_indicator_le_norm_self _ _).trans (hb _)
  have i1 : Integrable (fun m : ℝ≥0 => Real.exp (-(lam * m)) * f m) (eps mu) := by
    refine integrable_le_one (by fun_prop) fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_one₀ ?_ (norm_nonneg _) (hb x)
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  have i2 : Integrable (fun m : ℝ≥0 => ∫ l, (Iic m).indicator f l ∂eps lam) (eps mu) := hJi.integral_prod_left
  rw [integral_add i1 i2, integral_integral_swap hJi]
  have h2 : ∀ l : ℝ≥0, ∫ m, (Iic m).indicator f l ∂eps mu = Real.exp (-(mu * l)) * f l := by
    intro l
    have : (fun m => (Iic m).indicator f l) = fun m => (Ici l).indicator (fun _ => (1 : ℝ)) m * f l := by
      funext m
      by_cases hlm : l ≤ m
      · rw [indicator_of_mem (mem_Iic.2 hlm), indicator_of_mem (mem_Ici.2 hlm), one_mul]
      · rw [indicator_of_notMem (by simpa using hlm), indicator_of_notMem (by simpa using hlm), zero_mul]
    rw [this, integral_mul_const, tail_Ici hm]
  simp only [h2]
  rw [tilt hl.le hm hf, tilt hm.le hl hf, add_comm mu lam, ← add_mul, ← add_div, add_comm mu lam,
    div_self (by positivity), one_mul]

/-! ## The next point of a closed set -/

/-- `min (A ∩ [t,∞))`; the same as `MoT.Lev.next`. -/
noncomputable def nx (A : Set ℝ≥0) (t : ℝ≥0) : ℝ≥0 := sInf (A ∩ Ici t)

structure Good (A : Set ℝ≥0) : Prop where
  closed : IsClosed A
  zero : (0 : ℝ≥0) ∈ A
  unbdd : ¬ BddAbove A

variable {A : Set ℝ≥0}

theorem ne (h : Good A) (t : ℝ≥0) : (A ∩ Ici t).Nonempty := by
  obtain ⟨x, hx, hlt⟩ := not_bddAbove_iff.1 h.unbdd t
  exact ⟨x, hx, hlt.le⟩

theorem nx_spec (h : Good A) (t : ℝ≥0) : nx A t ∈ A ∩ Ici t :=
  (h.closed.inter isClosed_Ici).csInf_mem (ne h t) (OrderBot.bddBelow _)

theorem nx_le {t x : ℝ≥0} (hx : x ∈ A) (ht : t ≤ x) : nx A t ≤ x :=
  csInf_le (OrderBot.bddBelow _) ⟨hx, ht⟩

theorem nx_zero (h : Good A) : nx A 0 = 0 := le_antisymm (nx_le h.zero le_rfl) zero_le

theorem nx_mono (h : Good A) {a b : ℝ≥0} (hab : a ≤ b) : nx A a ≤ nx A b :=
  nx_le (nx_spec h b).1 (hab.trans (nx_spec h b).2)

theorem nx_min (h : Good A) {l m : ℝ≥0} (hl : l ≤ nx A m) : nx A (min l m) = nx A l := by
  rcases le_total l m with hlm | hml
  · rw [min_eq_left hlm]
  · rw [min_eq_right hml]
    exact le_antisymm (nx_mono h hml) (nx_le (nx_spec h m).1 hl)

theorem nx_add (h : Good A) (T u : ℝ≥0) : nx A (T + u) = T + nx {t | T + t ∈ A} u := by
  have hB : IsClosed {t : ℝ≥0 | T + t ∈ A} := h.closed.preimage (by fun_prop)
  have hne : ({t : ℝ≥0 | T + t ∈ A} ∩ Ici u).Nonempty := by
    obtain ⟨x, hx, hxu'⟩ := ne h (T + u)
    have hxu : T + u ≤ x := hxu'
    have hTx : T ≤ x := le_self_add.trans hxu
    refine ⟨x - T, ?_, ?_⟩
    · show T + (x - T) ∈ A
      rwa [add_tsub_cancel_of_le hTx]
    · exact le_tsub_of_add_le_left hxu
  have hv : nx {t | T + t ∈ A} u ∈ {t : ℝ≥0 | T + t ∈ A} ∩ Ici u :=
    (hB.inter isClosed_Ici).csInf_mem hne (OrderBot.bddBelow _)
  refine le_antisymm (nx_le hv.1 (add_le_add le_rfl hv.2)) ?_
  have hw := nx_spec h (T + u)
  have hTw : T ≤ nx A (T + u) := le_self_add.trans hw.2
  have hmem : T + (nx A (T + u) - T) ∈ A := by
    rw [add_tsub_cancel_of_le hTw]; exact hw.1
  have h1 : nx {t | T + t ∈ A} u ≤ nx A (T + u) - T := nx_le hmem (le_tsub_of_add_le_left hw.2)
  calc T + nx {t | T + t ∈ A} u ≤ T + (nx A (T + u) - T) := add_le_add le_rfl h1
    _ = nx A (T + u) := add_tsub_cancel_of_le hTw

theorem nx_image (h : Good A) {c : ℝ≥0} (hc : 0 < c) (x : ℝ≥0) : nx ((fun t => c * t) '' A) x = c * nx A (x / c) := by
  have hv := nx_spec h (x / c)
  have hx : x ≤ c * nx A (x / c) := by
    have := mul_le_mul_right hv.2 c
    rwa [mul_div_cancel₀ x hc.ne'] at this
  refine le_antisymm (nx_le ⟨_, hv.1, rfl⟩ hx) (le_csInf ⟨_, ⟨_, hv.1, rfl⟩, hx⟩ ?_)
  rintro y ⟨⟨a, ha, rfl⟩, hxa⟩
  refine mul_le_mul_right (nx_le ha ?_) c
  rw [div_le_iff₀ hc, mul_comm]
  exact hxa

/-- Left continuity, along the dyadic points below `t`. -/
noncomputable def dy (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

theorem dy_le (n : ℕ) (t : ℝ≥0) : dy n t ≤ t := by
  rw [dy, div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

theorem tendsto_dy (t : ℝ≥0) : Tendsto (fun n => dy n t) atTop (𝓝 t) := by
  have h0 : Tendsto (fun n : ℕ => t - (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 (t - 0)) := by
    refine tendsto_const_nhds.sub ?_
    simp only [← inv_pow]
    exact NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_two)
  rw [tsub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => ?_) (fun n => dy_le n t)
  rw [tsub_le_iff_right]
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  have h3 : t * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one _
  have h4 : dy n t + (2 ^ n : ℝ≥0)⁻¹ = ((⌊t * 2 ^ n⌋₊ : ℝ≥0) + 1) / 2 ^ n := by
    rw [dy, add_div, one_div]
  rw [h4, le_div_iff₀ h2]
  exact h3.le

theorem tendsto_nx (h : Good A) (t : ℝ≥0) : Tendsto (fun n => nx A (dy n t)) atTop (𝓝 (nx A t)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (nx_mono h (dy_le n t)).trans_lt ha⟩
  rcases lt_or_ge a t with hat | hta
  · filter_upwards [(tendsto_dy t).eventually (eventually_gt_nhds hat)] with n hn
    exact hn.trans_le (nx_spec h _).2
  · have htA : t ∉ A := fun htA => absurd (ha.trans_le (nx_le htA le_rfl)) (not_lt.2 hta)
    have hopen : ∀ᶠ x in 𝓝 t, x ∉ A := h.closed.isOpen_compl.mem_nhds htA
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hopen ⟨0, pos_iff_ne_zero.2 fun h0 => htA (h0 ▸ h.zero)⟩
    filter_upwards [(tendsto_dy t).eventually (eventually_gt_nhds hl)] with n hn
    by_contra hcon
    have hle : nx A (dy n t) ≤ a := not_lt.1 hcon
    have hs := nx_spec h (dy n t)
    rcases le_or_gt (nx A (dy n t)) t with h1 | h1
    · exact hsub ⟨hn.trans_le hs.2, h1⟩ hs.1
    · exact absurd (ha.trans_le (nx_le hs.1 h1.le)) (not_lt.2 hle)

end MoT.Pf.S02_B4a
