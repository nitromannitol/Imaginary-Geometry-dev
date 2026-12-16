import IGBlueprint.Lib.N1_1DilStage
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 1.1, step 4: the log-gap does not see the scale (IG.tex 298-301)

The s-clock read in capacity time, `sT E x c T = ∫_0^T dt / X_t²` with `X = V − W`, and the
log-gap `Y_σ = log (|X_{T(σ)}| / x)` at the inverse `T(σ)` of the s-clock:
* `gapR_map_dilation`: `X'_t = k X_{t/k²}` for the curve `c.map (dilation k)` and mark `k x`;
* `sT_map_dilation`: `sT' (k² T) = sT T` (change of variables `t = k² s`);
* `sclk_eq_sT`: the curve-time s-clock of report 02994 is `sT` at the capacity reached;
* `sInvT_map_dilation`: `T'(σ) = k² T(σ)`;
* **`logGap_map_dilation`**: `Y' = Y`, pathwise;
* **`map_logGap_eq`**: under `inChart (dilation k) (F x) = F (k x)`, the law of any measurable
  reading of the log-gap is the same at `x` and at `k x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Pointwise

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

theorem toNNReal_div_sq {k : ℝ≥0} (hk : 0 < k) (t : ℝ) :
    t.toNNReal / k ^ 2 = (t / (k : ℝ) ^ 2).toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal', Real.coe_toNNReal']
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by have : (0 : ℝ) < k := hk; positivity
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, zero_div, max_eq_right (by rw [div_le_iff₀ hk2, zero_mul]; exact h)]
  · rw [max_eq_left h, max_eq_left (div_nonneg h hk2.le)]

section Dil

variable {E : Set Curve} {c : Curve} {k : ℝ≥0} (hk : 0 < k) (hc : c ∈ E) (hg : GoodD c)
  (hcd : c.map (dilation k) ∈ E) (hgd : GoodD (c.map (dilation k)))
include hk hc hg hcd hgd

/-- **The gap of the dilated stage**: `X'_t = k X_{t/k²}`. -/
theorem gapR_map_dilation (x t : ℝ) :
    gapR E (k * x) (c.map (dilation k)) t = k * gapR E x c (t / (k : ℝ) ^ 2) := by
  unfold gapR
  rw [VE_map_dilation hk hc hg hcd hgd x, WE_map_dilation hk hc hg hcd hgd, toNNReal_div_sq hk,
    mul_sub]

theorem sDen_map_dilation (x t : ℝ) :
    sDen E (k * x) (c.map (dilation k)) t =
      (ENNReal.ofReal ((k : ℝ) ^ 2))⁻¹ * sDen E x c (t / (k : ℝ) ^ 2) := by
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by have : (0 : ℝ) < k := hk; positivity
  unfold sDen
  rw [gapR_map_dilation hk hc hg hcd hgd, mul_pow, ENNReal.ofReal_mul hk2.le,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hk2).ne') (Or.inl ENNReal.ofReal_ne_top)]

end Dil

theorem measurable_sDen (E : Set Curve) (x : ℝ) (c : Curve) : Measurable (sDen E x c) :=
  (ENNReal.measurable_ofReal.comp ((continuous_gapR E x c).pow 2).measurable).inv

/-- **The s-clock in capacity time**: `∫_0^T dt / X_t²`. -/
def sT (E : Set Curve) (x : ℝ) (c : Curve) (T : ℝ) : ℝ≥0∞ := ∫⁻ t in Ico 0 T, sDen E x c t

theorem sT_mono (E : Set Curve) (x : ℝ) (c : Curve) : Monotone (sT E x c) := fun _ _ h =>
  lintegral_mono_set (Ico_subset_Ico_right h)

/-- The curve-time s-clock is the capacity-time s-clock at the capacity reached. -/
theorem sclk_eq_sT (E : Set Curve) (x : ℝ) (c : Curve) {u : ℝ} (hu : u < 1) :
    sclk E x c u = sT E x c (capClock (cf c) (u / (1 - u))) := by
  unfold sclk sT
  congr 2
  ext t
  simp only [capSet, capU, if_pos hu, mem_setOf_eq, mem_Ico]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).1 h⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).2 h⟩

section Dil2

variable {E : Set Curve} {c : Curve} {k : ℝ≥0} (hk : 0 < k) (hc : c ∈ E) (hg : GoodD c)
  (hcd : c.map (dilation k) ∈ E) (hgd : GoodD (c.map (dilation k)))
include hk hc hg hcd hgd

/-- **The s-clock does not see the scale**: `sT' (k² T) = sT T`. -/
theorem sT_map_dilation (x T : ℝ) :
    sT E (k * x) (c.map (dilation k)) ((k : ℝ) ^ 2 * T) = sT E x c T := by
  set a : ℝ := (k : ℝ) ^ 2 with hadef
  have ha : 0 < a := by have : (0 : ℝ) < k := hk; positivity
  unfold sT
  have e : (fun t => sDen E (k * x) (c.map (dilation k)) t) =
      fun t => (ENNReal.ofReal a)⁻¹ * sDen E x c (t / a) :=
    funext fun t => sDen_map_dilation hk hc hg hcd hgd x t
  rw [e]
  have hm : Measurable fun t => (ENNReal.ofReal a)⁻¹ * sDen E x c (t / a) :=
    measurable_const.mul ((measurable_sDen E x c).comp (measurable_id.div_const a))
  conv_lhs => rw [← Real.smul_map_volume_mul_left ha.ne']
  rw [Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_map measurableSet_Ico hm (measurable_const_mul a)]
  have hpre : (fun s => a * s) ⁻¹' Ico 0 (a * T) = Ico 0 T := by
    ext s
    simp only [mem_preimage, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by positivity, by nlinarith⟩
  rw [hpre]
  have e2 : ∀ s, (ENNReal.ofReal a)⁻¹ * sDen E x c (a * s / a) =
      (ENNReal.ofReal a)⁻¹ * sDen E x c s := fun s => by rw [mul_div_cancel_left₀ _ ha.ne']
  simp only [e2]
  rw [lintegral_const_mul _ (measurable_sDen E x c), smul_eq_mul, ← mul_assoc, abs_of_pos ha,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top, one_mul]

end Dil2

/-- The inverse of the s-clock in capacity time. -/
def sInvT (E : Set Curve) (x : ℝ) (c : Curve) (σ : ℝ≥0∞) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ σ ≤ sT E x c T}

/-- **The log-gap** at s-time `σ`. -/
def logGap (E : Set Curve) (x : ℝ) (c : Curve) (σ : ℝ≥0∞) : ℝ :=
  Real.log (|gapR E x c (sInvT E x c σ)| / x)

section Dil3

variable {E : Set Curve} {c : Curve} {k : ℝ≥0} (hk : 0 < k) (hc : c ∈ E) (hg : GoodD c)
  (hcd : c.map (dilation k) ∈ E) (hgd : GoodD (c.map (dilation k)))
include hk hc hg hcd hgd

theorem sInvT_map_dilation (x : ℝ) (σ : ℝ≥0∞) :
    sInvT E (k * x) (c.map (dilation k)) σ = (k : ℝ) ^ 2 * sInvT E x c σ := by
  set a : ℝ := (k : ℝ) ^ 2 with hadef
  have ha : 0 < a := by have : (0 : ℝ) < k := hk; positivity
  unfold sInvT
  have hset : {T : ℝ | 0 ≤ T ∧ σ ≤ sT E (k * x) (c.map (dilation k)) T} =
      a • {T : ℝ | 0 ≤ T ∧ σ ≤ sT E x c T} := by
    ext T'
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨T' / a, ⟨div_nonneg h0 ha.le, ?_⟩, ?_⟩
      · rw [← sT_map_dilation hk hc hg hcd hgd x, ← hadef, mul_div_cancel₀ _ ha.ne']
        exact h
      · show a * (T' / a) = T'
        rw [mul_div_cancel₀ _ ha.ne']
    · rintro ⟨T, ⟨h0, h⟩, rfl⟩
      refine ⟨smul_nonneg ha.le h0, ?_⟩
      show σ ≤ sT E (k * x) (c.map (dilation k)) (a * T)
      rw [sT_map_dilation hk hc hg hcd hgd x]
      exact h
  rw [hset, Real.sInf_smul_of_nonneg ha.le]
  rfl

/-- **The log-gap does not see the scale**: `Y' = Y` for the curve `c.map (dilation k)` started at
`k x`. -/
theorem logGap_map_dilation (x : ℝ) (σ : ℝ≥0∞) :
    logGap E (k * x) (c.map (dilation k)) σ = logGap E x c σ := by
  have hk' : (0 : ℝ) < k := hk
  unfold logGap
  rw [sInvT_map_dilation hk hc hg hcd hgd, gapR_map_dilation hk hc hg hcd hgd,
    mul_div_cancel_left₀ _ (by positivity : ((k : ℝ) ^ 2) ≠ 0), abs_mul, abs_of_pos hk',
    mul_div_mul_left _ _ hk'.ne']

end Dil3

/-- **The law of the log-gap does not see the scale.** If `inChart (dilation k) μ = μ'`, almost
every curve of `μ` and its dilate are good driven curves of `E`, and `Φ` reads the log-gap path
measurably, then the laws of `Φ (logGap E (k x) ·)` under `μ'` and of `Φ (logGap E x ·)` under `μ`
agree. -/
theorem map_logGap_eq {E : Set Curve} {μ μ' : Measure Curve} {k : ℝ≥0} (hk : 0 < k) {x : ℝ}
    (hμ : inChart (dilation k) μ = μ')
    (hgood : ∀ᵐ c ∂μ, c ∈ E ∧ GoodD c ∧ c.map (dilation k) ∈ E ∧ GoodD (c.map (dilation k)))
    {β : Type*} [MeasurableSpace β] {Φ : (ℝ≥0∞ → ℝ) → β}
    (hΦ : AEMeasurable (fun c => Φ (logGap E (k * x) c)) μ') :
    μ'.map (fun c => Φ (logGap E (k * x) c)) = μ.map (fun c => Φ (logGap E x c)) := by
  have hm : AEMeasurable (fun c : Curve => c.map (dilation k)) μ :=
    N17_2Chart.aemeasurable_map isCompact_univ
      (continuous_dilation' (k := (k : ℝ)) (ne_of_gt hk)).continuousOn
      (Eventually.of_forall fun c => subset_univ _)
  rw [← hμ]
  unfold inChart
  rw [← hμ] at hΦ
  rw [AEMeasurable.map_map_of_aemeasurable hΦ hm]
  refine Measure.map_congr ?_
  filter_upwards [hgood] with c hc
  show Φ (logGap E (k * x) (c.map (dilation k))) = Φ (logGap E x c)
  congr 1
  funext σ
  exact logGap_map_dilation hk hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 x σ

end IGBlueprint.Lib.N1_1
