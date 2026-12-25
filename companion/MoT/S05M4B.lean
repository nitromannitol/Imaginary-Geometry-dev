import MoT.S05M4A
import MoT.SrfGroup

/-!
# 5.M4, part B: the soft gauge (text 07-charts 121 to 127)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M4

/-- The soft size of the part within `a`. -/
def soft (μ : Measure ℂ) (a : ℝ) : ℝ := ∫ z, 1 / (1 + ‖z‖ / a) ∂μ

theorem soft_bd {a : ℝ} (ha : 0 < a) (z : ℂ) : 0 < 1 / (1 + ‖z‖ / a) ∧ 1 / (1 + ‖z‖ / a) ≤ 1 := by
  have h : 0 ≤ ‖z‖ / a := by positivity
  exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

theorem measurable_softFun (a : ℝ) : Measurable fun z : ℂ => 1 / (1 + ‖z‖ / a) :=
  measurable_const.div (measurable_const.add (measurable_norm.div_const a))

theorem measurable_soft {a : ℝ} (ha : 0 < a) : Measurable fun μ : Measure ℂ => soft μ a := by
  have e : (fun μ : Measure ℂ => soft μ a) = fun μ => (∫⁻ z, ENNReal.ofReal (1 / (1 + ‖z‖ / a)) ∂μ).toReal := by
    funext μ
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (soft_bd ha z).1.le) (measurable_softFun a).aestronglyMeasurable
  rw [e]
  exact (Measure.measurable_lintegral (measurable_softFun a).ennreal_ofReal).ennreal_toReal

section

variable {μ : Measure ℂ} [IsFiniteMeasure μ]

theorem integrable_soft {a : ℝ} (ha : 0 < a) : Integrable (fun z : ℂ => 1 / (1 + ‖z‖ / a)) μ :=
  Integrable.of_bound (measurable_softFun a).aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (soft_bd ha z).1.le]; exact (soft_bd ha z).2)

/-- Limits of the soft size, by dominated convergence. -/
theorem soft_tendsto {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℂ → ℝ} (hl : ∀ᶠ a in l, 0 < a)
    (h : ∀ᵐ z ∂μ, Tendsto (fun a : ℝ => 1 / (1 + ‖z‖ / a)) l (𝓝 (f z))) : Tendsto (soft μ) l (𝓝 (∫ z, f z ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun a => (measurable_softFun a).aestronglyMeasurable)
    (hl.mono fun a ha => ae_of_all _ fun z => by rw [Real.norm_of_nonneg (soft_bd ha z).1.le]; exact (soft_bd ha z).2)
    (integrable_const 1) h

theorem soft_cont : ContinuousOn (soft μ) (Ioi 0) := fun a (ha : 0 < a) => by
  refine soft_tendsto self_mem_nhdsWithin (ae_of_all _ fun z => ?_)
  have h : ContinuousAt (fun a : ℝ => 1 / (1 + ‖z‖ / a)) a := by
    have : 1 + ‖z‖ / a ≠ 0 := by positivity
    exact continuousAt_const.div (continuousAt_const.add (continuousAt_const.div continuousAt_id ha.ne')) this
  exact h.mono_left nhdsWithin_le_nhds

theorem soft_top : Tendsto (soft μ) atTop (𝓝 (μ.real univ)) := by
  have h := soft_tendsto (μ := μ) (l := atTop) (f := fun _ => 1) (eventually_gt_atTop 0) (ae_of_all _ fun z => by
    simpa using ((tendsto_const_nhds (x := ‖z‖)).div_atTop tendsto_id).const_add 1 |>.inv₀ (by norm_num))
  simpa using h

theorem soft_zero (h0 : ∀ᵐ z ∂μ, z ≠ 0) : Tendsto (soft μ) (𝓝[>] 0) (𝓝 0) := by
  have h := soft_tendsto (μ := μ) (l := 𝓝[>] 0) (f := fun _ => 0) self_mem_nhdsWithin (h0.mono fun z hz => by
    have h1 : Tendsto (fun a : ℝ => ‖z‖ * a⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.const_mul_atTop (norm_pos_iff.2 hz)
    have h2 := (tendsto_atTop_add_const_left _ (1 : ℝ) h1).inv_tendsto_atTop
    refine h2.congr fun a => ?_
    rw [Pi.inv_apply, one_div, div_eq_mul_inv])
  simpa using h

theorem soft_mono (h0 : ∀ᵐ z ∂μ, z ≠ 0) (hμ : μ ≠ 0) : StrictMonoOn (soft μ) (Ioi 0) := fun a (ha : 0 < a) b (hb : 0 < b) hab => by
  have hlt : ∀ z : ℂ, z ≠ 0 → 1 / (1 + ‖z‖ / a) < 1 / (1 + ‖z‖ / b) := fun z hz => by
    have := norm_pos_iff.2 hz
    exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)
  refine sub_pos.1 ?_
  unfold soft
  rw [← integral_sub (integrable_soft hb) (integrable_soft ha), integral_pos_iff_support_of_nonneg_ae
    (h0.mono fun z hz => (sub_pos.2 (hlt z hz)).le) ((integrable_soft hb).sub (integrable_soft ha))]
  have : ∀ᵐ z ∂μ, z ∈ Function.support fun z : ℂ => 1 / (1 + ‖z‖ / b) - 1 / (1 + ‖z‖ / a) := h0.mono fun z hz => (sub_pos.2 (hlt z hz)).ne'
  refine pos_iff_ne_zero.2 fun h1 => hμ (Measure.measure_univ_eq_zero.1 ?_)
  rw [← union_compl_self (Function.support fun z : ℂ => 1 / (1 + ‖z‖ / b) - 1 / (1 + ‖z‖ / a))]
  exact measure_union_null h1 this

theorem soft_root (h0 : ∀ᵐ z ∂μ, z ≠ 0) (hμ : μ ≠ 0) : ∃ x, IsRoot (soft μ) (μ.real univ / 2) x := by
  have h : 0 < μ.real univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top _ _)
  exact root soft_cont (soft_mono h0 hμ) (soft_zero h0) soft_top (by linarith) (by linarith)

end

/-- The measures with a soft gauge. -/
def Good : Set (Measure ℂ) := {μ | μ univ < ⊤ ∧ μ univ ≠ 0 ∧ μ (points hWin)ᶜ = 0}

theorem measurableSet_good : MeasurableSet Good :=
  (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const).inter
    ((Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 0).compl).inter
      (Measure.measurable_coe hWin.isOpen.measurableSet.compl (measurableSet_singleton 0)))

theorem half_ne {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := by
  rintro rfl
  have : (0 : ℝ) < (0 : ℂ).im := hz
  simp at this

theorem good_root {μ : Measure ℂ} (h : μ ∈ Good) : ∃ x, IsRoot (soft μ) (μ.real univ / 2) x := by
  have : IsFiniteMeasure μ := ⟨h.1⟩
  refine soft_root ?_ (Measure.measure_univ_ne_zero.1 h.2.1)
  have h1 : ∀ᵐ z ∂μ, z ∈ points hWin := h.2.2
  exact h1.mono fun z hz => half_ne hz

/-- The soft gauge. -/
def softScale : Measure ℂ → ℝ := Good.indicator fun μ => if h : ∃ x, IsRoot (soft μ) (μ.real univ / 2) x then h.choose else 0

theorem softScale_root {μ : Measure ℂ} (h : μ ∈ Good) : IsRoot (soft μ) (μ.real univ / 2) (softScale μ) := by
  have h1 := good_root h
  unfold softScale
  rw [indicator_of_mem h, dite_eq_left h1]
  exact h1.choose_spec

theorem measurable_softScale : Measurable softScale := by
  refine measurable_root measurableSet_good (A := soft) (m := fun μ => μ.real univ / 2) (fun a ha => measurable_soft ha)
    ((Measure.measurable_coe MeasurableSet.univ).ennreal_toReal.div_const 2) fun μ h => ?_
  have := softScale_root h
  unfold softScale at this
  rwa [indicator_of_mem h] at this

theorem soft_map (μ : Measure ℂ) {s : ℝ} (hs : 0 < s) (a : ℝ) : soft (μ.map (mulChart s)) (s * a) = soft μ a := by
  have hm : Measurable (mulChart (s : ℂ)) := measurable_const_mul _
  unfold soft
  rw [integral_map hm.aemeasurable (measurable_softFun _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show 1 / (1 + ‖(s : ℂ) * z‖ / (s * a)) = 1 / (1 + ‖z‖ / a)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_div_mul_left _ _ hs.ne']

/-- **5.M4d, the soft gauge** (07-charts 121 to 127), for every finite nonzero measure on the half-plane: exactly one `a` with
`∫ 1/(1+|z|/a) dμ = μ(ℍ)/2`; it is Borel and follows dilations. -/
theorem soft_gauge : ∃ A : Measure ℂ → ℝ, Measurable A ∧ ∀ μ : Measure ℂ, IsFiniteMeasure μ → μ ≠ 0 → μ (points hWin)ᶜ = 0 →
    (∀ a : ℝ, (0 < a ∧ ∫ z, 1 / (1 + ‖z‖ / a) ∂μ = μ.real univ / 2) ↔ a = A μ) ∧
    ∀ s : ℝ, 0 < s → A (μ.map (mulChart s)) = s * A μ := by
  refine ⟨softScale, measurable_softScale, fun μ hf h0 hH => ?_⟩
  have hg : μ ∈ Good := ⟨measure_lt_top _ _, Measure.measure_univ_ne_zero.2 h0, hH⟩
  have hr := softScale_root hg
  refine ⟨fun a => ⟨fun h => hr.only a h.1 h.2, fun h => h ▸ ⟨hr.pos, hr.eq⟩⟩, fun s hs => ?_⟩
  have hm : Measurable (mulChart (s : ℂ)) := measurable_const_mul _
  have hu : μ.map (mulChart (s : ℂ)) univ = μ univ := by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  have hg' : μ.map (mulChart (s : ℂ)) ∈ Good := by
    refine ⟨hu ▸ hg.1, hu ▸ hg.2.1, ?_⟩
    rw [Measure.map_apply hm (show MeasurableSet (points hWin)ᶜ from hWin.isOpen.measurableSet.compl)]
    exact measure_mono_null (fun z hz (hz' : z ∈ points hWin) => hz ((conf_mul_half hs).maps hz')) hH
  refine ((softScale_root hg').only _ (mul_pos hs hr.pos) ?_).symm
  rw [soft_map μ hs, hr.eq, measureReal_def, measureReal_def, hu]

end MoT.S05M4
