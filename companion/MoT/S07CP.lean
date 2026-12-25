import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import IGBlueprint.Lib.N76_1FinRefl
import MoT.LevBasic
import MoT.Anc6Def
import MoT.S07ADef
import MoT.S07BA

/-!
# 7.3, part P: good versions, and the restart of the marked driver for one path

* `good_bm`: a version of the Brownian motion with all paths continuous from `0`;
* `good_stop`: a version, continuous for every `ω`, of a process which is continuous up to `T`, stopped at `T`;
* `det`: the equations of a marked driver after a time `a` (deterministic);
* `fgo_congr`: the conclusion depends on the field and the mean only up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open InteractingSLE InteractingSLE.Ito InteractingSLE.Sec2.Restart
open QuantumZipper
open scoped NNReal

namespace MoT.S07C

/-! ### One path -/

theorem det {γ r : ℝ} {u v β ζ : ℝ → ℝ} {a T : ℝ} (hm : S07A.RevMarked u v 0 T)
    (hd : ∀ t ∈ Icc 0 T, u t = u 0 + γ * β t - r * ∫ x in (0 : ℝ)..t, (v x - u x)⁻¹) (ha : a ∈ Icc 0 T)
    (hζ : ∀ s, 0 < s → s ≤ T - a → ζ s = (v (a + s) - u (a + s))⁻¹) :
    (∀ s ∈ Icc 0 (T - a), u (a + s) - u a = γ * (β (a + s) - β a) - r * ∫ x in (0 : ℝ)..s, ζ x) ∧
    (∀ s ∈ Icc 0 (T - a), v (a + s) - u (a + s) = (v a - u a) - 2 * (∫ x in (0 : ℝ)..s, ζ x) - (u (a + s) - u a)) ∧
    (∀ᵐ s, s ∈ Icc 0 (T - a) → v (a + s) - u (a + s) ≠ 0 ∧ ζ s = (v (a + s) - u (a + s))⁻¹) ∧
    IntegrableOn (fun s => (v (a + s) - u (a + s))⁻¹) (Ioc 0 (T - a)) := by
  have hT : 0 ≤ T := ha.1.trans ha.2
  have hI : IntegrableOn (fun x => (v x - u x)⁻¹) (Icc 0 T) := by
    have hms : AEStronglyMeasurable (fun x => (v x - u x)⁻¹) (volume.restrict (Icc 0 T)) :=
      ((hm.contV.sub hm.contU).aestronglyMeasurable measurableSet_Icc).aemeasurable.inv.aestronglyMeasurable
    refine (integrable_norm_iff hms).1 (hm.int.congr (Eventually.of_forall fun x => ?_))
    simp only [Real.norm_eq_abs, abs_inv]
  have hII : ∀ {x y : ℝ}, x ∈ Icc 0 T → y ∈ Icc 0 T → IntervalIntegrable (fun x => (v x - u x)⁻¹) volume x y :=
    fun {x y} hx hy => (hI.mono_set (uIcc_subset_Icc hx hy)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have key : ∀ s ∈ Icc 0 (T - a), (∫ x in (0 : ℝ)..(a + s), (v x - u x)⁻¹) - ∫ x in (0 : ℝ)..a, (v x - u x)⁻¹ =
      ∫ x in (0 : ℝ)..s, ζ x := fun s hs => by
    have hs' : a + s ∈ Icc 0 T := ⟨add_nonneg ha.1 hs.1, by linarith [hs.2]⟩
    rw [intervalIntegral.integral_interval_sub_left (hII h0 hs') (hII h0 ha)]
    have e : ∫ x in (0 : ℝ)..s, ζ x = ∫ x in (0 : ℝ)..s, (v (a + x) - u (a + x))⁻¹ := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx => hζ x hx.1 (hx.2.trans hs.2)
    rw [e, intervalIntegral.integral_comp_add_left (fun x => (v x - u x)⁻¹) a, add_zero]
  have a1 : ∀ s ∈ Icc 0 (T - a), u (a + s) - u a = γ * (β (a + s) - β a) - r * ∫ x in (0 : ℝ)..s, ζ x := fun s hs => by
    rw [hd _ ⟨add_nonneg ha.1 hs.1, by linarith [hs.2]⟩, hd a ha, ← key s hs]; ring
  refine ⟨a1, fun s hs => ?_, ?_, ?_⟩
  · have e1 := hm.eq (a + s) ⟨add_nonneg ha.1 hs.1, by linarith [hs.2]⟩
    have e2 := hm.eq a ha
    rw [← key s hs]; linarith
  · have hn : volume ((fun s => a + s) ⁻¹' {x ∈ Icc 0 T | v x - u x = 0}) = 0 := by
      rw [measure_preimage_add]; exact hm.null
    have h1 : ∀ᵐ s : ℝ, s ∉ (fun s => a + s) ⁻¹' {x ∈ Icc 0 T | v x - u x = 0} := measure_eq_zero_iff_ae_notMem.1 hn
    have h2 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [h1, h2] with s b1 b2 hs
    exact ⟨fun h => b1 ⟨⟨add_nonneg ha.1 hs.1, by linarith [hs.2]⟩, h⟩, hζ s (lt_of_le_of_ne hs.1 b2.symm) hs.2⟩
  · have h1 := (hII ha ⟨hT, le_rfl⟩).comp_add_left a
    rw [sub_self] at h1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ha.2])).1 h1

/-! ### Good versions -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem good_bm [IsProbabilityMeasure P] (hB : IsBrownianReal B P) (hF : Lev.IsIncrFilt 𝓕 B P) :
    ∃ B₁ : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (B₁ · ω)) ∧ (∀ ω, B₁ 0 ω = 0) ∧ IsFilteredBrownianReal 𝓕 B₁ P ∧
      ∀ᵐ ω ∂P, ∀ t, B₁ t ω = B t ω := by
  obtain ⟨B₁, hm, hc, h0, hBM, hae⟩ := RS.exists_good_version0 hB
  refine ⟨B₁, hc, h0, ⟨hBM, fun t => ?_, fun s t hst => ?_⟩, hae⟩
  · exact measurable_of_ae_eq_of_null (𝓕.le t) (fun S hS h => 𝓕.mono (zero_le (a := t)) _ (hF.null S hS h))
      (hF.adapted t) (hm t) (hae.mono fun ω h => (h t).symm)
  · have h1 := (hF.indep s).symm
    have h2 : MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance ≤
        MeasurableSpace.comap (fun ω (u : ℝ≥0) => B (s + u) ω - B s ω) MeasurableSpace.pi := by
      have e : (fun ω => B t ω - B s ω) = (fun f : ℝ≥0 → ℝ => f (t - s)) ∘ fun ω (u : ℝ≥0) => B (s + u) ω - B s ω := by
        funext ω; simp only [Function.comp, add_tsub_cancel_of_le hst]
      rw [e]
      exact ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) (t - s)).comp (comap_measurable _)).comap_le
    refine indep_comap_congr (f := fun ω => B t ω - B s ω) ?_ (indep_of_indep_of_le_left h1 h2)
    filter_upwards [hae] with ω h
    simp only [h]

/-- An almost sure event contains one of `𝓕 0`. -/
theorem good_set (hF : Lev.IsIncrFilt 𝓕 B P) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ G : Set Ω, MeasurableSet[𝓕 0] G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ ∀ ω ∈ G, p ω := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Nᶜ, (hF.null N h2 h3).compl, ?_, fun ω hω => ?_⟩
  · exact measure_eq_zero_iff_ae_notMem.1 h3
  · by_contra h4; exact hω (h1 h4)

theorem good_stop (hF : Lev.IsIncrFilt 𝓕 B P) {V : ℝ≥0 → Ω → ℝ} (hV : ∀ t, Measurable[𝓕 t] (V t)) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ => V t.toNNReal ω) (Icc 0 (T ω))) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[𝓕 t] (X t)) ∧ (∀ ω, Continuous (X · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = V (min t (T ω)) ω := by
  classical
  obtain ⟨G, hG, hGa, hGc⟩ := good_set hF hc
  have hcc : ∀ ω ∈ G, ContinuousOn (V · ω) (Iic (T ω)) := fun ω hω => by
    have h := (hGc ω hω).comp (f := fun t : ℝ≥0 => (t : ℝ)) (s := Iic (T ω)) NNReal.continuous_coe.continuousOn
      fun t ht => ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
    simpa [Function.comp_def] using h
  refine ⟨fun t => G.indicator fun ω => V (min t (T ω)) ω, fun t => ?_, fun ω => ?_, ?_⟩
  · have hρ : IsStoppingTime 𝓕 fun ω => ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0) := by
      have h := (isStoppingTime_const 𝓕 t).min hT
      convert h using 1
      funext ω; exact WithTop.coe_min _ _
    have hle : hρ.measurableSpace ≤ 𝓕 t := hρ.measurableSpace_le_of_le_const fun ω => WithTop.coe_le_coe.2 (min_le_left _ _)
    let g : ℕ → Ω → ℝ := fun k ω => ((V ((S07B.lowIdx (fun ω => ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0)) k ω : ℝ≥0) / 2 ^ k) ω : ℝ) : ℂ).re
    have hg : ∀ k, Measurable[𝓕 t] (g k) := fun k => by
      have h := S07B.measurable_low (W := fun t ω => ((V t ω : ℝ) : ℂ))
        (fun t => (Complex.measurable_ofReal.comp (hV t)).stronglyMeasurable) hρ k
      exact Complex.measurable_re.comp (h.mono hle le_rfl)
    refine @measurable_of_tendsto_metrizable _ _ (𝓕 t) _ _ _ _ (fun k => G.indicator (g k)) _
      (fun k => (hg k).indicator (𝓕.mono (zero_le (a := t)) _ hG)) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω, g, Complex.ofReal_re]
      have h1 := S07B.tendsto_low (σ := fun ω => ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0)) (ω := ω) WithTop.coe_ne_top
      have h2 : ∀ k, ((S07B.lowIdx (fun ω => ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0)) k ω : ℝ≥0) / 2 ^ k : ℝ≥0) ∈ Iic (T ω) :=
        fun k => (WithTop.coe_le_coe.1 (S07B.low_le (fun ω => ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0)) k ω)).trans (min_le_right _ _)
      exact ((hcc ω hω) (min t (T ω)) (mem_Iic.2 (min_le_right _ _))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall h2⟩)
    · simp only [indicator_of_notMem hω]; exact tendsto_const_nhds
  · by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]
      exact (hcc ω hω).comp_continuous (continuous_id.min continuous_const) fun t => mem_Iic.2 (min_le_right _ _)
    · simp only [indicator_of_notMem hω]; exact continuous_const
  · filter_upwards [hGa] with ω hω t
    exact indicator_of_mem hω _

theorem fgo_congr {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} {U : Window} {K : ℂ → ℂ → ℝ} {M M' : Ω → ℂ → ℝ} {h h' : Ω → Fld U}
    (H : Anc6.FreeGivenOn 𝒟 P E U K M h) (h1 : ∀ᵐ ω ∂P, ω ∈ E → h ω = h' ω) (h2 : ∀ᵐ ω ∂P, ω ∈ E → M ω = M' ω) :
    Anc6.FreeGivenOn 𝒟 P E U K M' h' := by
  refine ⟨H.prob, H.le, H.event, H.meas.congr ((ae_restrict_iff' (H.le _ H.event)).2 h1), fun φ hφ => ?_⟩
  have e : (E.indicator fun ω => cis (h ω φ)) =ᵐ[P] E.indicator fun ω => cis (h' ω φ) := by
    filter_upwards [h1] with ω a
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, indicator_of_mem hω, a hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  filter_upwards [H.char φ hφ, condExp_congr_ae (m := 𝒟) e, h2] with ω a b c hω
  rw [← b, a hω, c hω]

end MoT.S07C
