import IGBlueprint.Lib.N78_TipOnce
import IGBlueprint.Lib.N77_2FinMea
import IGBlueprint.Lib.N22_1RayMeas

/-!
# 78.1, `OpenPointStep`: no return to a point which is known

`exists_read`: a continuous map is a Borel function of its values.
`ae_no_return_read`: a point of the ray which is a measurable function of the path stopped at `t` is not visited after `t`. This is
`N78_TipOnce.ae_no_return` with the tip at a fixed capacity replaced by such a point; the proof is the same.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_SexOpn

open IGBlueprint IGBlueprint.Lib

theorem eta_cont {e : PlaneRay} (h : e.generated) : Continuous e.η :=
  continuous_iff_continuousAt.2 fun t => (h (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (lt_add_one t))

/-- The continuous map which stands still after the time `t`. -/
def stop (t : ℝ) (f : C(ℝ, ℂ)) : C(ℝ, ℂ) := f.comp ⟨fun s => min s t, by fun_prop⟩

theorem stop_le {t s : ℝ} (f : C(ℝ, ℂ)) (h : s ≤ t) : stop t f s = f s := congrArg f (min_eq_left h)

theorem meas_stop (t : ℝ) : Measurable (stop t) := (ContinuousMap.continuous_precomp _).measurable

/-- **A continuous map is read from its values.** -/
theorem exists_read : ∃ K : (ℝ → ℂ) → C(ℝ, ℂ), Measurable K ∧ ∀ f : C(ℝ, ℂ), K f = f := by
  let ev : C(ℝ, ℂ) → (ℚ → ℂ) := fun f q => f q
  have hev : Continuous ev := continuous_pi fun q => continuous_eval_const _
  have hinj : Function.Injective ev := fun f f' h =>
    DFunLike.coe_injective (Continuous.ext_on Rat.denseRange_cast f.continuous f'.continuous (by
      rintro _ ⟨q, rfl⟩
      exact congrFun h q))
  obtain ⟨g, hg, hge⟩ := (hev.measurableEmbedding hinj).exists_measurable_extend measurable_id (fun _ => ⟨0⟩)
  refine ⟨fun R => g fun q => R q, hg.comp (measurable_pi_iff.2 fun q => measurable_pi_apply _), fun f => ?_⟩
  exact congrFun hge f

/-- **No return to a point which is a function of the past.** -/
theorem ae_no_return_read (p : Seed) (hp : p.good) (hq : p.q < 4) (t : ℝ) {Φ : C(ℝ, ℂ) → ℂ}
    (hΦ : ∀ μ : Measure C(ℝ, ℂ), IsFiniteMeasure μ → AEMeasurable Φ μ)
    (hr : ∀ f, Φ (stop t f) = 0 ∨ ∃ r < t, Φ (stop t f) = f r) :
    ∀ᵐ a ∂p.rayLaw, ∀ f : C(ℝ, ℂ), ⇑f = a.η → Φ (stop t f) ≠ 0 → ∀ v : ℝ≥0, a.η (t + v) ≠ Φ (stop t f) := by
  obtain ⟨hq0, hρ⟩ := id hp
  have hL := N38_6Fin.wp_law' (ρ := p.ρ) p.μ hq0 hρ
  have h23 := N23_1Strict.n23_1_strict p hp hq
  have hrl : p.rayLaw = wpLaw p.q p.ρ p.μ := rfl
  have hords := h23.1
  have hpol := h23.2.2.2
  rw [hrl] at hords ⊢
  set P := wpLaw p.q p.ρ p.μ with hP
  have : IsProbabilityMeasure P := hL.1
  have : Nonempty Radial := ⟨⟨0, 0, 0⟩⟩
  have hG := (hL.2.2 t).2.2
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  obtain ⟨F, hFm, hFread⟩ := N23_1.exists_record_chart t
  obtain ⟨K, hKm, hKr⟩ := exists_read
  have hSm : Measurable fun a : PlaneRay => K fun s => a.η (min s t) :=
    hKm.comp (measurable_pi_iff.2 fun s => N24_5.measurable_rayη _)
  have hΦ' := hΦ (P.map fun a => K fun s => a.η (min s t)) inferInstance
  let Y : N23_1.CutRecord → ℂ := fun x => hΦ'.mk Φ (K fun s => (x.2.1 s).2.2)
  have hY : Measurable Y := by
    refine hΦ'.measurable_mk.comp (hKm.comp (measurable_pi_iff.2 fun s => ?_))
    exact measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)))
  have hgen : ∀ᵐ a ∂P, a.generated := hL.2.1.mono fun a h => h.1
  have hYr : ∀ᵐ a ∂P, ∀ f : C(ℝ, ℂ), ⇑f = a.η → Y (a.record p.ρ t) = Φ (stop t f) := by
    filter_upwards [ae_of_ae_map hSm.aemeasurable hΦ'.ae_eq_mk] with a h1 f hf
    have h2 : (K fun s => a.η (min s t)) = stop t f := by
      rw [← hf]; exact hKr (stop t f)
    rw [← h2]; exact h1.symm
  set E : Set (N23_1.CutRecord × Radial) :=
    {x | Y x.1 ≠ 0 ∧ ((x.1, x.2.W), pt (Y x.1)) ∈ N23_1.futureTargetHit F} with hEdef
  have hE : MeasurableSet E := by
    have h1 : Measurable fun x : N23_1.CutRecord × Radial => ((x.1, x.2.W), pt (Y x.1)) :=
      (measurable_fst.prodMk (N20_1R.measurable_W.comp measurable_snd)).prodMk
        (OnePoint.continuous_coe.measurable.comp (hY.comp measurable_fst))
    exact ((hY.comp measurable_fst) (measurableSet_singleton 0)).compl.inter (h1 (N23_1.measurableSet_futureTargetHit hFm))
  have hzero : ∀ᵐ a ∂P, κ (a.record p.ρ t) (Prod.mk (a.record p.ρ t) ⁻¹' E) = 0 := by
    filter_upwards [hgen, hords, hYr,
      N38_6Fin.freshStep p.q p.ρ p.μ hq0 hρ t, ae_of_ae_map hG.1 hκK] with a hg hord hya ht hk
    obtain ⟨f, hf⟩ : ∃ f : C(ℝ, ℂ), ⇑f = a.η := ⟨⟨a.η, eta_cont hg⟩, rfl⟩
    have hya := hya f hf
    by_cases h0 : Φ (stop t f) = 0
    · have : Prod.mk (a.record p.ρ t) ⁻¹' E = ∅ := eq_empty_of_forall_notMem fun x hx => hx.1 (hya.trans h0)
      rw [this, measure_empty]
    obtain ⟨s, hst, hra⟩ := (hr f).resolve_left h0
    rw [hf] at hra
    have hs : a.η s ≠ 0 := hra ▸ h0
    have hp_rec : Y (a.record p.ρ t) = a.η s := hya.trans hra
    rw [hk]
    have hfin := N78_TipOnce.finite_preimage (s := s) (t := t) hg hs (hord t).2.1
    have hat := N24_5Ray.atTip_of_generated hg t
    have hX := ((hg t).2.2.2 t le_rfl).1
    have hx : a.v t + 2 * π - a.w t ∈ Icc (0 : ℝ) (2 * π) := by
      have h1 : a.v t + 2 * π - a.w t = 2 * π - a.X t := by unfold PlaneRay.v; ring
      rw [h1]
      have h2 : a.X t ∈ Icc (0 : ℝ) (2 * π) := hX
      exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have hstart : ∀ y ∈ {y ∈ circle | a.inv t (pt y) = pt (a.η s)}, y ≠ cis (a.w t) := by
      rintro y hy rfl
      have h1 : a.inv t (pt (cis (a.w t))) = pt (a.η t) := hat.2
      exact ht.2 ⟨s, hst, (OnePoint.coe_injective (h1.symm.trans hy.2)).symm⟩
    have hmap := N28_1Fin.radial_reciprocal_map (q := p.q) (μ := -p.μ) (w := a.w t)
      (v := a.v t) hρ hx
    have hrad : ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) (a.w t) (a.v t + 2 * π - a.w t),
        (r.life = ⊤ ∧ r.valid ∧ Continuous r.W) ∧
        ∀ y ∈ {y ∈ circle | a.inv t (pt y) = pt (a.η s)}, y ∉ range r.tip := by
      refine ((N20_1G.good hq0 hρ hx).mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩).and ?_
      exact (ae_ball_iff hfin.countable).2 fun y hy => hpol _ _ hx y hy.1 (hstart y hy)
    rw [← hmap] at hrad
    have hrad' := ae_of_ae_map (N20_1R.measurable_Sh _).aemeasurable hrad
    change radial p.q (-p.μ) (a.initial p.ρ t) _ = 0
    refine measure_eq_zero_iff_ae_notMem.2 (hrad'.mono fun r hr hrE => ?_)
    obtain ⟨⟨hlife, hvalid, hW⟩, hmiss⟩ := hr
    have hW' : Continuous r.W := hW
    have hv' : r.valid := hvalid
    have hl' : r.life = ⊤ := hlife
    have hhit : ((a.record p.ρ t, r.W), pt (a.η s)) ∈ N23_1.futureTargetHit F := by
      have := hrE.2
      rw [← hp_rec]
      exact this
    obtain ⟨τ, hτ⟩ := (N23_1.futureTargetHit_iff hg (hFread a hg p.ρ) hW' hv' hl' _).1 hhit
    have htip : r.tip τ ∈ closure D :=
      RadSew.tip_mem_closure hW' (hv'.2 τ (by rw [hl']; exact ENNReal.coe_lt_top))
    rcases N28_1Fin.closure_D_cases htip with hD | hc
    · have h1 := hat.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hD)
      rw [hτ] at h1
      have hmem : pt (a.η s) ∈ pt '' a.trace t :=
        mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 hst.le)))
      exact connectedComponentIn_subset _ _ h1 hmem
    · exact hmiss _ ⟨hc, hτ⟩ ⟨τ, rfl⟩
  have hmeas : Measurable fun z => κ z (Prod.mk z ⁻¹' E) := Kernel.measurable_kernel_prodMk_left hE
  have hpair : AEMeasurable (fun a => (a.record p.ρ t, a.inward t)) P := hG.1.prodMk hG.2.1
  have hnull : P.map (fun a => (a.record p.ρ t, a.inward t)) E = 0 := by
    rw [hlaw, Measure.compProd_apply hE, lintegral_map' hmeas.aemeasurable hG.1]
    exact (lintegral_congr_ae hzero).trans lintegral_zero
  have hnot : ∀ᵐ a ∂P, (a.record p.ρ t, a.inward t) ∉ E :=
    ae_of_ae_map hpair (measure_eq_zero_iff_ae_notMem.1 hnull)
  filter_upwards [hnot, hgen, hYr] with a ha hg hya f hf h0 v hv
  have hya := hya f hf
  apply ha
  have hW : Continuous (a.inward t).W := (N28_1Fin.inward_allGen hg t).cont
  have hvalid : (a.inward t).valid := by
    refine ⟨?_, fun τ _ => (N28_1Fin.step_at hg t τ).1⟩
    refine continuousOn_of_forall_continuousAt fun τ _ => ?_
    have h1 := ((hg (t + (τ + 1 : ℝ≥0))).2.2.2 t (by linarith [(τ + 1).coe_nonneg])).2.2.1
    refine h1.continuousAt (mem_of_superset (Iio_mem_nhds (lt_add_one τ)) fun x hx => ?_)
    have : (x : ℝ) ≤ (τ + 1 : ℝ≥0) := by exact_mod_cast (mem_Iio.1 hx).le
    exact add_le_add_right this t
  refine ⟨by rw [hya]; exact h0, ?_⟩
  change ((a.record p.ρ t, (a.inward t).W), pt (Y (a.record p.ρ t))) ∈ N23_1.futureTargetHit F
  rw [hya]
  refine (N23_1.futureTargetHit_iff hg (hFread a hg p.ρ) hW hvalid rfl _).2 ⟨v, ?_⟩
  exact ((N28_1Fin.step_at hg t v).2.1).trans (congrArg pt hv)

end IGBlueprint.Lib.N78_SexOpn
