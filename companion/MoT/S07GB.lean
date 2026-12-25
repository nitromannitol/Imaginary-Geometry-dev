import MoT.S07FF
import MoT.S07GA

/-! # S07G, file B: the noise of the gap, forward and reversed, is a Brownian motion independent of the past gap and of the
phase at the cut -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0
open scoped NNReal Real ENNReal

namespace MoT.S07G

open S07F OneRad OneLaw RadTransfer QuantumZipper.RS

variable {k w : ℝ}

theorem cot_reflect (y : ℝ) : Real.cot ((2 * π - y) / 2) = -Real.cot (y / 2) := by
  rw [show (2 * π - y) / 2 = π - y / 2 by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, neg_div]

/-- The noise of the gap started from a point is the Brownian path that drives it. -/
theorem noise_gapFrom (hk : 0 < k) (hw : 0 < w) {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ f ∂wien, noise k w (gapFrom k w x f) = fun s => canonBM0 s f := by
  have hρ : -2 < w - 2 := by linarith
  have hy : 2 * π - x ∈ Icc 0 (2 * π) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  filter_upwards [ae_fin_eq (q := k) (μ := 0) wien_bm measurable_canonBM0 continuous_canonBM0 hρ hy] with f hf
  have hG := goodGap_gapPath continuous_canonBM0 hρ hf.1 hf.2
  have h0 := goodGap_zero hG (canonBM0_zero f)
  have hc : Continuous (gapFrom k w x f) := continuous_const.sub hG.1
  have hs : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  funext s
  have h1 := hG.2.2.2 s
  have h2 : cotI (gapFrom k w x f) s = -cotInt (gapPath k (w - 2) 0 (2 * π - x) canonBM0 f) s := by
    rw [cotI_eq hc]
    simp only [cotInt, gapFrom, cot_reflect, intervalIntegral.integral_neg]
  rw [noise, h2, div_eq_iff hs]
  simp only [gapFrom]
  rw [h0, h1]
  ring

/-- The law of the standard Brownian path on `ℝ≥0 → ℝ`. -/
def wienP : Measure (ℝ≥0 → ℝ) := wien.map fun f s => canonBM0 s f

theorem measurable_canonPath : Measurable fun (f : CPath) (s : ℝ≥0) => canonBM0 s f :=
  Measurable.of_eval measurable_canonBM0

instance : IsProbabilityMeasure wienP :=
  (Measure.isProbabilityMeasure_map_iff measurable_canonPath.aemeasurable).2 inferInstance

theorem gapKer_noise (hk : 0 < k) (hw : 0 < w) {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B) :
    gapKer hk hw x (noise k w ⁻¹' B) = wienP B := by
  rw [gapKer_apply, Measure.map_apply (measurable_gapFrom hk hw x) (measurable_noise k w hB), wienP,
    Measure.map_apply measurable_canonPath hB]
  refine measure_congr ?_
  filter_upwards [noise_gapFrom hk hw hx] with f hf
  exact congrArg (· ∈ B) hf

/-- The law of the past gap and the later noise, forward. -/
theorem past_noise (hk : 0 < k) (hw : 0 < w) (s : ℝ) :
    (wpLaw k (w - 2) 0).map (fun a => (stopAt s a.X, noise k w (startAt s a.X))) =
      ((wpLaw k (w - 2) 0).map fun a => stopAt s a.X).prod wienP := by
  have := (planeLaw hk hw).1
  have hm1 : Measurable (fun a : PlaneRay => stopAt s a.X) := (measurable_stopAt s).comp measurable_planeX
  have hm2 : Measurable (fun a : PlaneRay => startAt s a.X) := (measurable_startAt s).comp measurable_planeX
  have : IsProbabilityMeasure ((wpLaw k (w - 2) 0).map fun a => stopAt s a.X) :=
    (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
  have hmem : ∀ᵐ x ∂((wpLaw k (w - 2) 0).map fun a => stopAt s a.X), x s ∈ Icc 0 (2 * π) := by
    rw [ae_map_iff hm1.aemeasurable (measurable_pi_apply s measurableSet_Icc)]
    filter_upwards [ae_gap_mem hk hw] with a ha
    exact ha.2 _
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hB' := measurable_noise k w hB
  have hm3 : Measurable fun a : PlaneRay => (stopAt s a.X, noise k w (startAt s a.X)) :=
    hm1.prodMk ((measurable_noise k w).comp hm2)
  rw [Measure.prod_prod, Measure.map_apply hm3 (hA.prod hB)]
  have h := congrArg (fun m => m (A ×ˢ (noise k w ⁻¹' B))) (joint_law hk hw s)
  beta_reduce at h
  rw [Measure.map_apply (hm1.prodMk hm2) (hA.prod hB'), Measure.compProd_apply_prod hA hB'] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rw [mul_comm, ← setLIntegral_const]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hmem] with x hx
    exact gapKer_noise hk hw hx hB

/-- The gap in the reverse time. -/
def revX (a : PlaneRay) (t : ℝ) : ℝ := a.X (-t)

theorem measurable_revX : Measurable revX := Measurable.of_eval fun t => measurable_X_at (-t)

/-- The law of the past gap and the later noise, in the reverse time. -/
theorem past_noise_rev (hk : 0 < k) (hw : 0 < w) (t : ℝ) :
    (wpLaw k (w - 2) 0).map (fun a => (stopAt t (revX a), noise k w (startAt t (revX a)))) =
      ((wpLaw k (w - 2) 0).map fun a => stopAt t (revX a)).prod wienP := by
  have h1 : Measurable (stopAt t) := measurable_stopAt t
  have h2 : Measurable fun x : ℝ → ℝ => (stopAt t x, noise k w (startAt t x)) :=
    h1.prodMk ((measurable_noise k w).comp (measurable_startAt t))
  have hr : (wpLaw k (w - 2) 0).map revX = (wpLaw k (w - 2) 0).map PlaneRay.X := reversible hk hw
  have e1 := congrArg (Measure.map fun x : ℝ → ℝ => (stopAt t x, noise k w (startAt t x))) hr
  have e2 := congrArg (Measure.map (stopAt t)) hr
  rw [Measure.map_map h2 measurable_revX, Measure.map_map h2 measurable_planeX] at e1
  rw [Measure.map_map h1 measurable_revX, Measure.map_map h1 measurable_planeX] at e2
  exact e1.trans ((past_noise hk hw t).trans (congrArg (Measure.prod · wienP) e2.symm))

/-- **The noise of the reversed gap after `t` is independent of the reversed gap up to `t` together with the phase at
`t`**, and it is a Brownian path. -/
theorem phase_past_noise (hk : 0 < k) (hw : 0 < w) (t : ℝ) :
    (wpLaw k (w - 2) 0).map (fun a => ((a.phase (w - 2) (-t), stopAt t (revX a)), noise k w (startAt t (revX a)))) =
      ((wpLaw k (w - 2) 0).map fun a => (a.phase (w - 2) (-t), stopAt t (revX a))).prod wienP := by
  have := (planeLaw hk hw).1
  have := uniformPhase_prob
  let L := (wpLaw k (w - 2) 0).map PlaneRay.X
  have : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff measurable_planeX.aemeasurable).2 inferInstance
  let R (x : ℝ → ℝ) (u : ℝ) : ℝ := x (-u)
  have hR : Measurable R := Measurable.of_eval fun u => measurable_pi_apply (-u)
  let S (x : ℝ → ℝ) := stopAt t (R x)
  let N (x : ℝ → ℝ) := noise k w (startAt t (R x))
  have hS : Measurable S := (measurable_stopAt t).comp hR
  have hN : Measurable N := (measurable_noise k w).comp ((measurable_startAt t).comp hR)
  have hpr : Measurable fun a : PlaneRay => (a.phase (w - 2) (-t), a.X) :=
    (measurable_fst.comp (measurable_plane_phase_gap (w - 2) (-t))).prodMk measurable_planeX
  have hSN : L.map (fun x => (S x, N x)) = (L.map S).prod wienP := by
    have h := past_noise_rev hk hw t
    rw [show L.map (fun x => (S x, N x)) = _ from Measure.map_map (hS.prodMk hN) measurable_planeX,
      show L.map S = _ from Measure.map_map hS measurable_planeX]
    exact h
  have : IsProbabilityMeasure (L.map S) := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  have hph := (phase_indep hk hw (-t)).2
  -- law of phase and past
  have e1 : (wpLaw k (w - 2) 0).map (fun a => (a.phase (w - 2) (-t), stopAt t (revX a))) = uniformPhase.prod (L.map S) := by
    have h := congrArg (Measure.map (Prod.map id S)) hph
    rw [Measure.map_map (measurable_id.prodMap hS) hpr, ← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id] at h
    exact h
  have e2 : (wpLaw k (w - 2) 0).map (fun a => (a.phase (w - 2) (-t), (stopAt t (revX a), noise k w (startAt t (revX a))))) =
      uniformPhase.prod ((L.map S).prod wienP) := by
    have h := congrArg (Measure.map (Prod.map id fun x => (S x, N x))) hph
    rw [Measure.map_map (measurable_id.prodMap (hS.prodMk hN)) hpr,
      ← Measure.map_prod_map _ _ measurable_id (hS.prodMk hN), Measure.map_id, hSN] at h
    exact h
  have h3 := (measurePreserving_prodAssoc uniformPhase (L.map S) wienP).symm.map_eq
  have hm3 : Measurable fun a : PlaneRay =>
      (a.phase (w - 2) (-t), (stopAt t (revX a), noise k w (startAt t (revX a)))) :=
    (measurable_id.prodMap (hS.prodMk hN)).comp hpr
  rw [← e2, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hm3] at h3
  rw [e1]
  exact h3

end MoT.S07G
