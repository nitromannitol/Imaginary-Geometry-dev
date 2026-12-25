import IGBlueprint.S20
import MoT.S07FB

/-! # S07F, file E: the gap of the whole-plane ray is a stationary Markov process -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0
open scoped NNReal Real ENNReal

namespace MoT.S07F

open OneRad OneLaw RadTransfer LbFin RMk QuantumZipper.RS

theorem measurable_map_param {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (W : Measure β)
    [SFinite W] {g : α → β → γ} (hg : Measurable (Function.uncurry g)) : Measurable fun x => W.map (g x) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h1 (x : α) : Measurable (g x) := hg.comp measurable_prodMk_left
  simp_rw [fun x => Measure.map_apply (μ := W) (h1 x) hA]
  exact measurable_measure_prodMk_left (hg hA)

/-- A law of the standard Brownian path. -/
def wien : Measure CPath := Classical.choose exists_wiener

instance : IsProbabilityMeasure wien := (Classical.choose_spec exists_wiener).1

theorem wien_bm : IsBrownianReal canonBM0 wien := (Classical.choose_spec exists_wiener).2.1

theorem wien_zero : ∀ᵐ f ∂wien, f.1 0 = 0 := (Classical.choose_spec exists_wiener).2.2

/-- The gap started at `x`, as a function of the Brownian path. The library runs the gap `2π - X`. -/
def gapFrom (k w x : ℝ) (f : CPath) (t : ℝ≥0) : ℝ := 2 * π - gapPath k (w - 2) 0 (2 * π - x) canonBM0 f t

variable {k w : ℝ}

theorem measurable_reflect {β : Type*} [MeasurableSpace β] {g : ℝ → β → ℝ} (h : Measurable fun z : ℝ × β => g z.1 z.2) (c : ℝ) :
    Measurable fun z : ℝ × β => c - g (c - z.1) z.2 :=
  measurable_const.sub (h.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))

theorem measurable_gapFrom_time (hk : 0 < k) (hw : 0 < w) (t : ℝ≥0) :
    Measurable (fun z : ℝ × CPath => gapFrom k w z.1 z.2 t) := by
  unfold gapFrom
  exact measurable_reflect (g := fun x f => gapPath k (w - 2) 0 x canonBM0 f t)
    (measurable_gapPath2 (q := k) (ρ := w - 2) (μ := 0) measurable_canonBM0 continuous_canonBM0 hk (by linarith) t) (2 * π)

theorem measurable_gapFrom2 (hk : 0 < k) (hw : 0 < w) : Measurable (Function.uncurry (gapFrom k w)) :=
  measurable_pi_iff.2 (measurable_gapFrom_time hk hw)

/-- The law of the gap started at `x`. -/
def gapKer (hk : 0 < k) (hw : 0 < w) : Kernel ℝ (ℝ≥0 → ℝ) where
  toFun x := wien.map (gapFrom k w x)
  measurable' := measurable_map_param wien (measurable_gapFrom2 hk hw)

theorem measurable_gapFrom (hk : 0 < k) (hw : 0 < w) (x : ℝ) : Measurable (gapFrom k w x) :=
  Measurable.comp (g := Function.uncurry (gapFrom k w)) (f := Prod.mk x) (measurable_gapFrom2 hk hw) measurable_prodMk_left

theorem gapKer_apply (hk : 0 < k) (hw : 0 < w) (x : ℝ) : gapKer hk hw x = wien.map (gapFrom k w x) := rfl

instance (hk : 0 < k) (hw : 0 < w) : IsMarkovKernel (gapKer hk hw) :=
  ⟨fun x => (Measure.isProbabilityMeasure_map_iff (measurable_gapFrom hk hw x).aemeasurable).2 inferInstance⟩

/-- The restart law of the library, read on the gap. -/
theorem radial_gap (hk : 0 < k) (hw : 0 < w) (a : PlaneRay) (s : ℝ) (hx : a.X s ∈ Icc 0 (2 * π)) {B : Set (ℝ≥0 → ℝ)}
    (hB : MeasurableSet B) :
    radial k (-0) (a.initial (w - 2) s) {r | (fun t => -r.oneGap t) ∈ B} = gapKer hk hw (a.X s) B := by
  have hρ : -2 < w - 2 := by linarith
  have he : a.v s + 2 * π - a.w s = 2 * π - a.X s := by unfold PlaneRay.v; ring
  have hx' : 2 * π - a.X s ∈ Icc 0 (2 * π) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hBm : MeasurableSet {r : Radial | (fun t => -r.oneGap t) ∈ B} :=
    (Measurable.of_eval fun t => (measurable_oneGap t).neg : Measurable fun (r : Radial) (t : ℝ≥0) => -r.oneGap t) hB
  have hS := N20_1R.measurable_Sh (-(2 * π))
  have hR : Measurable (radProc k (w - 2) 0 (a.w s) (2 * π - a.X s) canonBM0) :=
    measurable_radProc measurable_canonBM0 continuous_canonBM0 hρ
  rw [neg_zero, show a.initial (w - 2) s = CircleWord.reciprocal (a.w s) (a.v s) (w - 2) from rfl,
    reciprocal_radial_eq_map k (w - 2) 0 _ _ hρ (he.symm ▸ hx'), he, Measure.map_apply hS hBm]
  rw [show OneRadial k (w - 2) 0 (a.w s) (2 * π - a.X s) = _ from
    OneUnique.radial_eq_map hρ hx' wien_bm measurable_canonBM0 continuous_canonBM0 canonBM0_zero,
    Measure.map_apply hR (hS hBm), gapKer_apply, Measure.map_apply (measurable_gapFrom hk hw _) hB]
  refine measure_congr ?_
  filter_upwards [ae_fin_eq (q := k) (μ := 0) wien_bm measurable_canonBM0 continuous_canonBM0 hρ hx'] with f hf
  have e : (fun t => -(N20_1R.Sh (-(2 * π)) (radProc k (w - 2) 0 (a.w s) (2 * π - a.X s) canonBM0 f)).oneGap t) =
      gapFrom k w (a.X s) f := by
    funext t
    simp only [radProc, ite_eq_left hf.1, N20_1R.Sh, Radial.oneGap, build, gapFrom, ite_true]
    ring
  exact congrArg (· ∈ B) e

theorem planeLaw (hk : 0 < k) (hw : 0 < w) : PlaneLaw k (w - 2) 0 (wpLaw k (w - 2) 0) :=
  Classical.epsilon_spec (exists_planeLaw hk (by linarith))

/-- The gap takes values in the closed interval and is continuous. -/
theorem ae_gap_mem (hk : 0 < k) (hw : 0 < w) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0, Continuous a.X ∧ ∀ t, a.X t ∈ Icc 0 (2 * π) := by
  filter_upwards [(planeLaw hk hw).2.1] with a ha
  exact ⟨ha.2.1, fun t => ((ha.1 t).2.2.2 t le_rfl).1⟩

theorem uniformPhase_prob : IsProbabilityMeasure uniformPhase := by
  have := circleAngleLaw_probability
  rw [← circleAngleLaw_map_phase]
  exact (Measure.isProbabilityMeasure_map_iff measurable_circlePhase.aemeasurable).2 inferInstance

theorem map_eval (hk : 0 < k) (hw : 0 < w) (s : ℝ) : (wpLaw k (w - 2) 0).map (fun a => a.X s) = gapLaw k (w - 2) 0 := by
  have := uniformPhase_prob
  have := (gapLaw_probability (μ := 0) hk (show -2 < w - 2 by linarith)).1
  obtain ⟨h1, h2⟩ := ((planeLaw hk hw).2.2 s).2.1
  have h := congrArg (Measure.map Prod.snd) h2
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

theorem measurable_X_at (t : ℝ) : Measurable (fun a : PlaneRay => a.X t) := (measurable_pi_apply t).comp measurable_planeX

/-- At a fixed time the gap is inside. -/
theorem ae_Ioo (hk : 0 < k) (hw : 0 < w) (t : ℝ) : ∀ᵐ a ∂wpLaw k (w - 2) 0, a.X t ∈ Ioo 0 (2 * π) := by
  have h := (gapLaw_probability (μ := 0) hk (show -2 < w - 2 by linarith)).2
  rw [← map_eval hk hw t, Measure.map_apply (measurable_X_at t) measurableSet_Ioo.compl] at h
  exact ae_iff.2 h

/-- The joint law of the stopped gap and the later gap. -/
theorem joint_law (hk : 0 < k) (hw : 0 < w) (s : ℝ) :
    (wpLaw k (w - 2) 0).map (fun a => (stopAt s a.X, startAt s a.X)) =
      ((wpLaw k (w - 2) 0).map (fun a => stopAt s a.X)) ⊗ₘ (gapKer hk hw).comap (fun x => x s) (measurable_pi_apply s) := by
  have := (planeLaw hk hw).1
  have hm1 : Measurable (fun a : PlaneRay => stopAt s a.X) := (measurable_stopAt s).comp measurable_planeX
  have hm2 : Measurable (fun a : PlaneRay => startAt s a.X) := (measurable_startAt s).comp measurable_planeX
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (hm1.prodMk hm2) (hA.prod hB), Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA ((Kernel.measurable_coe _ hB)) hm1]
  let A' : Set PlaneRecord := {z | (fun u => (z.2.1 u).2.1) ∈ A}
  have hA' : MeasurableSet A' := (Measurable.of_eval fun u => measurable_fst.comp (measurable_snd.comp
    ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd))) :
      Measurable fun (z : PlaneRecord) (u : ℝ) => (z.2.1 u).2.1) hA
  let B' : Set Radial := {r | (fun t => -r.oneGap t) ∈ B}
  have hB' : MeasurableSet B' :=
    (Measurable.of_eval fun t => (measurable_oneGap t).neg : Measurable fun (r : Radial) (t : ℝ≥0) => -r.oneGap t) hB
  have hG := ((planeLaw hk hw).2.2 s).2.2.2.2.2.2 A' B' hA' hB'
  have e1 : {a : PlaneRay | a.record (w - 2) s ∈ A' ∧ a.inward s ∈ B'} =
      (fun a : PlaneRay => (stopAt s a.X, startAt s a.X)) ⁻¹' A ×ˢ B := by
    ext a
    have e2 : (fun t => -(a.inward s).oneGap t) = startAt s a.X := by
      funext t; simp [Radial.oneGap, PlaneRay.inward, startAt]
    change _ ∧ (fun t => -(a.inward s).oneGap t) ∈ B ↔ _
    rw [e2]
    rfl
  rw [← e1]
  refine hG.trans ?_
  change ∫⁻ a in (fun a : PlaneRay => stopAt s a.X) ⁻¹' A, _ ∂_ = _
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_gap_mem hk hw] with a ha
  change radial k (-0) (a.initial (w - 2) s) B' = gapKer hk hw (stopAt s a.X s) B
  rw [radial_gap hk hw a s (ha.2 s) hB]
  simp [stopAt]

/-- The joint law of past and future gives the Markov property in the form of file B. -/
theorem isMarkovPath_of_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ → ℝ}
    (hX : Measurable X) (K : Kernel ℝ (ℝ≥0 → ℝ)) [IsMarkovKernel K]
    (h : ∀ s, P.map (fun a => (stopAt s (X a), startAt s (X a))) =
      (P.map (fun a => stopAt s (X a))) ⊗ₘ K.comap (fun x : ℝ → ℝ => x s) (measurable_pi_apply s)) : IsMarkovPath P X K := by
  intro s F Φ hF hΦ
  have hm1 : Measurable (fun a => stopAt s (X a)) := (measurable_stopAt s).comp hX
  have hm2 : Measurable (fun a => startAt s (X a)) := (measurable_startAt s).comp hX
  have hf : Measurable (fun z : (ℝ → ℝ) × (ℝ≥0 → ℝ) => F z.1 * Φ z.2) := (hF.comp measurable_fst).mul (hΦ.comp measurable_snd)
  have hΨ : Measurable (fun x : ℝ → ℝ => ∫⁻ y, Φ y ∂K (x s)) := (hΦ.lintegral_kernel (κ := K)).comp (measurable_pi_apply s)
  have h1 := lintegral_map (μ := P) hf (hm1.prodMk hm2)
  have h2 := lintegral_map (μ := P) (hF.mul hΨ) hm1
  rw [h, Measure.lintegral_compProd hf] at h1
  have h3 (x : ℝ → ℝ) : ∫⁻ y, F x * Φ y ∂(K.comap (fun x : ℝ → ℝ => x s) (measurable_pi_apply s)) x = F x * ∫⁻ y, Φ y ∂K (x s) := by
    rw [lintegral_const_mul _ hΦ, Kernel.comap_apply]
  simp only [h3] at h1
  refine h1.symm.trans (h2.trans ?_)
  simp [stopAt]

/-- **The gap of the ray is a Markov process** with the kernel `gapKer`. -/
theorem markov (hk : 0 < k) (hw : 0 < w) : IsMarkovPath (wpLaw k (w - 2) 0) PlaneRay.X (gapKer hk hw) := by
  have := (planeLaw hk hw).1
  exact isMarkovPath_of_joint measurable_planeX _ (joint_law hk hw)

end MoT.S07F
