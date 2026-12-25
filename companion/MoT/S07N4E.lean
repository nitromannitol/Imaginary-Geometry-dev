import MoT.S07N4B
import MoT.S07N4D
import MoT.S04B4

/-!
# 7.4, part E: the law of the reversed driver

The normalized gap of the chord is the Bessel process of coefficient `w/k` from zero; that of the killed reverse driver is the killed Bessel
process of coefficient `1 - w/k`. By 4.B4 the second one is the first one read backwards from its last visit to `z₀/γ`; both marked drivers are
the same function `rebuild` of these paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07N4

open Sk07

/-! ## Measurability of the stopped data of a stage -/

theorem lastAt_eq {γ z₀ : ℝ} (hγ : 0 < γ) {s : Side} {a : Stage} (h : ∀ t, 0 ≤ s.sign * (a.V s 0 t - a.W t)) :
    lastAt s z₀ a = Lev.lastVisit (gap γ s a.W (a.V s 0)) (z₀ / γ) := by
  unfold lastAt Lev.lastVisit
  congr 1; ext t
  simp only [mem_ofPred_eq, gap, abs_eq_sign (h t), div_left_inj' hγ.ne']

theorem aemeasurable_stage {μ : Measure Stage} (s : Side) (z₀ : ℝ) (h : ∀ᵐ a ∂μ, Continuous a.W ∧ Continuous (a.V s 0)) :
    AEMeasurable (fun a : Stage => (lastAt s z₀ a, fwdPath s a (lastAt s z₀ a))) μ := by
  let Wc : Stage → HalfPath := fun a => ⟨Lib.StageLaw.reg a.W, Lib.StageLaw.continuous_reg _⟩
  let Vc : Stage → HalfPath := fun a => ⟨Lib.StageLaw.reg (a.V s 0), Lib.StageLaw.continuous_reg _⟩
  let D : Stage → HalfPath := fun a => ⟨fun t => |Vc a t - Wc a t|, by fun_prop⟩
  have hW : ∀ t, Measurable fun a => Wc a t := fun t =>
    (measurable_pi_apply t).comp (Lib.StageLaw.measurable_reg (X := fun t (a : Stage) => a.W t) fun t => Lib.StageMarkov.stW t)
  have hV : ∀ t, Measurable fun a => Vc a t := fun t =>
    (measurable_pi_apply t).comp (Lib.StageLaw.measurable_reg (X := fun t (a : Stage) => a.V s 0 t) fun t => Lib.StageMarkov.stV s 0 t)
  have hWc : AEMeasurable Wc μ := S04B1.aemeasurable_path _ fun t => (hW t).aemeasurable
  have hVc : AEMeasurable Vc μ := S04B1.aemeasurable_path _ fun t => (hV t).aemeasurable
  have hD : AEMeasurable D μ := S04B1.aemeasurable_path _ fun t => (continuous_abs.measurable.comp ((hV t).sub (hW t))).aemeasurable
  have hL : AEMeasurable (fun a => Lev.lastVisit (D a) z₀) μ := (S04L2.measurable_lastVisit z₀).comp_aemeasurable hD
  have hf : AEMeasurable (fun a => (Lev.lastVisit (D a) z₀, fun t : ℝ≥0 => (Wc a (min t (Lev.lastVisit (D a) z₀)),
      Vc a (min t (Lev.lastVisit (D a) z₀))))) μ := by
    have hQ : Measurable fun q : ℝ≥0 × HalfPath × HalfPath => (q.1, fun t : ℝ≥0 => (q.2.1 (min t q.1), q.2.2 (min t q.1))) := by
      refine measurable_fst.prodMk (measurable_pi_iff.2 fun t => ?_)
      have ht : Measurable fun q : ℝ≥0 × HalfPath × HalfPath => min t q.1 := measurable_const.min measurable_fst
      exact (continuous_evalP.measurable.comp ((measurable_fst.comp measurable_snd).prodMk ht)).prodMk
        (continuous_evalP.measurable.comp ((measurable_snd.comp measurable_snd).prodMk ht))
    exact hQ.comp_aemeasurable (hL.prodMk (hWc.prodMk hVc))
  refine hf.congr ?_
  filter_upwards [h] with a ha
  have e1 : ∀ t, Wc a t = a.W t := fun t => congrFun (Lib.StageLaw.reg_eq ha.1) t
  have e2 : ∀ t, Vc a t = a.V s 0 t := fun t => congrFun (Lib.StageLaw.reg_eq ha.2) t
  have e3 : Lev.lastVisit (D a) z₀ = lastAt s z₀ a := by
    unfold Lev.lastVisit lastAt
    congr 1; ext t
    show |Vc a t - Wc a t| = z₀ ↔ _
    rw [e1, e2]; rfl
  rw [e3]
  exact Prod.ext rfl (funext fun t => Prod.ext (e1 _) (e2 _))

/-! ## The two sides on one path -/

theorem isBrownianReal_sign {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P) (s : Side) :
    IsBrownianReal (fun t ω => -s.sign * B t ω) P := by
  cases s
  · simpa [Side.sign] using h
  · convert h.neg using 3; simp [Side.sign]

theorem Fwd.rebuild_eq {γ ρ z₀ : ℝ} (hγ : 0 < γ) {s : Side} {b : ℝ≥0 → ℝ} {a : Stage} (h : Fwd γ ρ s b a.W (a.V s 0)) :
    rebuild γ s.sign (Lev.lastVisit (gap γ s a.W (a.V s 0)) (z₀ / γ),
      Lev.toC fun t => gap γ s a.W (a.V s 0) (Lev.lastVisit (gap γ s a.W (a.V s 0)) (z₀ / γ) - t)) =
      (lastAt s z₀ a, fwdPath s a (lastAt s z₀ a)) := by
  rw [← lastAt_eq hγ h.side]
  set L := lastAt s z₀ a
  have hc : Continuous fun t => gap γ s a.W (a.V s 0) (L - t) := by
    have := h.contW; have := h.contO; unfold gap; fun_prop
  refine S07N4.rebuild_eq (W := a.W) (O := a.V s 0) (fun t ht => ?_) fun t ht => ?_
  · rw [h.force_gap hγ t]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
    show _ = (Lev.toC _ (L - u.toNNReal))⁻¹
    rw [S04L2.toC_apply hc, tsub_tsub_cancel_of_le ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)]
  · rw [S04L2.toC_apply hc, tsub_tsub_cancel_of_le ht]
    exact gap_mul hγ s _ _ t

/-- The hypotheses of 7.4, path by path. -/
theorem rev_of_killed {γ w z₀ : ℝ} {s : Side} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {B U V : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0} (h : Killed γ w s z₀ P 𝓕 B U V T) :
    ∀ᵐ ω ∂P, Rev γ w z₀ s (B · ω) (U · ω) (V · ω) (T ω) := by
  filter_upwards [h.driver.marked, h.driver.drive, h.startU, h.startV, h.hit] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## The theorem -/

theorem reversed_driver_aux {γ w z₀ : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hz : 0 < z₀) {s : Side} {word : Word}
    (hword : OneForce s (w - 2) word)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {B U V : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0} (h : Killed γ w s z₀ P 𝓕 B U V T) :
    IdentDistrib (fun ω => (T ω, revPath (U · ω) (V · ω) (T ω)))
      (fun a : Stage => (lastAt s z₀ a, fwdPath s a (lastAt s z₀ a))) P (stageLaw (γ ^ 2) word) := by
  have hγ0 := hγ.1
  have hk : ordinary (γ ^ 2) := ⟨by positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hw0 : 0 < w := lt_trans (by positivity) hw
  have hleg : word.legal := legal_oneForce (by linarith) hword
  have hready := Lib.N5_2.ready_of_legal hleg
  have hfacts := Lib.N7_2Fin.ae_facts hk hready
  obtain ⟨e, X, ⟨hXm, ⟨F, B₀, hP₀, hE⟩, -⟩, -, hmap⟩ := Lib.N2_6.isStageLaw_stageLaw hk.1 hready.1
  rw [← hmap] at hfacts
  have hF : ∀ᵐ ω ∂e.law, Fwd γ (w - 2) s (B₀ · ω) (X ω).W ((X ω).V s 0) := by
    filter_upwards [ae_of_ae_map hXm.aemeasurable hfacts, hE.2.2.2.2] with ω h1 h2
    exact fwd_of_path hγ0 hword (h1.2.2.2.2.2 hleg) h1.1 h2
  have hR := rev_of_killed h
  have ha : 1 - w / γ ^ 2 < 1 / 2 := by
    have : 1 / 2 < w / γ ^ 2 := by rw [lt_div_iff₀ hk.1]; linarith
    linarith
  have hu : 0 < z₀ / γ := div_pos hz hγ0
  have hB4 := (S04B4.reversal ha hu (P := e.law) (P' := P) (isBrownianReal_sign hE.1.1 s)
    (X := fun t ω => gap γ s (X ω).W ((X ω).V s 0) t)
    (by filter_upwards [hF] with ω hω; rw [sub_sub_cancel]; exact hω.bessel hγ0)
    (isBrownianReal_sign h.driver.brown s) (V := fun t ω => stopped γ s (U · ω) (V · ω) (T ω) t) (ζ := fun ω => (T ω : ℝ≥0∞))
    (fun t => by
      have hT := measurable_of_stop h.driver.stop
      have h1 := aemeasurable_stop (P := P) (fun t => (h.driver.adaptedV t).mono (𝓕.le t) le_rfl) hT (hR.mono fun ω hω => hω.marked.contV) t
      have h2 := aemeasurable_stop (P := P) (fun t => (h.driver.adaptedU t).mono (𝓕.le t) le_rfl) hT (hR.mono fun ω hω => hω.marked.contU) t
      exact ((h1.sub h2).const_mul _).div_const _)
    (by
      filter_upwards [hR] with ω hω
      refine ⟨hω.continuous, hω.start, fun t ht => ⟨hω.pos hγ0 hz (ENNReal.coe_lt_coe.1 ht), hω.gap_eq hγ0 (ENNReal.coe_lt_coe.1 ht).le⟩,
        fun t ht => hω.after (ENNReal.coe_le_coe.1 ht)⟩)).2.2
  have h1 := hB4.symm.comp (measurable_rebuild γ s.sign)
  have eL : (rebuild γ s.sign ∘ fun ω => ((T ω : ℝ≥0∞).toNNReal, Lev.toC fun t => stopped γ s (U · ω) (V · ω) (T ω) t)) =ᵐ[P]
      fun ω => (T ω, revPath (U · ω) (V · ω) (T ω)) := by
    filter_upwards [hR] with ω hω
    simp only [Function.comp_apply, ENNReal.toNNReal_coe]
    exact hω.rebuild_eq hγ0
  have eR := hF.mono fun ω hω => hω.rebuild_eq (z₀ := z₀) hγ0
  have hm : AEMeasurable (fun a : Stage => (lastAt s z₀ a, fwdPath s a (lastAt s z₀ a))) (e.law.map X) :=
    aemeasurable_stage s z₀ (hfacts.mono fun a ha => ⟨ha.1.1, ha.1.2.1 s 0⟩)
  rw [← hmap]
  refine ⟨h1.aemeasurable_fst.congr eL, hm, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hm hXm.aemeasurable, ← Measure.map_congr eL, h1.map_eq]
  exact Measure.map_congr eR

end MoT.S07N4
