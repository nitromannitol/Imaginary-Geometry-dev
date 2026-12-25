import MoT.S07EB
import MoT.S07N4E
import MoT.S07EA

/-!
# 7.5, part C: the chord as a function of a path of Wiener law

`exists_stage`: under the law of the chord `SLE_k(0; w-2)` there is a map `β` of the stage, of Wiener law, such that the driver and the force
point are almost surely `wP`, `oP` of the canonical Bessel path of coefficient `w/k` driven by `β`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07E

/-- The driving path of the gap over `γ`, from the driver and the force point. -/
def drv (γ ρ : ℝ) (W O : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := -((W t - ρ * ∫ r in (0 : ℝ)..t, (W r.toNNReal - O r.toNNReal)⁻¹) / γ)

theorem drv_eq {γ ρ : ℝ} (hγ : 0 < γ) {b W O : ℝ≥0 → ℝ} (h : S07N4.Fwd γ ρ .right b W O) (t : ℝ≥0) : drv γ ρ W O t = -b t := by
  have e := h.drive t
  simp only [div_eq_mul_inv] at e
  rw [intervalIntegral.integral_const_mul] at e
  have := hγ.ne'
  rw [drv, e]; field_simp; ring

/-- Two a.e. measurable functions which agree along a map agree for its law. -/
theorem ae_eq_of_comp {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {Q : Measure Ω} {X : Ω → S} (hX : AEMeasurable X Q) {f g : S → ℝ}
    (hf : AEMeasurable f (Q.map X)) (hg : AEMeasurable g (Q.map X)) (h : ∀ᵐ ω ∂Q, f (X ω) = g (X ω)) : f =ᵐ[Q.map X] g := by
  have h1 : hf.mk f =ᵐ[Q.map X] hg.mk g := by
    refine (ae_map_iff hX (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2 ?_
    filter_upwards [h, ae_of_ae_map hX hf.ae_eq_mk, ae_of_ae_map hX hg.ae_eq_mk] with ω h2 h3 h4
    rw [← h3, ← h4, h2]
  exact hf.ae_eq_mk.trans (h1.trans hg.ae_eq_mk.symm)

theorem measurable_oP (γ : ℝ) (t : ℝ≥0) : Measurable fun x : HalfPath => oP γ x t :=
  (S07N4.measurable_primitive (F := fun s (x : HalfPath) => x s) t (fun s _ => S04L2.measurable_evalP s) fun x => x.continuous).const_mul _

variable {γ w : ℝ} {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace HalfPath)} {X : ℝ≥0 → HalfPath → ℝ} {ℓ : ℝ≥0 → HalfPath → ℝ≥0}

theorem exists_stage (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (_hw' : w < γ ^ 2 / 2) (h : Canon (w / γ ^ 2) 𝓕 X ℓ) :
    ∃ β : Stage → HalfPath, AEMeasurable β (stageLaw (γ ^ 2) (.one .right 0 (w - 2))) ∧
      (stageLaw (γ ^ 2) (.one .right 0 (w - 2))).map β = wiener ∧
      ∀ᵐ a ∂stageLaw (γ ^ 2) (.one .right 0 (w - 2)), a.W = wP γ (X · (β a)) ∧ a.V .right 0 = oP γ (X · (β a)) := by
  have hγ0 := hγ.1
  have hk : ordinary (γ ^ 2) := ⟨by positivity, by nlinarith [hγ.1, hγ.2]⟩
  have ha : 0 < w / γ ^ 2 := div_pos hw hk.1
  have hword : Sk07.OneForce .right (w - 2) (.one .right 0 (w - 2)) := .one
  have hleg := S07N4.legal_oneForce (by linarith) hword
  have hready := Lib.N5_2.ready_of_legal hleg
  have hfacts := Lib.N7_2Fin.ae_facts hk hready
  obtain ⟨e, A, ⟨hXm, ⟨F, B₀, hP₀, hE⟩, -⟩, -, hmap⟩ := Lib.N2_6.isStageLaw_stageLaw hk.1 hready.1
  rw [← hmap] at hfacts ⊢
  have hF : ∀ᵐ ω ∂e.law, S07N4.Fwd γ (w - 2) .right (B₀ · ω) (A ω).W ((A ω).V .right 0) := by
    filter_upwards [ae_of_ae_map hXm.aemeasurable hfacts, hE.2.2.2.2] with ω h1 h2
    exact S07N4.fwd_of_path hγ0 hword (h1.2.2.2.2.2 hleg) h1.1 h2
  let Wc : Stage → HalfPath := fun a => ⟨Lib.StageLaw.reg a.W, Lib.StageLaw.continuous_reg _⟩
  let Vc : Stage → HalfPath := fun a => ⟨Lib.StageLaw.reg (a.V .right 0), Lib.StageLaw.continuous_reg _⟩
  have hW : ∀ t, Measurable fun a => Wc a t := fun t =>
    (measurable_pi_apply t).comp (Lib.StageLaw.measurable_reg (X := fun t (a : Stage) => a.W t) fun t => Lib.StageMarkov.stW t)
  have hV : ∀ t, Measurable fun a => Vc a t := fun t =>
    (measurable_pi_apply t).comp (Lib.StageLaw.measurable_reg (X := fun t (a : Stage) => a.V .right 0 t) fun t => Lib.StageMarkov.stV .right 0 t)
  let D : ℝ≥0 → Stage → ℝ := fun t a => drv γ (w - 2) (Wc a) (Vc a) t
  have hD : ∀ t, Measurable (D t) := fun t =>
    (((hW t).sub ((S07N4.measurable_primitive (F := fun s a => Wc a s - Vc a s) t (fun s _ => (hW s).sub (hV s))
      fun a => (Wc a).continuous.sub (Vc a).continuous).const_mul _)).div_const _).neg
  let β : Stage → HalfPath := fun a => ⟨Lib.StageLaw.reg (D · a), Lib.StageLaw.continuous_reg _⟩
  have hβ : ∀ μ : Measure Stage, AEMeasurable β μ := fun μ => S04B1.aemeasurable_path _ fun t =>
    ((measurable_pi_apply t).comp (Lib.StageLaw.measurable_reg hD)).aemeasurable
  have hβA : ∀ᵐ ω ∂e.law, β (A ω) = Lev.toC fun t => -Side.right.sign * B₀ t ω := by
    filter_upwards [hF, hE.1.1.cont] with ω h1 h2
    have e1 : (D · (A ω)) = fun t => -B₀ t ω := by
      funext t
      show drv γ (w - 2) (Lib.StageLaw.reg (A ω).W) (Lib.StageLaw.reg ((A ω).V .right 0)) t = _
      rw [Lib.StageLaw.reg_eq h1.contW, Lib.StageLaw.reg_eq h1.contO]
      exact drv_eq hγ0 h1 t
    have hn : Continuous fun t => -B₀ t ω := h2.neg
    ext t
    show Lib.StageLaw.reg (D · (A ω)) t = _
    rw [S04L2.toC_apply (by simpa [Side.sign] using hn), e1, Lib.StageLaw.reg_eq hn]
    simp [Side.sign]
  have hlaw : (e.law.map A).map β = wiener := by
    rw [AEMeasurable.map_map_of_aemeasurable (hβ _) hXm.aemeasurable]
    exact (Measure.map_congr hβA).trans (law_path (S07N4.isBrownianReal_sign hE.1.1 .right)).2
  refine ⟨β, hβ _, hlaw, ?_⟩
  -- the canonical path as a measurable function
  have hXc : AEMeasurable (fun w => (Lev.toC (X · w) : HalfPath)) wiener := S04B1.aemeasurable_path _ fun t =>
    ((h.adapted t).mono (𝓕.le t) le_rfl).aemeasurable.congr (h.bessel.mono fun w hw => (S04L2.toC_apply hw.1 t).symm)
  have hbes := h.bessel
  rw [← hlaw] at hXc hbes
  have hbes := ae_of_ae_map (hβ _) hbes
  have hXβ := hXc.comp_aemeasurable (hβ (e.law.map A))
  have good : ∀ᵐ ω ∂e.law, (A ω).W = wP γ (X · (β (A ω))) ∧ (A ω).V .right 0 = oP γ (X · (β (A ω))) := by
    filter_upwards [hF, hβA, ae_of_ae_map hXm.aemeasurable hbes, hE.1.1.cont] with ω h1 h2 h3 h4
    have h5 := h1.bessel hγ0
    have e1 : (coord · (β (A ω))) = fun t => -Side.right.sign * B₀ t ω := by
      funext t
      show β (A ω) t = _
      rw [h2]
      exact S04L2.toC_apply (f := fun t => -Side.right.sign * B₀ t ω) (continuous_const.mul h4) t
    rw [e1] at h3
    have e2 : S07N4.gap γ .right (A ω).W ((A ω).V .right 0) = (X · (β (A ω))) := h5.eq ha h3
    have e3 : (A ω).V .right 0 = oP γ (X · (β (A ω))) := by
      funext t
      rw [h1.force_gap hγ0 t, e2, oP]; simp [Side.sign]
    refine ⟨funext fun t => ?_, e3⟩
    have := S07N4.gap_mul hγ0 .right (A ω).W ((A ω).V .right 0) t
    rw [e2] at this
    simp only [Side.sign, one_mul] at this
    rw [wP, ← e3]; linarith
  have c1 : ∀ t, ∀ᵐ a ∂e.law.map A, a.V .right 0 t = oP γ (Lev.toC (X · (β a))) t := fun t =>
    ae_eq_of_comp hXm.aemeasurable (Lib.StageMarkov.stV .right 0 t).aemeasurable ((measurable_oP γ t).comp_aemeasurable hXβ) (by
      filter_upwards [good, ae_of_ae_map hXm.aemeasurable hbes] with ω h1 h2
      rw [h1.2]
      exact congrArg (fun x : ℝ≥0 → ℝ => oP γ x t) (funext fun s => (S04L2.toC_apply h2.1 s).symm))
  have c2 : ∀ t, ∀ᵐ a ∂e.law.map A, a.W t = wP γ (Lev.toC (X · (β a))) t := fun t =>
    ae_eq_of_comp hXm.aemeasurable (Lib.StageMarkov.stW t).aemeasurable
      (((measurable_oP γ t).sub ((S04L2.measurable_evalP t).const_mul γ)).comp_aemeasurable hXβ) (by
      filter_upwards [good, ae_of_ae_map hXm.aemeasurable hbes] with ω h1 h2
      rw [h1.1]
      exact congrArg (fun x : ℝ≥0 → ℝ => wP γ x t) (funext fun s => (S04L2.toC_apply h2.1 s).symm))
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  filter_upwards [hfacts, hbes, ae_all_iff.2 fun n => c1 (q n), ae_all_iff.2 fun n => c2 (q n)] with a h1 h2 h3 h4
  have e1 : (Lev.toC (X · (β a)) : ℝ≥0 → ℝ) = (X · (β a)) := funext fun s => S04L2.toC_apply h2.1 s
  rw [e1] at h3 h4
  have k1 : Continuous (oP γ (X · (β a))) := continuous_oP h2.2.2.2.1
  have hd : DenseRange q := TopologicalSpace.denseRange_denseSeq _
  exact ⟨hd.equalizer h1.1.1 (k1.sub (continuous_const.mul h2.1)) (funext h4), hd.equalizer (h1.1.2.1 _ _) k1 (funext h3)⟩

end MoT.S07E
