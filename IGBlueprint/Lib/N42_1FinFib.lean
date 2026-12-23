import IGBlueprint.Lib.N42_1FinSS2
import IGBlueprint.Lib.N37_3Kern0

/-!
# Node 42.1: the record and the field, read on their joint law

The two statements on a coupled stage at an own test (`record_char`, `active_char`) only depend on the
joint law `coupled k w` of the stage and the field. They are transported to any probability space
carrying a pair with this law (`fib_char`, `fib_active`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N4_1Diff InteractingSLE

/-- **A conditional expectation read on the joint law.** -/
theorem condExp_transfer {Ω₁ Ω₂ R V : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    [MeasurableSpace R] [MeasurableSpace V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω₁} {κ : Measure Ω₂}
    [IsFiniteMeasure P] [IsFiniteMeasure κ] {r₁ : Ω₁ → R} {r₂ : Ω₂ → R} {Y₁ : Ω₁ → V} {Y₂ : Ω₂ → V}
    (hr₁ : Measurable r₁) (hr₂ : Measurable r₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hlaw : P.map (fun ω => (r₁ ω, Y₁ ω)) = κ.map fun ω => (r₂ ω, Y₂ ω)) {f : V → E}
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω => f (Y₁ ω)) P) {G : R → E}
    (hG : StronglyMeasurable G)
    (h : P[fun ω => f (Y₁ ω) | MeasurableSpace.comap r₁ inferInstance] =ᵐ[P] fun ω => G (r₁ ω)) :
    κ[fun ω => f (Y₂ ω) | MeasurableSpace.comap r₂ inferInstance] =ᵐ[κ] fun ω => G (r₂ ω) := by
  have hp₁ : Measurable fun ω => (r₁ ω, Y₁ ω) := hr₁.prodMk hY₁
  have hp₂ : Measurable fun ω => (r₂ ω, Y₂ ω) := hr₂.prodMk hY₂
  have hfs : StronglyMeasurable fun p : R × V => f p.2 := hf.comp_measurable measurable_snd
  have hGs : StronglyMeasurable fun p : R × V => G p.1 := hG.comp_measurable measurable_fst
  have hiL : Integrable (fun p : R × V => f p.2) (P.map fun ω => (r₁ ω, Y₁ ω)) :=
    (integrable_map_measure hfs.aestronglyMeasurable hp₁.aemeasurable).2 hint
  have hGi : Integrable (fun ω => G (r₁ ω)) P := integrable_condExp.congr h
  have hGL : Integrable (fun p : R × V => G p.1) (P.map fun ω => (r₁ ω, Y₁ ω)) :=
    (integrable_map_measure hGs.aestronglyMeasurable hp₁.aemeasurable).2 hGi
  have hi₂ : Integrable (fun ω => f (Y₂ ω)) κ := by
    rw [hlaw] at hiL
    exact (integrable_map_measure hfs.aestronglyMeasurable hp₂.aemeasurable).1 hiL
  have hG₂ : Integrable (fun ω => G (r₂ ω)) κ := by
    rw [hlaw] at hGL
    exact (integrable_map_measure hGs.aestronglyMeasurable hp₂.aemeasurable).1 hGL
  refine (ae_eq_condExp_of_forall_setIntegral_eq hr₂.comap_le hi₂ (fun _ _ _ => hG₂.integrableOn)
    ?_ ?_).symm
  · rintro _ ⟨C, hC, rfl⟩ -
    have hCm : MeasurableSet (Prod.fst ⁻¹' C : Set (R × V)) := measurable_fst hC
    have e₁ : ∀ {g : R × V → E}, StronglyMeasurable g →
        ∫ ω in r₁ ⁻¹' C, g (r₁ ω, Y₁ ω) ∂P = ∫ ω in r₂ ⁻¹' C, g (r₂ ω, Y₂ ω) ∂κ := by
      intro g hg
      have a1 := setIntegral_map (μ := P) hCm hg.aestronglyMeasurable hp₁.aemeasurable
      have a2 := setIntegral_map (μ := κ) hCm hg.aestronglyMeasurable hp₂.aemeasurable
      rw [hlaw] at a1
      exact a1.symm.trans a2
    have b1 := e₁ hfs
    have b2 := e₁ hGs
    simp only at b1 b2
    rw [← b1, ← b2, ← setIntegral_condExp hr₁.comap_le hint ⟨C, hC, rfl⟩]
    exact setIntegral_congr_ae (hr₁ hC) (h.mono fun ω h1 _ => h1.symm)
  · exact (hG.comp_measurable (comap_measurable r₂)).aestronglyMeasurable

/-- The record of a stage at an own test. -/
def recT (T : Stage → ℝ≥0∞) (a : Stage) : Stage × Bool := core (normS a) (min (T a) a.life)

theorem measurable_recT {T : Stage → ℝ≥0∞} (hT : Measurable T) : Measurable (recT T) := by
  have h : Measurable fun a : Stage => core (normS a) (min (T a) a.life) :=
    measurable_core_norm measurable_id hT
  exact h

theorem recT_life (T : Stage → ℝ≥0∞) (a : Stage) : (recT T a).1.life = min (T a) a.life :=
  cutStage_life (by rw [normS_life]; exact min_le_right _ _)

theorem recT_eq {w : Word} (T : Stage → ℝ≥0∞) {a : Stage} (ha : N2_3.Regular w a) :
    recT T a = core a (min (T a) a.life) := by
  unfold recT; rw [normS_eq (good_of_regular ha)]

/-- The active field at an own test. -/
def actT (k : ℝ) (T : Stage → ℝ≥0∞) (p : Stage × HField) : HField :=
  (fixS p.1).active k p.2 (min (T p.1) p.1.life).toNNReal

theorem measurable_actT (k : ℝ) {T : Stage → ℝ≥0∞} (hT : Measurable T) : Measurable (actT k T) :=
  N37_3Hc.measurable_active' (measurable_fixS.comp measurable_fst) (fun p => fixS_cont p.1)
    (fun p => fixS_zero p.1) (ENNReal.measurable_toNNReal.comp
      ((hT.comp measurable_fst).min (PathMeasurable.measurable_life.comp measurable_fst)))
    measurable_snd k

/-- The mean of the word carried by a record, tested. -/
def recMean (k : ℝ) (w : Word) (φ : HTest) (p : Stage × Bool) : ℝ := ∫ z, N37_3K0.meanK k w p.1 z * φ z

theorem recMean_core {k : ℝ} {w : Word} {a : Stage} (ha : N2_3.Regular w a) {s : ℝ≥0∞} (hs : s ≤ a.life)
    (φ : HTest) :
    recMean k w φ (core a s) = ∫ z, (a.reword w s.toNNReal).mean k z * φ z := by
  have hg := good_of_regular ha
  have hc : Cont (cutStage a s) := Cont.cutStage ⟨hg.1, hg.2.1⟩ s
  have h1 := N37_3K0.eqOn_meanK_reword (k := k) (w := w) (a := cutStage a s) hc.1.1 hc.1.2
  have e : (cutStage a s).reword w (N37_3K0.lifeT (cutStage a s)) = a.reword w s.toNNReal := by
    have h2 : N37_3K0.lifeT (cutStage a s) = s.toNNReal := by unfold N37_3K0.lifeT; rw [cutStage_life hs]
    have h3 : cutT s.toNNReal s = s.toNNReal := by
      by_cases h : s = ⊤
      · rw [h]; exact cutT_top _
      · rw [cutT_of_lt (ENNReal.coe_toNNReal h).le]
    rw [h2]
    unfold Stage.reword
    simp only [Drive.left, Drive.right]
    congr 1 <;>
    · congr 1; funext i
      show ((cutStage a s).V _ _ _ - (cutStage a s).W _, _) = _
      rw [cutStage_V, cutStage_W, h3]
  rw [e] at h1
  exact N37_3K0.integral_eq_of_eqOn h1 φ

/-- **The two statements on an experiment**, for the record at an own test. -/
theorem exp_char {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {w : Word}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) {T : Stage → ℝ≥0∞} (hT : OwnT T)
    (φ : HTest) :
    P[fun ω => cis (h ω φ) | observed (recT T ∘ X)] =ᵐ[P]
      (fun ω => charGaussian (P[fun ω => h ω φ | observed (recT T ∘ X)] ω) (recCov φ (recT T (X ω)))) ∧
    ∀ᵐ ω ∂P, (recT T (X ω)).1.life < ⊤ →
      P[fun ω => cis (actT k T (X ω, h ω) φ) | observed (recT T ∘ X)] ω =
        charGaussian (recMean k w φ (recT T (X ω))) (greenCov QuantumZipper.H φ φ) := by
  have : IsProbabilityMeasure P := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have hφ := LQGMetric.measurable_distOn_apply (U := hWin) φ
  have r := N2_2.recordedDrive_of_coupling hC
  have hreg := regular_ae hC hfg
  set S : Ω → ℝ≥0∞ := minT (fun ω => T (X ω)) fun ω => (X ω).life with hS
  have hSm : Measurable S := (hT.meas.comp hXm).min (PathMeasurable.measurable_life.comp hXm)
  have hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life := Eventually.of_forall fun ω => min_le_right _ _
  have hSt := isStoppingTime_test hC hk hw hXm hfg r hT
  have hrm : Measurable (recT T ∘ X) := (measurable_recT hT.meas).comp hXm
  have hrec : ∀ᵐ ω ∂P, core (X ω) (S ω) = (recT T ∘ X) ω := by
    filter_upwards [hreg] with ω h1
    exact (recT_eq T h1).symm
  have hσ : coreInfo P X S = readSigma P (recT T ∘ X) := readSigma_congr hrec
  have hY1 : Integrable (fun ω => cis (h ω φ)) P := integrable_cis (hφ.comp hhm).aestronglyMeasurable
  have hY2 : Integrable (fun ω => h ω φ) P := integrable_field hC φ
  have hY3 : Integrable (fun ω => cis (actT k T (X ω, h ω) φ)) P :=
    integrable_cis (hφ.comp ((measurable_actT k hT.meas).comp (hXm.prodMk hhm))).aestronglyMeasurable
  constructor
  · have h1 := record_char hC hk hw hXm hfg r hSm hSl hSt φ
    rw [hσ] at h1
    filter_upwards [h1, condExp_readSigma hrm hY1, condExp_readSigma hrm hY2, hreg] with ω a1 a2 a3 a4
    rw [← a2, a1, a3, recT_eq T a4, recCov_core a4 (min_le_right _ _)]
    rfl
  · have h1 := active_char hC hk hw hXm hfg r hSm hSt hSl φ
    rw [hσ] at h1
    have e1 : (fun ω => cis ((fixS (X ω)).active k (h ω) (S ω).toNNReal φ)) =
        fun ω => cis (actT k T (X ω, h ω) φ) := rfl
    rw [e1] at h1
    filter_upwards [h1, condExp_readSigma hrm hY3, hreg] with ω a1 a2 a4 a5
    rw [recT_life] at a5
    rw [← a2, a1 a5, recT_eq T a4, recMean_core a4 (min_le_right _ _)]
    rfl

section Fib

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] {k : ℝ} {w : Word}
  {a : Ω → Stage} {g : Ω → HField} (hk : 0 < k) (hw : w.ready) (ha : Measurable a) (hg : Measurable g)
  (hlaw : κ.map (fun ω => (a ω, g ω)) = coupled k w) {T : Stage → ℝ≥0∞} (hT : OwnT T)

include hk hw ha hg hlaw hT

/-- **The conditional character of the field given the record at an own test.** -/
theorem fib_char (φ : HTest) :
    κ[fun ω => cis (g ω φ) | observed (recT T ∘ a)] =ᵐ[κ]
      fun ω => charGaussian (κ[fun ω => g ω φ | observed (recT T ∘ a)] ω) (recCov φ (recT T (a ω))) := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hl⟩ := N37_3.coupled_spec hk hw.1
  have : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have hφ := LQGMetric.measurable_distOn_apply (U := hWin) φ
  have hrm := measurable_recT hT.meas
  have hlaw' : e.law.map (fun ω => ((recT T ∘ X) ω, h ω φ)) = κ.map fun ω => ((recT T ∘ a) ω, g ω φ) := by
    have hm : Measurable fun p : Stage × HField => (recT T p.1, p.2 φ) :=
      (hrm.comp measurable_fst).prodMk (hφ.comp measurable_snd)
    have e1 := Measure.map_map (μ := e.law) hm (hXm.prodMk hhm)
    have e2 := Measure.map_map (μ := κ) hm (ha.prodMk hg)
    rw [hl] at e1; rw [hlaw] at e2
    exact e1.symm.trans e2
  have h1 := (exp_char hk hw hC hXm hfg hT φ).1
  obtain ⟨m, hm, hmae⟩ := exists_factor (P := e.law) (F := recT T ∘ X) (hrm.comp hXm)
    (f := e.law[fun ω => h ω φ | observed (recT T ∘ X)])
    ((stronglyMeasurable_condExp.mono (observed_le_readSigma (hrm.comp hXm))).aestronglyMeasurable)
  have h2 := condExp_transfer (hrm.comp hXm) (hrm.comp ha) (hφ.comp hhm) (hφ.comp hg) hlaw'
    (f := fun x : ℝ => x) stronglyMeasurable_id (integrable_field hC φ) hm.stronglyMeasurable hmae
  have h3 := condExp_transfer (hrm.comp hXm) (hrm.comp ha) (hφ.comp hhm) (hφ.comp hg) hlaw'
    (f := cis) measurable_cis.stronglyMeasurable (integrable_cis (hφ.comp hhm).aestronglyMeasurable)
    (G := fun x => charGaussian (m x) (recCov φ x))
    (N4_5L.continuous_charGaussian.measurable.comp (hm.prodMk (measurable_recCov φ))).stronglyMeasurable
    (by filter_upwards [h1, hmae] with ω a1 a2; exact a1.trans (by rw [a2]; rfl))
  filter_upwards [h2, h3] with ω a1 a2
  refine a2.trans ?_
  rw [← show κ[fun ω => g ω φ | observed (recT T ∘ a)] ω = m ((recT T ∘ a) ω) from a1]
  rfl

/-- **The conditional character of the active field given the record at an own test.** -/
theorem fib_active (φ : HTest) :
    ∀ᵐ ω ∂κ, (recT T (a ω)).1.life < ⊤ →
      κ[fun ω => cis (actT k T (a ω, g ω) φ) | observed (recT T ∘ a)] ω =
        charGaussian (recMean k w φ (recT T (a ω))) (greenCov QuantumZipper.H φ φ) := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hl⟩ := N37_3.coupled_spec hk hw.1
  have : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  have hφ := LQGMetric.measurable_distOn_apply (U := hWin) φ
  have hrm := measurable_recT hT.meas
  have hact := hφ.comp (measurable_actT k hT.meas)
  have hlaw' : e.law.map (fun ω => ((recT T ∘ X) ω, actT k T (X ω, h ω) φ)) =
      κ.map fun ω => ((recT T ∘ a) ω, actT k T (a ω, g ω) φ) := by
    have hm : Measurable fun p : Stage × HField => (recT T p.1, actT k T p φ) :=
      (hrm.comp measurable_fst).prodMk hact
    have e1 := Measure.map_map (μ := e.law) hm (hXm.prodMk hhm)
    have e2 := Measure.map_map (μ := κ) hm (ha.prodMk hg)
    rw [hl] at e1; rw [hlaw] at e2
    exact e1.symm.trans e2
  have h1 := (exp_char hk hw hC hXm hfg hT φ).2
  have hY : Integrable (fun ω => cis (actT k T (X ω, h ω) φ)) e.law :=
    integrable_cis (hact.comp (hXm.prodMk hhm)).aestronglyMeasurable
  -- the answer as a function of the record, equal to the kernel on the finite records
  obtain ⟨G₀, hG₀, hG₀e⟩ := (stronglyMeasurable_condExp (μ := e.law)
    (f := fun ω => cis (actT k T (X ω, h ω) φ)) (m := observed (recT T ∘ X))).measurable.exists_eq_measurable_comp
  set G : Stage × Bool → ℂ := fun x => if x.1.life < ⊤ then
    charGaussian (recMean k w φ x) (greenCov QuantumZipper.H φ φ) else G₀ x with hG
  have hGm : StronglyMeasurable G := by
    refine Measurable.stronglyMeasurable (Measurable.ite ((PathMeasurable.measurable_life.comp measurable_fst)
      measurableSet_Iio) ?_ hG₀)
    exact N4_5L.continuous_charGaussian.measurable.comp
      (((N37_3K0.measurable_integral_meanK k w φ).comp measurable_fst).prodMk measurable_const)
  have h3 := condExp_transfer (hrm.comp hXm) (hrm.comp ha) (hact.comp (hXm.prodMk hhm))
    (hact.comp (ha.prodMk hg)) hlaw' (f := cis) measurable_cis.stronglyMeasurable hY (G := G) hGm
    (by
      filter_upwards [h1] with ω a1
      simp only [hG]
      split_ifs with h
      · exact a1 h
      · exact congrFun hG₀e ω)
  filter_upwards [h3] with ω a1 a2
  refine a1.trans ?_
  simp only [hG]
  rw [ite_eq_left (show ((recT T ∘ a) ω).1.life < ⊤ from a2)]
  rfl

end Fib

end IGBlueprint.Lib.N42_1Fin
