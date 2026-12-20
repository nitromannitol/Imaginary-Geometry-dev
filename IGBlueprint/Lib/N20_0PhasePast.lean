import IGBlueprint.Lib.N20_0PhaseNoise
import IGBlueprint.Lib.N20_0PastFiltration
import IGBlueprint.Lib.N20_0Noise
import IGBlueprint.Lib.N20_0SampleShift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- The complete real increment history, held constant at its observation
endpoint. Its sigma field is exactly the increasing union of finite windows. -/
def pastNoiseRead (B : ℝ → Ω → ℝ) (s : ℝ) (ω : Ω) (u : ℝ) : ℝ := B (min s u) ω - B s ω

theorem measurable_pastNoiseRead {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t)) (s : ℝ) :
    Measurable (pastNoiseRead B s) := Measurable.of_eval fun _ => (hBm _).sub (hBm _)

theorem entrancePastSpace_eq_read (B : ℝ → Ω → ℝ) (s : ℝ) :
    entrancePastSpace B s = observed (pastNoiseRead B s) := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    letI : MeasurableSpace Ω := observed (pastNoiseRead B s)
    have hm : Measurable (pastNoiseRead B s) := Measurable.of_comap_le le_rfl
    have he (t : ℝ) : (fun ω => entrancePast B s n ω t) = fun ω =>
        pastNoiseRead B s ω (max (min s (-(n : ℝ))) (min s t)) := by
      funext ω
      simp only [entrancePast, pastNoiseRead, min_eq_right (max_le (min_le_left _ _) (min_le_left _ _))]
    exact (Measurable.of_eval fun t => he t ▸ (measurable_pi_apply _).comp hm).comap_le
  · letI : MeasurableSpace Ω := entrancePastSpace B s
    have hm : Measurable (pastNoiseRead B s) := by
      apply Measurable.of_eval
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge (max (-s) (-t))
      have hs : -(n : ℝ) ≤ s := by linarith [(le_max_left (-s) (-t)).trans hn]
      have ht : -(n : ℝ) ≤ t := by linarith [(le_max_right (-s) (-t)).trans hn]
      have he : (fun ω => pastNoiseRead B s ω t) = fun ω => entrancePast B s n ω t := by
        funext ω
        simp only [pastNoiseRead, entrancePast, min_eq_right hs, max_eq_right (le_min hs ht)]
      have ho : Measurable (entrancePast B s n) := Measurable.of_comap_le (le_iSup (fun k => observed (entrancePast B s k)) n)
      rw [he]
      exact (measurable_pi_apply t).comp ho
    exact hm.comap_le

/-- Appending an independent random seed to a past observation preserves its
independence of the future. The statement is for product spaces with arbitrary
measurable past and future observations. -/
theorem indepFun_past_prod_seed {A C S : Type} [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
    {f : Ω → A} {g : Ω → C} (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g P) :
    IndepFun (fun p : Ω × S => (f p.1, p.2)) (fun p => g p.1) (P.prod Q) := by
  let F (p : Ω × S) := (f p.1,p.2)
  let G (p : Ω × S) := g p.1
  have hFm : Measurable F := (hf.comp measurable_fst).prodMk measurable_snd
  have hGm : Measurable G := hg.comp measurable_fst
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A' C' hA hC
  change (P.prod Q) (F ⁻¹' A' ∩ G ⁻¹' C') = (P.prod Q) (F ⁻¹' A') * (P.prod Q) (G ⁻¹' C')
  have he : (P.prod Q) (G ⁻¹' C') = P (g ⁻¹' C') := by
    change (P.prod Q) (Prod.fst ⁻¹' (g ⁻¹' C')) = _
    rw [← Measure.map_apply measurable_fst (hg hC)]
    exact congrArg (fun μ : Measure Ω => μ (g ⁻¹' C')) (measurePreserving_fst (μ := P) (ν := Q)).map_eq
  rw [he, Measure.prod_apply_symm ((hFm hA).inter (hGm hC)), Measure.prod_apply_symm (hFm hA)]
  have hme (z : S) : P ((fun x => (x,z)) ⁻¹' (F ⁻¹' A' ∩ G ⁻¹' C')) =
      P ((fun x => (x,z)) ⁻¹' (F ⁻¹' A')) * P (g ⁻¹' C') := by
    exact hi.measure_inter_preimage_eq_mul ((fun x => (x,z)) ⁻¹' A') C'
      (measurable_prodMk_right hA) hC
  simp_rw [hme]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_right (hFm hA))]

/-- Past increments and the current phase together form a sufficient
observation for future Brownian independence. -/
def phasePast (q ρ μ : ℝ) (s : ℝ) (p : EntranceSample) : (ℝ → ℝ) × AddCircle fullTurn :=
  (pastNoiseRead bilateralNoise s p.1,
    p.2 + (phaseIncrement q ρ μ (fun t => bilateralNoise t p.1) s : AddCircle fullTurn))

theorem measurable_phasePast (q ρ μ s : ℝ) : Measurable (phasePast q ρ μ s) :=
  ((measurable_pastNoiseRead measurable_bilateralNoise s).comp measurable_fst).prodMk
    (measurable_snd.add ((AddCircle.measurable_mk'.comp (measurable_phaseIncrement q ρ μ s)).comp measurable_fst))

theorem indep_phasePast_future {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (q ρ μ s : ℝ) :
    IndepFun (phasePast q ρ μ s) (fun p : EntranceSample => fun t => entranceFuture bilateralNoise s t p.1)
      ((W.prod W).prod circleAngleLaw) := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let P := W.prod W
  let c (p : CPath × CPath) : AddCircle fullTurn := (phaseIncrement q ρ μ (fun t => bilateralNoise t p) s : ℝ)
  let R (p : EntranceSample) := (p.1, p.2 + c p.1)
  let F (p : EntranceSample) := (pastNoiseRead bilateralNoise s p.1, p.2)
  let G (p : EntranceSample) (t : ℝ≥0) := entranceFuture bilateralNoise s t p.1
  have hc : Measurable c := AddCircle.measurable_mk'.comp (measurable_phaseIncrement q ρ μ s)
  have hR : Measurable R := measurable_fst.prodMk (measurable_snd.add (hc.comp measurable_fst))
  have hFm : Measurable F := ((measurable_pastNoiseRead measurable_bilateralNoise s).comp measurable_fst).prodMk measurable_snd
  have hgm : Measurable (fun p : CPath × CPath => fun t => entranceFuture bilateralNoise s t p) :=
    Measurable.of_eval fun _ => (measurable_bilateralNoise _).sub (measurable_bilateralNoise _)
  have hGm : Measurable G := hgm.comp measurable_fst
  have hI₀ := indep_entranceFuture_past measurable_bilateralNoise (isBrownianReal_entranceIncrement hB.toIsPreBrownianReal) s
  rw [entrancePastSpace_eq_read] at hI₀
  have hI : IndepFun F G (P.prod circleAngleLaw) :=
    indepFun_past_prod_seed (measurable_pastNoiseRead measurable_bilateralNoise s) hgm ((IndepFun_iff_Indep _ _ _).2 hI₀)
  have hmap := map_addCircle_random_shift (P := P) hc
  change IndepFun (F ∘ R) (G ∘ R) (P.prod circleAngleLaw)
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hI ⊢
  intro A C hA hC
  change (P.prod circleAngleLaw) (R ⁻¹' (F ⁻¹' A ∩ G ⁻¹' C)) =
    (P.prod circleAngleLaw) (R ⁻¹' (F ⁻¹' A)) * (P.prod circleAngleLaw) (R ⁻¹' (G ⁻¹' C))
  rw [← Measure.map_apply hR ((hFm hA).inter (hGm hC)), ← Measure.map_apply hR (hFm hA),
    ← Measure.map_apply hR (hGm hC), hmap]
  exact hI A C hA hC

end IGBlueprint.Lib.N20_0
