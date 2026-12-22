import IGBlueprint.Lib.N73_1FinMix
import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N20_0Density
import IGBlueprint.Lib.N2_3Code
import InteractingSLE.Spec.Sec2.AssemblyUnique
import InteractingSLE.Spec.Exist.Param12LimitGiry
import IGBlueprint.Lib.N4_6Transfer

/-! The stationary one-force ray as a source of continuations: its future given
the past is a kernel of the state, it disintegrates along the state at time
zero, and the state laws for different parameters are mutually absolutely
continuous. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

theorem wp_law {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : PlaneLaw q ρ μ (wpLaw q ρ μ) :=
  Classical.epsilon_spec (exists_planeLaw hq hρ)

/-! ### The kernel of the future -/

theorem exists_futureKernel {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ k : ℂ × ℝ → Measure Radial, Measurable k ∧ (∀ z, IsProbabilityMeasure (k z)) ∧
      ∀ z : ℂ × ℝ, z.2 ∈ Icc 0 (2 * π) → k z = radial q (-μ) (word ρ z) := by
  obtain ⟨W, hW, hB, -⟩ := exists_wiener
  haveI := hW
  let rc (z : ℂ × ℝ) : PlaneRecord := (0, fun _ => 0, word ρ z)
  have hrc : Measurable rc := measurable_const.prodMk (measurable_const.prodMk (measurable_word' ρ))
  have hΨ := measurable_planeSolver (μ := μ) hq hρ
  let k (z : ℂ × ℝ) := W.map fun b => planeSolver q ρ μ (rc z, b)
  have hb (z : ℂ × ℝ) : Measurable fun b => planeSolver q ρ μ (rc z, b) := hΨ.comp measurable_prodMk_left
  refine ⟨k, ?_, fun z => prob_map (hb z).aemeasurable, fun z hz => ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun C hC => ?_
    have heq : (fun z => k z C) = fun z => W (Prod.mk (rc z) ⁻¹' (planeSolver q ρ μ ⁻¹' C)) :=
      funext fun z => Measure.map_apply (hb z) hC
    rw [heq]
    exact (measurable_measure_prodMk_left (hΨ hC)).comp hrc
  · refine planeSolver_kernel_eq hρ hB ⟨⟨rfl, ⟨(-z.1.arg - z.2, ρ, 1), rfl, rfl⟩⟩, ?_⟩
    change -z.1.arg - z.2 + 2 * π - -z.1.arg ∈ Icc 0 (2 * π)
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- A measurable version of the law of the future as a function of the state. -/
def fut (q ρ μ : ℝ) (z : ℂ × ℝ) : Measure Radial :=
  if h : 0 < q ∧ -2 < ρ then (exists_futureKernel μ h.1 h.2).choose z else Measure.dirac default

section
variable {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
include hq hρ

theorem fut_eq : fut q ρ μ = (exists_futureKernel μ hq hρ).choose := by
  funext z; unfold fut; rw [dif_pos ⟨hq, hρ⟩]

theorem measurable_fut : Measurable (fut q ρ μ) := by
  rw [fut_eq hq hρ]; exact (exists_futureKernel μ hq hρ).choose_spec.1

theorem fut_prob (z : ℂ × ℝ) : IsProbabilityMeasure (fut q ρ μ z) := by
  rw [fut_eq hq hρ]; exact (exists_futureKernel μ hq hρ).choose_spec.2.1 z

theorem fut_radial {z : ℂ × ℝ} (hz : z.2 ∈ Icc 0 (2 * π)) :
    fut q ρ μ z = radial q (-μ) (word ρ z) := by
  rw [fut_eq hq hρ]; exact (exists_futureKernel μ hq hρ).choose_spec.2.2 z hz

theorem wp_gen : ∀ᵐ a ∂wpLaw q ρ μ, a.generated ∧ Continuous a.X :=
  (wp_law μ hq hρ).2.1.mono fun _ h => ⟨h.1, h.2.1⟩

theorem wp_prob : IsProbabilityMeasure (wpLaw q ρ μ) := (wp_law μ hq hρ).1

theorem wp_view (t : ℝ) : (wpLaw q ρ μ).map (fun a => a.viewedAt t) = wpLaw q ρ μ :=
  ((wp_law μ hq hρ).2.2 t).1

/-- The future given the past, for the stationary ray. -/
theorem wp_given (v : ℝ) : Given (wpLaw q ρ μ) (fun a => a.past v) (fun a => a.inward v)
    (fun p => fut q ρ μ (stP v p)) := by
  haveI := wp_prob (μ := μ) hq hρ
  refine given_push ((wp_law μ hq hρ).2.2 v).2.2 (g := fun z : PlaneRecord => z.2.1)
    (measurable_fst.comp measurable_snd) (EventuallyEq.refl _ _) ((measurable_fut hq hρ).comp (measurable_stP v))
    (fun _ => fut_prob hq hρ _) ?_
  filter_upwards [wp_gen (μ := μ) hq hρ] with a ha
  change fut q ρ μ (stP v (a.past v)) = radial q (-μ) (a.initial ρ v)
  rw [stP_past a le_rfl, fut_radial hq hρ (mem_Icc_of_generated ha.1 v), initial_eq]

end

/-! ### Disintegration along the state at time zero -/

section
open InteractingSLE.Sec2.Assembly

/-- The space of continuous real paths is standard Borel. -/
theorem borel_cpath : StandardBorelSpace CPath := by
  have : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  let g : PCode → CPath := fun c => ⟨N2_3.regC c, N2_3.continuous_regC c⟩
  have hg : Measurable g := N2_3.measurable_regC.subtype_mk
  have hgf (f : CPath) : g (encC f) = f := Subtype.ext (N2_3.regC_enc f.2)
  refine InteractingSLE.Exist.Param12.standardBorelSpace_of_measurableEmbedding (f := encC)
    ⟨fun f f' h => by rw [← hgf f, h, hgf], measurable_encC, fun S hS => ?_⟩
  have e : encC '' S = {c : PCode | encC (g c) = c} ∩ g ⁻¹' S := by
    ext c
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨congrArg encC (hgf f), show g (encC f) ∈ S by rw [hgf]; exact hf⟩
    · rintro ⟨h1, h2⟩
      exact ⟨g c, h2, h1⟩
  rw [e]
  exact (measurableSet_eq_fun (measurable_encC.comp hg) measurable_id).inter (hg hS)

end

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem exists_disint {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ K : Kernel (ℂ × ℝ) PlaneRay, IsMarkovKernel K ∧ Disint (wpLaw q ρ μ) (st 0) K ∧
      StdKer K ∧ StdIm (wpLaw q ρ μ) := by
  obtain ⟨W, hWp, hB, hW₀⟩ := exists_wiener
  letI : IsProbabilityMeasure W := hWp
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let Q := (W.prod W).prod circleAngleLaw
  obtain ⟨R, hm, hc, he, -, hg⟩ := exists_entranceRay_version (μ := μ) hq hρ hB hW₀
  have hEq : wpLaw q ρ μ = Q.map R :=
    planeLaw_unique hq hρ (wp_law μ hq hρ) (entranceRay_planeLaw hq hρ hB hW₀ hm hc he hg)
  haveI : StandardBorelSpace CPath := borel_cpath
  haveI : PolishSpace (AddCircle fullTurn) := inferInstance
  haveI : Nonempty CPath := ⟨⟨fun _ => 0, continuous_const⟩⟩
  have hs : Measurable (st 0 ∘ R) := (measurable_st 0).comp hm
  refine ⟨(condDistrib id (st 0 ∘ R) Q).map R, Kernel.IsMarkovKernel.map _ hm, ?_,
    ⟨_, _, inferInstance, _, inferInstance, R, hm, rfl⟩, ⟨_, _, inferInstance, Q, inferInstance, R, hm, hEq⟩⟩
  unfold Disint
  rw [hEq, Measure.map_map (measurable_st 0) hm, Measure.compProd_map hm,
    compProd_map_condDistrib hs.aemeasurable measurable_id.aemeasurable,
    Measure.map_map (measurable_id.prodMap hm) (hs.prodMk measurable_id),
    Measure.map_map (measurable_graph (measurable_st 0)) hm]
  rfl

/-! ### Almost sure statements for image laws -/

def rayObs (a : PlaneRay) : (ℚ → ℝ) × (ℚ → ℝ) × (ℚ → ℂ) := (fun r => a.U r, fun r => a.X r, fun r => a.η r)

theorem measurable_rayObs : Measurable rayObs := by
  have h1 : Measurable fun (a : PlaneRay) (r : ℚ) => a.U r :=
    Measurable.of_eval fun r => (measurable_pi_apply (r : ℝ)).comp measurable_planeU
  have h2 : Measurable fun (a : PlaneRay) (r : ℚ) => a.X r :=
    Measurable.of_eval fun r => (measurable_pi_apply (r : ℝ)).comp measurable_planeX
  have h3 : Measurable fun (a : PlaneRay) (r : ℚ) => a.η r :=
    Measurable.of_eval fun r => (measurable_pi_apply (r : ℝ)).comp measurable_planeη
  exact h1.prodMk (h2.prodMk h3)

theorem injOn_rayObs : InjOn rayObs planeCont := by
  intro a ha b hb h
  have hU : a.U = b.U := Rat.isDenseEmbedding_coe_real.dense.equalizer ha.1.1 hb.1.1 (congrArg Prod.fst h)
  have hX : a.X = b.X := Rat.isDenseEmbedding_coe_real.dense.equalizer ha.2 hb.2
    (congrArg (fun x => x.2.1) h)
  have hη : a.η = b.η := Rat.isDenseEmbedding_coe_real.dense.equalizer ha.1.2 hb.1.2
    (congrArg (fun x => x.2.2) h)
  cases a; cases b
  simp only at hU hX hη
  rw [hU, hX, hη]

/-- An almost sure property of a random ray, measurable or not, holds under its law. -/
theorem ae_map_ray {A : Type} [MeasurableSpace A] {M : Measure A} (hM : StdIm M) {R : A → PlaneRay}
    (hR : AEMeasurable R M) (hc : ∀ᵐ x ∂M, R x ∈ planeCont) {p : PlaneRay → Prop}
    (hp : ∀ᵐ x ∂M, p (R x)) : ∀ᵐ a ∂M.map R, p a := by
  obtain ⟨S, hS, hSB, Q, hQ, f, hf, rfl⟩ := hM
  have hRm := hR.measurable_mk
  have he : ∀ᵐ x ∂Q, R (f x) = hR.mk R (f x) := ae_of_ae_map hf.aemeasurable hR.ae_eq_mk
  have hmap : (Q.map f).map R = Q.map (hR.mk R ∘ f) := by
    rw [Measure.map_congr hR.ae_eq_mk, Measure.map_map hRm hf]
  rw [hmap]
  refine N4_6.ae_map_of_injOn (hRm.comp hf) measurable_rayObs measurableSet_planeCont injOn_rayObs ?_ ?_
  · filter_upwards [he, ae_of_ae_map hf.aemeasurable hc] with x h1 h2
    change hR.mk R (f x) ∈ _
    rw [← h1]; exact h2
  · filter_upwards [he, ae_of_ae_map hf.aemeasurable hp] with x h1 h2
    change p (hR.mk R (f x))
    rw [← h1]; exact h2

/-! ### State laws -/

theorem gapLaw_ac {q ρ μ q' ρ' μ' : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hq' : 0 < q') (hρ' : -2 < ρ') :
    gapLaw q ρ μ ≪ gapLaw q' ρ' μ' := by
  have h1 : gapLaw q ρ μ ≪ volume.restrict (Ioo 0 (2 * π)) :=
    (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  have hD : Measurable fun x => ENNReal.ofReal (gapDensity q' ρ' μ' x) :=
    (continuous_gapDensity hq' hρ').measurable.ennreal_ofReal
  have h2 : volume.restrict (Ioo 0 (2 * π)) ≪
      weight (volume.restrict (Ioo 0 (2 * π))) (gapDensity q' ρ' μ') := by
    refine withDensity_absolutelyContinuous' hD.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (ENNReal.ofReal_pos.2 (gapDensity_pos q' ρ' μ' hx)).ne'
  refine h1.trans (h2.trans (Measure.absolutelyContinuous_smul ?_))
  intro h0
  have hp := (gapLaw_probability (μ := μ') hq' hρ').1.measure_univ
  unfold gapLaw normalize at hp
  rw [Measure.smul_apply, h0, zero_smul] at hp
  exact zero_ne_one hp

/-- The state law does not see the skew between phase and driver. -/
theorem wp_state {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (t : ℝ) :
    (wpLaw q ρ μ).map (st t) = uniformPhase.prod (gapLaw q ρ μ) := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  haveI := (gapLaw_probability (μ := μ) hq hρ).1
  haveI : IsProbabilityMeasure uniformPhase :=
    circleAngleLaw_map_phase ▸ prob_map measurable_circlePhase.aemeasurable
  obtain ⟨hm, hl⟩ := ((wp_law μ hq hρ).2.2 t).2.1
  let T (y : ℂ × ℝ) : ℂ × ℝ := (y.1 * cis (-(ρ * y.2 / (ρ + 2))), y.2)
  have hT : Measurable T := (measurable_fst.mul (measurable_cis.comp
    (((measurable_const.mul measurable_snd).div_const _).neg))).prodMk measurable_snd
  have he : st t = T ∘ fun a : PlaneRay => (a.phase ρ t, a.X t) := by
    funext a
    refine Prod.ext ?_ rfl
    change cis (a.U t) = cis (a.U t + ρ * a.X t / (ρ + 2)) * cis (-(ρ * a.X t / (ρ + 2)))
    rw [cis_mul_cis, add_neg_cancel_right]
  have hsw : uniformPhase.prod (gapLaw q ρ μ) =
      ((gapLaw q ρ μ).prod circleAngleLaw).map fun y => (circlePhase y.2, y.1) := by
    have hpm : (gapLaw q ρ μ).prod (circleAngleLaw.map circlePhase) =
        ((gapLaw q ρ μ).prod circleAngleLaw).map (Prod.map id circlePhase) := by
      have := Measure.map_prod_map (gapLaw q ρ μ) circleAngleLaw measurable_id measurable_circlePhase
      rwa [Measure.map_id] at this
    rw [← circleAngleLaw_map_phase, ← Measure.prod_swap, hpm, Measure.map_map measurable_swap (measurable_id.prodMap measurable_circlePhase)]
    rfl
  let c (x : ℝ) : AddCircle fullTurn := ((-(ρ * x / (ρ + 2)) : ℝ) : AddCircle fullTurn)
  have hc : Measurable c := AddCircle.measurable_mk'.comp (((measurable_const.mul measurable_id).div_const _).neg)
  have hP : Measurable fun y : ℝ × AddCircle fullTurn => (circlePhase y.2, y.1) :=
    (measurable_circlePhase.comp measurable_snd).prodMk measurable_fst
  have hR : Measurable fun p : ℝ × AddCircle fullTurn => (p.1, p.2 + c p.1) :=
    measurable_fst.prodMk (measurable_snd.add (hc.comp measurable_fst))
  rw [he, ← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hm, hl, hsw, Measure.map_map hT hP]
  conv_rhs => rw [← map_addCircle_random_shift (P := gapLaw q ρ μ) hc, Measure.map_map hP hR]
  congr 1
  funext y
  refine Prod.ext ?_ rfl
  change circlePhase y.2 * cis (-(ρ * y.1 / (ρ + 2))) = circlePhase (y.2 + c y.1)
  rw [← phaseAngle_coe y.2, ← AddCircle.coe_add, circlePhase_coe, circlePhase_coe, cis_mul_cis]

theorem wp_state_ac {q ρ μ ρ' μ' : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hρ' : -2 < ρ') (s t : ℝ) :
    (wpLaw q ρ μ).map (st s) ≪ (wpLaw q ρ' μ').map (st t) := by
  rw [wp_state hq hρ, wp_state hq hρ']
  haveI := (gapLaw_probability (μ := μ') hq hρ').1
  haveI := (gapLaw_probability (μ := μ) hq hρ).1
  exact Measure.AbsolutelyContinuous.rfl.prod (gapLaw_ac hq hρ hq hρ')

end IGBlueprint.Lib.N73_1Fin
