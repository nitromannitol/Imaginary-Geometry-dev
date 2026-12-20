import IGBlueprint.Lib.N21_1DiskRestartKernelRead
import IGBlueprint.Lib.N21_1DiskTerminalFiberChar
import IGBlueprint.Lib.N21_1RestartGivenLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RMk (Rec)
open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)

/-- Transfer the simultaneous conditional Gaussian coordinate identities
through the actual restart law, including the random finite-word parameter. -/
theorem ae_diskRestart_paramFiber {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {q b : ℝ} (hq : 0<q) {N : ℕ} {H : Ω → Rec} {R : Ω → Radial}
    (hG : Given P H R (fun r => radial q (b/Real.sqrt q) r.2.2))
    (hWord : ∀ᵐ x ∂P.map H,x.2.2.ordered ∧ x.2.2.data.length=N)
    {J : DiskTest → ParamWord N×Radial → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hEval : ∀ u : ParamWord N,(paramWord N u).ordered →
      ∀ᵐ p ∂((radial q (b/Real.sqrt q) (paramWord N u)).prod gam),∀ n,
        diskGaussField N id Radial.life (fun φ r => J φ (u,r)) p (diskGen n)=
          diskGaussValues N id Radial.life (fun φ r => J φ (u,r)) p n) :
    ∀ᵐ ω ∂P,(∀ n,diskMeanFromTests J (readParamWord N (H ω).2.2,R ω) (diskGen n)=-J (diskGen n) (readParamWord N (H ω).2.2,R ω)) ∧
      (∀ᵐ ξ ∂gam,∀ n,diskGaussField N Prod.snd (Radial.life ∘ Prod.snd) J ((readParamWord N (H ω).2.2,R ω),ξ) (diskGen n)=
        diskGaussValues N Prod.snd (Radial.life ∘ Prod.snd) J ((readParamWord N (H ω).2.2,R ω),ξ) n) := by
  let X : ParamWord N×Radial → Radial := Prod.snd
  let τ := Radial.life ∘ X
  let u (x : Rec) := readParamWord N x.2.2
  have hu : Measurable u := (measurable_readParamWord N).comp measurable_snd.snd
  let A (p : (ParamWord N×Radial)×(ℕ → ℝ)) : Prop := ∀ n,diskGaussField N X τ J p (diskGen n)=diskGaussValues N X τ J p n
  let B (p : ParamWord N×Radial) : Prop := ∀ n,diskMeanFromTests J p (diskGen n)=-J (diskGen n) p
  have hXm : Measurable X := measurable_snd
  have hτm : Measurable τ := IGBlueprint.Lib.OneUnique.measurable_life.comp hXm
  have hAm : MeasurableSet {p | A p} := by
    unfold A
    exact measurableSet_setOfPred.2 (Measurable.forall fun n => measurableSet_setOfPred.1 (measurableSet_eq_fun
      ((measurable_distOn_apply _).comp (measurable_diskGaussField hXm hτm N hJm))
      ((measurable_pi_apply n).comp (measurable_diskGaussValues hXm hτm N hJm))))
  have hBm : MeasurableSet {p | B p} := by
    unfold B
    exact measurableSet_setOfPred.2 (Measurable.forall fun n => measurableSet_setOfPred.1 (measurableSet_eq_fun
      ((measurable_distOn_apply _).comp (measurable_diskMeanFromTests hJm)) (hJm (diskGen n)).neg))
  have hCm : MeasurableSet {p : ParamWord N×Radial | ∀ᵐ ξ ∂gam,A (p,ξ)} := by
    have he : {p : ParamWord N×Radial | ∀ᵐ ξ ∂gam,A (p,ξ)}={p | gam (Prod.mk p ⁻¹' {p | A p}ᶜ)=0} := by
      ext p; simp only [mem_setOf_eq,ae_iff]; rfl
    rw [he]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left hAm.compl) measurable_const
  let E : Set (Rec×Radial) := {p | B (u p.1,p.2) ∧ ∀ᵐ ξ ∂gam,A ((u p.1,p.2),ξ)}
  have hE : MeasurableSet E := ((hu.comp measurable_fst).prodMk measurable_snd) (hBm.inter hCm)
  apply IGBlueprint.Lib.N1_1.ae_of_given hG hE
  filter_upwards [hWord] with x hx
  have he : paramWord N (u x)=x.2.2 := paramWord_read N hx.2
  have ha : (paramWord N (u x)).ordered := he.symm ▸ hx.1
  rw [← he]
  letI := (radial_probKernelOn q (b/Real.sqrt q) hq).2 _ ha
  have hJm' (φ : DiskTest) : Measurable (fun r => J φ (u x,r)) := (hJm φ).comp (measurable_const.prodMk measurable_id)
  have h := hEval (u x) ha
  have hm := ae_diskMeanFromTests_gen N hJm' h
  have hA := Measure.ae_ae_of_ae_prod h
  filter_upwards [hm,hA] with r hr hξ
  exact ⟨hr,hξ⟩

end IGBlueprint.Lib.N21_1Pair
