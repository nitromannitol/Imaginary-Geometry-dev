import IGBlueprint.Lib.N21_2FinStopJt
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Node 21.2: consistency of the joint laws at two cuts

`jt_step`: moving the disk field from the cut `s` to the cut `t ≥ s` turns the joint law at `s` into
the joint law at `t`. Continuous plane rays are coded by a Polish path space. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0

/-- The three paths of a ray. -/
def triple (e : PlaneRay) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) := (e.U, e.X, e.η)

theorem measurable_triple : Measurable triple :=
  measurable_planeU.prodMk (measurable_planeX.prodMk measurable_planeη)

/-- A joint law with a continuous ray is determined by the three paths. -/
theorem law_of_triple {Y : Type} [MeasurableSpace Y] {μ ν : Measure (PlaneRay × Y)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ∀ᵐ x ∂μ, x.1 ∈ planeCont)
    (hν : ∀ᵐ x ∂ν, x.1 ∈ planeCont)
    (h : μ.map (fun x => (triple x.1, x.2)) = ν.map (fun x => (triple x.1, x.2))) : μ = ν := by
  have hm : Measurable fun x : PlaneRay × Y => (triple x.1, x.2) :=
    (measurable_triple.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_prod fun {A B} hA hB => ?_
  obtain ⟨C, hC, rfl⟩ := hA
  have hC' : MeasurableSet ((fun x : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) =>
      (x.1, x.2.1, x.2.2, true, true)) ⁻¹' C) := by
    have h : Measurable fun x : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) => (x.1, x.2.1, x.2.2, true, true) := by
      fun_prop
    exact h hC
  have key : ∀ {ξ : Measure (PlaneRay × Y)}, (∀ᵐ x ∂ξ, x.1 ∈ planeCont) →
      ξ (((fun a : PlaneRay => (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η),
        decide (Continuous a.X))) ⁻¹' C) ×ˢ B) =
      ξ.map (fun x => (triple x.1, x.2)) (((fun x : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) =>
        (x.1, x.2.1, x.2.2, true, true)) ⁻¹' C) ×ˢ B) := fun {ξ} hξ => by
    rw [Measure.map_apply hm (hC'.prod hB)]
    refine measure_congr (hξ.mono fun x hx => ?_)
    have e1 : decide (Continuous x.1.U ∧ Continuous x.1.η) = true := decide_eq_true hx.1
    have e2 : decide (Continuous x.1.X) = true := decide_eq_true hx.2
    show ((_, _, _, decide (Continuous x.1.U ∧ Continuous x.1.η), decide (Continuous x.1.X)) ∈ C ∧ _) = _
    rw [e1, e2]
    rfl
  rw [key hμ, key hν, h]

section Step

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]

theorem ae_jt_cont (s : ℝ) : ∀ᵐ x ∂jt K p s, x.1 ∈ planeCont := ae_jt K s (ae_cont hg.out)

theorem jt_map_fst (s : ℝ) {Y : Type} [MeasurableSpace Y] {f : PlaneRay → Y}
    (hf : AEMeasurable f p.rayLaw) : (jt K p s).map (fun x => f x.1) = p.rayLaw.map f := by
  have hf' : AEMeasurable f ((jt K p s).map Prod.fst) := by rw [jt_fst]; exact hf
  have h := AEMeasurable.map_map_of_aemeasurable hf' measurable_fst.aemeasurable
  rw [jt_fst] at h
  exact h.symm

/-- Read the three paths and the field from the record, the inward path and the field. -/
def unBase (t : ℝ) (x : PlaneRecord × DiskPair) : ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ)) × DiskField :=
  (rayGlue t (x.1, x.2.1), x.2.2)

theorem measurable_unBase (t : ℝ) : Measurable (unBase t) :=
  ((measurable_rayGlue t).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

theorem aem_moved (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    {s t : ℝ} (hst : s ≤ t) : AEMeasurable (fun x => moved p s t x.1 x.2) (jt K p s) :=
  (stop_jt K hL hK (recordStop_time _ t) (Eventually.of_forall fun _ => hst)).mG.snd

theorem jt_step (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    {s t : ℝ} (hst : s ≤ t) :
    (jt K p s).map (fun x => (x.1, moved p s t x.1 x.2)) = jt K p t := by
  have hm := aem_moved K hL hK hst
  have hF : AEMeasurable (fun x : PlaneRay × DiskField => (x.1, moved p s t x.1 x.2)) (jt K p s) :=
    measurable_fst.aemeasurable.prodMk hm
  have h1 := (stop_jt K hL hK (recordStop_time p.rayLaw t) (Eventually.of_forall fun _ => hst)).map_eq
  rw [jt_map_fst K s (aem_record hg.out (τ := fun _ => t) aemeasurable_const)] at h1
  have h1' : (jt K p s).map (fun x => (x.1.record p.ρ t, (x.1.inward t, moved p s t x.1 x.2))) =
      baseLaw K p t := h1
  have hR1 : AEMeasurable (fun x : PlaneRay × DiskField =>
      (x.1.record p.ρ t, (x.1.inward t, moved p s t x.1 x.2))) (jt K p s) :=
    (aem_fst K s (aem_record hg.out (τ := fun _ => t) aemeasurable_const)).prodMk
      ((aem_fst K s (aem_inward hg.out (τ := fun _ => t) aemeasurable_const)).prodMk hm)
  have hmT : Measurable fun x : PlaneRay × DiskField => (triple x.1, x.2) :=
    (measurable_triple.comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure ((jt K p s).map fun x => (x.1, moved p s t x.1 x.2)) :=
    (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  refine law_of_triple ?_ (ae_jt_cont K t) ?_
  · refine (ae_map_iff hF ?_).2 (ae_jt_cont K s)
    exact measurable_fst measurableSet_planeCont
  · rw [AEMeasurable.map_map_of_aemeasurable hmT.aemeasurable hF]
    have e1 : (jt K p s).map ((fun x : PlaneRay × DiskField => (triple x.1, x.2)) ∘
        fun x => (x.1, moved p s t x.1 x.2)) = (baseLaw K p t).map (unBase t) := by
      rw [← h1', AEMeasurable.map_map_of_aemeasurable (measurable_unBase t).aemeasurable hR1]
      refine Measure.map_congr ((ae_jt K s (ae_fine hg.out)).mono fun x hx => ?_)
      show (triple x.1, _) = (rayGlue t (x.1.record p.ρ t, x.1.inward t), _)
      rw [rayGlue_eq hx]
      rfl
    have e2 : (jt K p t).map (fun x : PlaneRay × DiskField => (triple x.1, x.2)) =
        (baseLaw K p t).map (unBase t) := by
      rw [← jt_base K hL hK t, AEMeasurable.map_map_of_aemeasurable (measurable_unBase t).aemeasurable
        (aem_toBase K t)]
      refine Measure.map_congr ((ae_jt K t (ae_fine hg.out)).mono fun x hx => ?_)
      show (triple x.1, _) = (rayGlue t (x.1.record p.ρ t, x.1.inward t), _)
      rw [rayGlue_eq hx]
      rfl
    rw [e1, e2]

end Step

/-! ## The Polish code of a continuous ray -/

abbrev RayCode := C(ℝ, ℝ × ℝ × ℂ)

def decodeRay (c : RayCode) : PlaneRay := ⟨fun t => (c t).1, fun t => (c t).2.1, fun t => (c t).2.2⟩

theorem decodeRay_cont (c : RayCode) : decodeRay c ∈ planeCont :=
  ⟨⟨continuous_fst.comp c.continuous, continuous_snd.snd.comp c.continuous⟩,
    continuous_snd.fst.comp c.continuous⟩

theorem measurable_decodeRay : Measurable decodeRay := by
  have hc (t : ℝ) : Measurable fun c : RayCode => c t := ContinuousMap.measurable_eval t
  refine Measurable.of_comap_le (show MeasurableSpace.comap decodeRay
    (MeasurableSpace.comap _ inferInstance) ≤ _ from ?_)
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  refine (Measurable.of_eval fun t => (hc t).fst).prodMk ((Measurable.of_eval fun t => (hc t).snd.fst).prodMk
    ((Measurable.of_eval fun t => (hc t).snd.snd).prodMk (Measurable.prodMk ?_ ?_)))
  · rw [show (fun c : RayCode => decide (Continuous (decodeRay c).U ∧ Continuous (decodeRay c).η)) =
      fun _ => true from funext fun c => decide_eq_true (decodeRay_cont c).1]
    exact measurable_const
  · rw [show (fun c : RayCode => decide (Continuous (decodeRay c).X)) = fun _ => true from
      funext fun c => decide_eq_true (decodeRay_cont c).2]
    exact measurable_const

def encodeRay (e : PlaneRay) : RayCode :=
  if h : e ∈ planeCont then ⟨fun t => (e.U t, e.X t, e.η t), h.1.1.prodMk (h.2.prodMk h.1.2)⟩ else
    ContinuousMap.const ℝ (0, 0, 0)

theorem decode_encode {e : PlaneRay} (h : e ∈ planeCont) : decodeRay (encodeRay e) = e := by
  unfold encodeRay
  rw [dite_eq_left h]
  rfl

theorem measurable_encodeRay : Measurable encodeRay := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap encodeRay (borel RayCode) ≤ _
  rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq (α := ℝ × ℝ × ℂ)]
  refine Measurable.comap_le ?_
  have he : (fun f : RayCode => f t) ∘ encodeRay = fun e : PlaneRay =>
      if e ∈ planeCont then (e.U t, e.X t, e.η t) else (0, 0, 0) := by
    funext e
    by_cases h : e ∈ planeCont
    · simp only [Function.comp_apply, encodeRay, h, dite_true, ite_true]
      rfl
    · simp only [Function.comp_apply, encodeRay, h, dite_false, ite_false]
      rfl
  rw [he]
  exact Measurable.ite measurableSet_planeCont
    (((measurable_pi_apply t).comp measurable_planeU).prodMk
      (((measurable_pi_apply t).comp measurable_planeX).prodMk
        ((measurable_pi_apply t).comp measurable_planeη))) measurable_const

end IGBlueprint.Lib.N21_2Fin
