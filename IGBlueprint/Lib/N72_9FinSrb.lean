import IGBlueprint.Lib.N72_9FinSra
import IGBlueprint.Lib.N26_1FinLabel
import IGBlueprint.Lib.N24_3FinPush
import IGBlueprint.Lib.N27_1Q4Ker

/-!
# Node 72.9 (adapted copy of a file of node 72.0, ig24), the source ray: the field given the stopped ray with its lift

`fibK J`: the conditional law of the field given the code of the stopped ray. `Fb p m V κ s`: at the code `s` the kernel `κ` is
Gaussian, its mean is grounded for the ray `s`, and its covariance is the Green form off the trace. `ae_fb`: for the exit law this
holds at almost every ray. `fb_singular`: at two rays which satisfy `Fb` and differ by a nonzero number of turns the two laws are
mutually singular.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_9Fin.Src

open IGBlueprint IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N27_1Q4 (turnCode measurable_turnCode turnCode_eq)

variable {p : Seed} {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

local instance : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U

/-- the code of the ray of an exit pair -/
def cod (x : ExitPair U) : RayPath := rayCode x.1

theorem measurable_cod : Measurable (cod (U := U)) := measurable_rayCode.comp measurable_fst

/-- The law of the field given the code of the stopped ray. -/
def fibK (J : Measure (ExitPair U)) [IsFiniteMeasure J] : Kernel RayPath (Fld U) := condDistrib Prod.snd cod J

instance [IsFiniteMeasure J] : IsMarkovKernel (fibK J) := by unfold fibK; infer_instance

theorem joint_fibK [IsFiniteMeasure J] : J.map (fun x => (cod x, x.2)) = J.map cod ⊗ₘ fibK J :=
  (compProd_map_condDistrib measurable_cod.aemeasurable measurable_snd.aemeasurable).symm

/-- The same law on exit pairs. -/
def pairK (κ : Kernel RayPath (Fld U)) : Kernel RayPath (ExitPair U) :=
  (Kernel.id ×ₖ κ).map fun q => (rayDecode q.1, q.2)

theorem measurable_dec : Measurable fun q : RayPath × Fld U => ((rayDecode q.1, q.2) : ExitPair U) :=
  (measurable_rayDecode.comp measurable_fst).prodMk measurable_snd

theorem pairK_apply (κ : Kernel RayPath (Fld U)) [IsMarkovKernel κ] (s : RayPath) :
    pairK κ s = (κ s).map fun y => (rayDecode s, y) := by
  rw [pairK, Kernel.map_apply _ measurable_dec, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map measurable_dec measurable_prodMk_left]
  rfl

instance (κ : Kernel RayPath (Fld U)) [IsMarkovKernel κ] : IsMarkovKernel (pairK κ) :=
  Kernel.IsMarkovKernel.map _ measurable_dec

theorem given_pairK [IsProbabilityMeasure J] (hg : ∀ᵐ x ∂J, x.1 ∈ Good) : Given J cod id (pairK (fibK J)) := by
  refine given_of_joint measurable_cod.aemeasurable aemeasurable_id (pairK (fibK J)).measurable (fun x => inferInstance)
    fun A B hA hB => ?_
  have hS : MeasurableSet {q : RayPath × Fld U | q.1 ∈ A ∧ ((rayDecode q.1, q.2) : ExitPair U) ∈ B} :=
    (measurable_fst hA).inter (measurable_dec hB)
  have h1 : J.map (fun x => (cod x, id x)) (A ×ˢ B) = J.map (fun x => (cod x, x.2))
      {q : RayPath × Fld U | q.1 ∈ A ∧ ((rayDecode q.1, q.2) : ExitPair U) ∈ B} := by
    rw [Measure.map_apply (measurable_cod.prodMk measurable_snd) hS,
      Measure.map_apply (measurable_cod.prodMk measurable_id) (hA.prod hB)]
    refine measure_congr (hg.mono fun x hx => propext ?_)
    show cod x ∈ A ∧ x ∈ B ↔ cod x ∈ A ∧ ((rayDecode (rayCode x.1), x.2) : ExitPair U) ∈ B
    rw [rayDecode_rayCode hx]
  rw [h1, joint_fibK, Measure.compProd_apply hS, ← lintegral_indicator hA]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs, pairK_apply, Measure.map_apply measurable_prodMk_left hB]
    congr 1
    ext y
    exact and_iff_right hs
  · rw [indicator_of_notMem hs]
    have : Prod.mk s ⁻¹' {q : RayPath × Fld U | q.1 ∈ A ∧ ((rayDecode q.1, q.2) : ExitPair U) ∈ B} = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hs hy.1
    rw [this, measure_empty]

/-- The conditional law at the code `s` is Gaussian with a grounded mean. -/
def Fb (p : Seed) (m : ℂ → ℝ) (V : Window) (κ : Kernel RayPath (Fld U)) (s : RayPath) : Prop :=
  let e := rayDecode s
  let T := e.exitTime V
  Adm p V e ∧ ∃ M : Fld U, e.grounded p m T M ∧
    ∀ φ : Test U, ∫ y, cis (y φ) ∂κ s = charGaussian (M φ) (greenCov (points U \ e.trace T) φ φ)

/-- **The field given the stopped ray with its lift**, at almost every ray. -/
theorem ae_fb [IsProbabilityMeasure J] (hU : properData U m) (hV : exitWindow V U) (hJ : ExitPrescription p m V J) :
    ∀ᵐ x ∂J, Fb p m V (fibK J) (cod x) := by
  have hg := ae_good hJ
  have hadm := ae_adm hJ
  obtain ⟨M, hM, hG⟩ := hJ.2.2 _ (N26_1Fin.exitStop_exit hV hJ)
  -- the record at the exit is the code of the ray
  have hrd : Measurable fun s : RayPath =>
      (((onGood (fun e => e.exitTime V) (rayDecode s), rayDecode s)) : ℝ × PlaneRay) :=
    ((measurable_onGood (measurable_exitTime V)).comp measurable_rayDecode).prodMk measurable_rayDecode
  have hσ : readSigma J (cod (U := U)) =
      readSigma J fun x : ExitPair U => (x.1.exitTime V, x.1.absolute (x.1.exitTime V)) := by
    refine N24_3Fin.readSigma_eq (G' := fun q => rayCode q.2) hrd (measurable_rayCode.comp measurable_snd) ?_ ?_
    · filter_upwards [hadm] with x hx
      show _ = (onGood _ (rayDecode (rayCode x.1)), rayDecode (rayCode x.1))
      rw [rayDecode_rayCode hx.good, onGood_eq hx.good, hx.fixed]
    · filter_upwards [hadm] with x hx
      show rayCode x.1 = rayCode (x.1.absolute (x.1.exitTime V))
      rw [hx.fixed]
  have hA : ∀ᵐ x ∂J, IsOpen (points U \ x.1.trace (x.1.exitTime V)) ∧ points U \ x.1.trace (x.1.exitTime V) ⊆ points U := by
    filter_upwards [hadm] with x hx
    exact ⟨U.isOpen.sdiff (N25_1Fin.isClosed_trace hx _), sdiff_subset⟩
  have hG' : GreenGiven J (readSigma J cod) Prod.snd M fun x => points U \ x.1.trace (x.1.exitTime V) := by
    rw [hσ]; exact hG
  have h1 := N27_1Fin.fibre_char hU.1.2 (given_pairK hg) measurable_snd hA hG'
  filter_upwards [h1, hM, hadm] with x h2 h3 h4
  have e : rayDecode (cod x) = x.1 := rayDecode_rayCode h4.good
  show Adm p V (rayDecode (cod x)) ∧ _
  rw [e]
  refine ⟨h4, M x, h3, fun φ => ?_⟩
  have h5 := h2 φ
  rw [pairK_apply, integral_map measurable_prodMk_left.aemeasurable] at h5
  · exact h5
  · exact (N27_1Fin.cis_cont.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)).aestronglyMeasurable

end IGBlueprint.Lib.N72_9Fin.Src
