import IGBlueprint.Lib.N24_5H
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Probability.Kernel.CondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N28_3
open IGBlueprint

abbrev RayCoordinates := C(ℝ,ℝ) × C(ℝ,ℝ) × C(ℝ,ℂ)

/-- The continuous-coordinate code uses a fixed constant path on the
measurable exceptional set and the actual three coordinates elsewhere. -/
def encodeRay (e : PlaneRay) : RayCoordinates :=
  if he : e ∈ N24_5.Good then (⟨e.U,he.1⟩,⟨e.X,he.2.2⟩,⟨e.η,he.2.1⟩)
  else (ContinuousMap.const ℝ 0,ContinuousMap.const ℝ 0,ContinuousMap.const ℝ 0)

def decodeRay (z : RayCoordinates) : PlaneRay := ⟨z.1,z.2.1,z.2.2⟩

theorem decode_encodeRay {e : PlaneRay} (he : e ∈ N24_5.Good) : decodeRay (encodeRay e) = e := by
  unfold encodeRay decodeRay
  rw [dite_eq_left he]
  rfl

theorem measurable_encodeRay : Measurable encodeRay := by
  have hU : Measurable (fun e : PlaneRay => (encodeRay e).1) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    have he : (fun e : PlaneRay => (encodeRay e).1 t) = N24_5.Good.piecewise (fun e => e.U t) (fun _ => 0) := by
      funext e
      by_cases h : e ∈ N24_5.Good <;> simp [encodeRay,h,Set.piecewise]
    rw [he]
    exact Measurable.piecewise N24_5.measurableSet_good (N24_5.measurable_rayU t) measurable_const
  have hX : Measurable (fun e : PlaneRay => (encodeRay e).2.1) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    have he : (fun e : PlaneRay => (encodeRay e).2.1 t) = N24_5.Good.piecewise (fun e => e.X t) (fun _ => 0) := by
      funext e
      by_cases h : e ∈ N24_5.Good <;> simp [encodeRay,h,Set.piecewise]
    rw [he]
    exact Measurable.piecewise N24_5.measurableSet_good (N24_5.measurable_rayX t) measurable_const
  have hη : Measurable (fun e : PlaneRay => (encodeRay e).2.2) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    have he : (fun e : PlaneRay => (encodeRay e).2.2 t) = N24_5.Good.piecewise (fun e => e.η t) (fun _ => 0) := by
      funext e
      by_cases h : e ∈ N24_5.Good <;> simp [encodeRay,h,Set.piecewise]
    rw [he]
    exact Measurable.piecewise N24_5.measurableSet_good (N24_5.measurable_rayη t) measurable_const
  exact hU.prodMk (hX.prodMk hη)

theorem measurable_decodeRay : Measurable decodeRay := by
  refine measurable_comap_iff.2 ?_
  change Measurable (fun z : RayCoordinates => ((decodeRay z).U,(decodeRay z).X,(decodeRay z).η,
    decide (Continuous (decodeRay z).U ∧ Continuous (decodeRay z).η),decide (Continuous (decodeRay z).X)))
  have he : (fun z : RayCoordinates => ((decodeRay z).U,(decodeRay z).X,(decodeRay z).η,
    decide (Continuous (decodeRay z).U ∧ Continuous (decodeRay z).η),decide (Continuous (decodeRay z).X))) =
    fun z => ((z.1 : ℝ → ℝ),(z.2.1 : ℝ → ℝ),(z.2.2 : ℝ → ℂ),true,true) := by
    funext z
    simp [decodeRay,z.1.continuous,z.2.1.continuous,z.2.2.continuous]
  rw [he]
  exact (Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
    ((Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp (measurable_fst.comp measurable_snd)).prodMk
      ((Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp (measurable_snd.comp measurable_snd)).prodMk
        measurable_const))

/-- A measurable probability kernel for the literal capacity-ray law given
its regular field. The disintegration occurs in a Polish continuous-path
code and is transported back to the frozen PlaneRay type. -/
theorem exists_entrance_ray_kernel {p : Seed} (hp : p.good) :
    ∃ Q : Kernel (WPField p.r) PlaneRay, IsMarkovKernel Q ∧ Given (entrance p) Prod.snd Prod.fst (Q : _ → _) := by
  let P := entrance p
  haveI := N24_5.isProb_entrance hp
  have hgood : ∀ᵐ x ∂P, x.1 ∈ N24_5.Good := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [N24_5.map_fst_entrance hp]
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1] with e he
    exact ⟨N24_5.continuous_U_of_generated he.1,N24_5.continuous_η_of_generated he.1,he.2.1⟩
  let C := RayCoordinates
  letI : StandardBorelSpace C := inferInstance
  let Ψ := fun z : PlanePair p => (z.2,encodeRay z.1)
  have hΨ : Measurable Ψ := measurable_snd.prodMk (measurable_encodeRay.comp measurable_fst)
  let Qcode := P.map Ψ
  haveI : IsProbabilityMeasure Qcode := (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  let κ := Qcode.condKernel
  haveI : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel Qcode.condKernel)
  let Q := κ.map decodeRay
  haveI : IsMarkovKernel Q := Kernel.IsMarkovKernel.map κ measurable_decodeRay
  have hf : Qcode.fst = P.map Prod.snd := by
    change (P.map Ψ).map Prod.fst = _
    rw [Measure.map_map measurable_fst hΨ]; rfl
  refine ⟨Q,inferInstance,measurable_snd.aemeasurable,measurable_fst.aemeasurable,Q.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance,?_⟩
  intro A B hA hB
  have hAB : MeasurableSet {z : PlanePair p | z.2 ∈ A ∧ z.1 ∈ B} :=
    (measurable_snd hA).inter (measurable_fst hB)
  have hB' : MeasurableSet (decodeRay ⁻¹' B) := measurable_decodeRay hB
  have hpre := hΨ (hA.prod hB')
  calc
    _ = Qcode (A ×ˢ (decodeRay ⁻¹' B)) := by
      rw [show Qcode = P.map Ψ from rfl,Measure.map_apply hΨ (hA.prod hB')]
      apply measure_congr
      filter_upwards [hgood] with z hz
      change (z.2 ∈ A ∧ z.1 ∈ B) = (z.2 ∈ A ∧ decodeRay (encodeRay z.1) ∈ B)
      rw [decode_encodeRay hz]
    _ = ∫⁻ y in A, κ y (decodeRay ⁻¹' B) ∂Qcode.fst := by
      rw [← Qcode.disintegrate κ,Measure.compProd_apply_prod hA hB',Measure.fst_compProd]
    _ = ∫⁻ z in Prod.snd ⁻¹' A, κ z.2 (decodeRay ⁻¹' B) ∂P := by
      rw [hf,setLIntegral_map hA (κ.measurable_coe hB') measurable_snd]
    _ = _ := by
      refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
      change κ z.2 (decodeRay ⁻¹' B) = Q z.2 B
      rw [show Q = κ.map decodeRay from rfl,Kernel.map_apply _ measurable_decodeRay,Measure.map_apply measurable_decodeRay hB]

end IGBlueprint.Lib.N28_3
