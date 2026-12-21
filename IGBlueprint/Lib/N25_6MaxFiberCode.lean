import IGBlueprint.S22Data
import IGBlueprint.Lib.N25_6PlaneFiberCode

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric


instance maxFiberSpace (U : Window) : MeasurableSpace ((ℕ→PlaneCode)×Fld U) :=
  @Prod.instMeasurableSpace _ _ MeasurableSpace.pi inferInstance

/-- Countable codes for the entire consistent maximal record and its
single retained field. Continuous records recover literally, so
conditional kernels can be taken on a standard Borel source. -/
def maxPairCode {U : Window} (x : MaxPair U) : (ℕ→PlaneCode)×Fld U :=
  (fun n=>encodePlane (x.1 n),x.2)

def maxPairDecode {U : Window} (x : (ℕ→PlaneCode)×Fld U) : MaxPair U :=
  (fun n=>decodePlane (x.1 n),x.2)

theorem measurable_maxPairCode {U : Window} : Measurable (maxPairCode (U:=U)) :=
  (measurable_pi_iff.2 fun n=>measurable_encodePlane.comp
    ((measurable_pi_apply n).comp measurable_fst)).prodMk measurable_snd

theorem measurable_maxPairDecode {U : Window} : Measurable (maxPairDecode (U:=U)) :=
  (measurable_pi_iff.2 fun n=>measurable_decodePlane.comp
    ((measurable_pi_apply n).comp measurable_fst)).prodMk measurable_snd

theorem maxPairDecode_code {U : Window} {x : MaxPair U}
    (hx : ∀ n,x.1 n∈planeCont) : maxPairDecode (maxPairCode x)=x :=
  Prod.ext (funext fun n=>decodePlane_encode (hx n)) rfl

/-- Actual disintegration of the whole maximal coupling at a
measurable history, retaining the same field in every compact level. -/
theorem maxPair_given {U : Window} {P : Measure (MaxPair U)} [IsProbabilityMeasure P]
    (hC : ∀ᵐ x∂P,∀ n,x.1 n∈planeCont) {H : Type} [MeasurableSpace H]
    {R : MaxPair U→H} (hR : AEMeasurable R P) :
    ∃ K : Kernel H (MaxPair U),∃ _ : IsMarkovKernel K,Given P R id K := by
  obtain ⟨K,hK,_,hGiven⟩:=exists_coded_given_id hR measurable_maxPairCode measurable_maxPairDecode
    (hC.mono fun x hx=>show (maxPairDecode∘maxPairCode) x=id x from maxPairDecode_code hx)
  letI := hK
  exact ⟨K.map maxPairDecode,Kernel.IsMarkovKernel.map _ measurable_maxPairDecode,hGiven⟩

end IGBlueprint.Lib.N25_6
