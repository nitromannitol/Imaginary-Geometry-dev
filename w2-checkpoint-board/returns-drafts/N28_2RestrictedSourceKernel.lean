import IGBlueprint.Lib.N28_2MaximalLocalRead
import IGBlueprint.Lib.N28_2WallCode
import IGBlueprint.Lib.N22_1GivenPullAE
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N20_0 N21_2 N22_1

/-- Clip a fixed marked source code to a smaller compact window.
The continuous decoder makes this operation Borel on the whole
code space. -/
def sourceClip (V : Window) (z : PlaneCode) : PlaneCode :=
  encodePlane ((planeContinuous (decodePlane z)).exitRay V)

theorem measurable_sourceClip (V : Window) : Measurable (sourceClip V) :=
  measurable_encodePlane.comp ((measurable_exitRay_version V).comp measurable_decodePlane)

/-- The conditional marked kernel of a fixed physical compact exit
induces the exact conditional kernel of every smaller exit by
deterministic clipping, while retaining the same buffered field
window. This permits a record-chosen smaller chart image to use the
countable fixed physical source exit kernels. -/
theorem given_restricted_source_code {p : Seed} {U V O W : Window} {m : ℂ→ℝ}
    (hp : p.good) (hU : properData U m) (hV : exitWindow V U)
    (hO : exitWindow O U) (hVO : insideCompactly V O)
    (K : Kernel (Fld W) PlaneCode) [IsMarkovKernel K]
    (hK : Given (exitJoint p m O U) (fun x=>restrictDist W x.2)
      (fun x=>encodePlane x.1) K) :
    Given (exitJoint p m V U) (fun x=>restrictDist W x.2)
      (fun x=>encodePlane x.1) (K.map (sourceClip V)) := by
  let J := exitJoint p m O U
  let J' := exitJoint p m V U
  have hN := n22_1 p U m hp hU
  obtain ⟨J₀,hJ₀,_⟩ := (hN.1 O hO).1
  have hJ : ExitPrescription p m O J := Classical.epsilon_spec ⟨J₀,hJ₀⟩
  let I := fun x : ExitPair U=>((planeContinuous x.1).exitRay V,x.2)
  have hI : Measurable I := ((measurable_exitRay_version V).comp measurable_fst).prodMk measurable_snd
  have hIeq : I=ᵐ[J] exitRestrict V :=
    (exit_continuous hJ).mono fun x hx=>by simp [I,exitRestrict,planeContinuous,hx]
  have hMap : J.map I=J' := by
    rw [Measure.map_congr hIeq]
    exact ((hN.1 V hV).2.2 O hO hVO).1.2
  let F := fun x : ExitPair U=>encodePlane x.1
  let A := fun x : ExitPair U=>restrictDist W x.2
  have hClip : (sourceClip V)∘F=ᵐ[J] F∘I := (exit_continuous hJ).mono fun x hx=>by
    simp [sourceClip,F,I,decodePlane_encode hx]
  have hK' := N20_0.given_kernel_congr
    (N29_2.given_comp_output hK (measurable_sourceClip V))
    (ae_of_all _ fun z=>(Kernel.map_apply K (measurable_sourceClip V) z).symm)
  have hRead : Given J (A∘I) (F∘I) (K.map (sourceClip V)) :=
    RMk.given_congr hK' EventuallyEq.rfl hClip
  have h := given_map_of_comp hI ((measurable_restrictDist W).comp measurable_snd).aemeasurable
    (measurable_encodePlane.comp measurable_fst).aemeasurable (K.map (sourceClip V)).measurable hRead
  rwa [hMap] at h

end IGBlueprint.Lib.N28_2
