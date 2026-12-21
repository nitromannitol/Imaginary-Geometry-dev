import IGBlueprint.Lib.N28_2RestrictedSourceKernel
import IGBlueprint.Lib.N28_2ChartKernelCompare

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N22_1

/-- A fixed buffered physical source kernel, clipped to a smaller
record-dependent exit and carried through the actual marked chart
coupling, has the same conditional one-level law as the normalized
universal kernel. The target buffer may be any larger chart image
containing that normalized observation. -/
theorem buffered_chart_kernel_compare
    {p : Seed} {U V O W U' W' A : Window} {m : ℂ→ℝ}
    (hp : p.good) (hU : properData U m) (hV : exitWindow V U)
    (hO : exitWindow O U) (hVO : insideCompactly V O)
    (hAW : A≤W') (hWU : W'≤U')
    {J' : Measure (ExitPair U')} [IsProbabilityMeasure J']
    {P : Measure (ExitPair U×ExitPair U')}
    (hP : Coupling P (exitJoint p m V U) J')
    (f : Fld W→Fld W') (g : Fld W'→Fld W)
    (hf : Measurable f) (hg : Measurable g) (hfg : Function.RightInverse g f)
    (hField : ∀ᵐ x∂P,restrictDist W x.1.2=g (restrictDist W' x.2.2))
    (T : PlaneCode→PlaneCode) (hT : Measurable T)
    (hPath : ∀ᵐ x∂P,encodePlane x.2.1=T (encodePlane x.1.1))
    (K : Kernel (Fld W) PlaneCode) [IsMarkovKernel K]
    (L : Kernel (Fld A) PlaneCode) [IsMarkovKernel L]
    (hK : Given (exitJoint p m O U) (fun x=>restrictDist W x.2) (fun x=>encodePlane x.1) K)
    (hL : Given J' Prod.snd (fun x=>encodePlane x.1)
      (L.comap (restrictDist A) (measurable_restrictDist A))) :
    ∀ᵐ h∂(exitJoint p m V U).map (fun x=>restrictDist W x.2),
      (K h).map (T∘sourceClip V)=L (restrictDist A (f h)) := by
  let J := exitJoint p m V U
  have hN := n22_1 p U m hp hU
  obtain ⟨J₀,hJ₀,_⟩ := (hN.1 V hV).1
  have hJ : ExitPrescription p m V J := Classical.epsilon_spec ⟨J₀,hJ₀⟩
  letI : IsProbabilityMeasure J := hJ.1.1
  let M := L.comap (restrictDist A : Fld W'→Fld A) (measurable_restrictDist A)
  have hFactor : (M : Fld W'→Measure PlaneCode)∘restrictDist W'=
      L.comap (restrictDist A : Fld U'→Fld A) (measurable_restrictDist A) := by
    funext h
    rw [Function.comp_apply,Kernel.comap_apply,Kernel.comap_apply,
      N25_2.restrictDist_restrictDist hAW hWU]
  have hLocal : Given J' (fun x=>restrictDist W' x.2) (fun x=>encodePlane x.1) M :=
    given_factor_observation measurable_snd (restrictDist W') (measurable_restrictDist _)
      M.measurable (fun _=>inferInstance) (hFactor.symm ▸ hL)
  have hSource := given_restricted_source_code hp hU hV hO hVO K hK
  have h := coupled_chart_kernel_eq hP ((measurable_restrictDist W).comp measurable_snd)
    ((measurable_restrictDist W').comp measurable_snd) (measurable_encodePlane.comp measurable_fst)
    f g hf hg hfg hField T hT hPath (K.map (sourceClip V)) M hSource hLocal
  filter_upwards [h] with z hz
  rwa [Kernel.map_apply K (measurable_sourceClip V),Measure.map_map hT (measurable_sourceClip V),
    Kernel.comap_apply] at hz

end IGBlueprint.Lib.N28_2
