import IGBlueprint.Lib.N22_1ExteriorGivenCollar
import IGBlueprint.Lib.N22_1GlueConditional

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2

/-- A fixed collar law of the baseline determines the full resampling
kernel of every history-conditioned field satisfying the same
exterior scalar readers. The gluing map retains its trace component. -/
theorem exterior_glue_of_scalar {U A Y E : Window}
    (hAU : A≤U) (hYA : Y≤A) (hEU : E≤U) {ψ : ℂ→ℝ} (hψ : smooth ψ)
    (hA : points U∩tsupport ψ⊆points A)
    (hE : points U∩tsupport (fun z=>1-ψ z)⊆points E)
    {P Q : Measure (Fld U)}
    [SigmaFinite (P.map (restrictDist Y))] [SigmaFinite (P.map (restrictDist A))]
    [SigmaFinite (Q.map (restrictDist A))]
    (hAC : Q.map (restrictDist Y)≪P.map (restrictDist Y))
    (K : Kernel (Fld Y) (Fld E)) [IsMarkovKernel K]
    (hK : Given P (restrictDist Y) (restrictDist E) K)
    (hShared : ∀ φ : Test E,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P (restrictDist A) (fun x=>restrictDist E x φ)
        (fun a=>gaussianReal (r (restrictDist Y a)) v) ∧
      Given Q (restrictDist A) (fun x=>restrictDist E x φ)
        (fun a=>gaussianReal (r (restrictDist Y a)) v)) :
    let J := K.comap (restrictDist Y : Fld A→Fld Y) (measurable_restrictDist Y)
    let L := (Kernel.id ×ₖ J).map (glue_field hψ hA hE)
    IsMarkovKernel L ∧ Given P (restrictDist A) id L ∧ Given Q (restrictDist A) id L ∧
      Given Q (restrictDist A) (restrictDist E) J := by
  intro J L
  have he : (restrictDist Y : Fld A→Fld Y)∘(restrictDist A : Fld U→Fld A)=restrictDist Y :=
    funext (InteractingSLE.GFF.restrictDist_restrictDist hYA hAU)
  haveI : SigmaFinite (P.map ((restrictDist Y : Fld A→Fld Y)∘(restrictDist A : Fld U→Fld A))) := by rw [he];infer_instance
  have hBase : Given P ((restrictDist Y : Fld A→Fld Y)∘(restrictDist A : Fld U→Fld A)) (restrictDist E) K := by rwa [he]
  have hAC' : Q.map ((restrictDist Y : Fld A→Fld Y)∘(restrictDist A : Fld U→Fld A))≪
      P.map ((restrictDist Y : Fld A→Fld Y)∘(restrictDist A : Fld U→Fld A)) := by rwa [he]
  have hQ := exterior_given_of_collar_readers (measurable_restrictDist A) (measurable_restrictDist A)
    (restrictDist Y) (measurable_restrictDist Y) (measurable_restrictDist E) (measurable_restrictDist E)
    hAC' K hBase (fun c=>hShared (comb E c))
  have hP := exterior_given_of_collar_readers (measurable_restrictDist A) (measurable_restrictDist A)
    (restrictDist Y) (measurable_restrictDist Y) (measurable_restrictDist E) (measurable_restrictDist E)
    (Measure.AbsolutelyContinuous.rfl) K hBase (fun c=>by
      obtain ⟨r,v,hr,h₁,_⟩ := hShared (comb E c)
      exact ⟨r,v,hr,h₁,h₁⟩)
  haveI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_glue_field hψ hA hE)
  exact ⟨inferInstance,given_glued_field hAU hEU hψ hA hE K hP,given_glued_field hAU hEU hψ hA hE K hQ,hQ⟩

end IGBlueprint.Lib.N22_1
