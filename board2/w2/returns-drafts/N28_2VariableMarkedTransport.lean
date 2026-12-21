import IGBlueprint.Lib.N28_2VariableBoundaryRead
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N21_2PlaneCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N20_0
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- Encode the absolute transported ray using the actual variable
hull, boundary argument, and inverse clock reads. At each target
time both marks are evaluated at that source clock, and the
physical position uses the same source ray and chart.
The supplied inverse read already includes the source cutoff. -/
theorem exists_variable_marked_transport {X : Type*} [MeasurableSpace X]
    (f : X×ℂ→ℂ) (hf : Measurable f)
    (K K' : X×(PlaneRay×ℝ)→NonemptyCompacts ℂ) (hK : Measurable K) (hK' : Measurable K')
    (B : X×((NonemptyCompacts ℂ×NonemptyCompacts ℂ)×ℂ)→ℝ) (hB : Measurable B)
    (τ : (X×(PlaneRay×ℝ))×ℝ→ℝ) (hτ : Measurable τ) :
    ∃ R : X×(PlaneRay×ℝ)→PlaneCode,Measurable R ∧
      ∀ x e T,e∈planeCont →
        let s := fun u=>τ ((x,e,T),u)
        let ell := fun u v=>v+B (x,(K (x,e,s u),K' (x,e,s u)),cis v)
        let y : PlaneRay := ⟨fun u=>-ell u (-(e.U (s u))),
          fun u=>ell u (-(e.U (s u)))-ell u (-(e.U (s u))-e.X (s u)),
          fun u=>f (x,e.η (s u))⟩
        y∈planeCont → decodePlane (R (x,e,T))=y := by
  let Z := X×(PlaneRay×ℝ)
  let s (z : Z) (u : ℝ) := τ (z,u)
  let e (z : Z) := planeContinuous z.2.1
  let A (u : ℝ) (z : Z) := (z.1,z.2.1,s z u)
  have hs (u : ℝ) : Measurable (fun z : Z=>s z u) := hτ.comp (measurable_id.prodMk measurable_const)
  have hA (u : ℝ) : Measurable (A u) := measurable_fst.prodMk (measurable_snd.fst.prodMk (hs u))
  have he : Measurable e := measurable_planeContinuous.comp measurable_snd.fst
  have hEv (u : ℝ) := measurable_planeEval he (fun z=>planeContinuous_cont z.2.1) (hs u)
  let ell (u : ℝ) (z : Z) (v : ℝ) := v+B (z.1,(K (A u z),K' (A u z)),cis v)
  have hcis : Continuous cis := by unfold cis;fun_prop
  have hEll (u : ℝ) {v : Z→ℝ} (hv : Measurable v) : Measurable (fun z=>ell u z (v z)) :=
    hv.add (hB.comp (measurable_fst.prodMk (((hK.comp (hA u)).prodMk (hK'.comp (hA u))).prodMk
      (hcis.measurable.comp hv))))
  let y (z : Z) : PlaneRay :=
    ⟨fun u=>-ell u z (-(e z).U (s z u)),
      fun u=>ell u z (-(e z).U (s z u))-ell u z (-(e z).U (s z u)-(e z).X (s z u)),
      fun u=>f (z.1,(e z).η (s z u))⟩
  have hU (u : ℝ) : Measurable fun z=>(y z).U u := (hEll u (hEv u).1.neg).neg
  have hX (u : ℝ) : Measurable fun z=>(y z).X u :=
    (hEll u (hEv u).1.neg).sub (hEll u ((hEv u).1.neg.sub (hEv u).2.1))
  have hη (u : ℝ) : Measurable fun z=>(y z).η u := hf.comp (measurable_fst.prodMk (hEv u).2.2)
  let R (z : Z) := encodePlane (y z)
  have hR : Measurable R :=
    (measurable_encodeRealPath.comp (Measurable.of_eval hU)).prodMk
      ((measurable_encodeRealPath.comp (Measurable.of_eval hX)).prodMk
        ((measurable_encodeRealPath.comp (Measurable.of_eval fun u=>Complex.continuous_re.measurable.comp (hη u))).prodMk
          (measurable_encodeRealPath.comp (Measurable.of_eval fun u=>Complex.continuous_im.measurable.comp (hη u)))))
  refine ⟨R,hR,?_⟩
  intro x e₀ T hc s₀ ell₀ y₀ hCont
  have hy : y (x,e₀,T)=y₀ := by simp [y,e,planeContinuous,hc,s,ell,A,y₀,ell₀,s₀]
  change decodePlane (encodePlane (y (x,e₀,T)))=y₀
  rw [hy,decodePlane_encode hCont]

end IGBlueprint.Lib.N28_2
