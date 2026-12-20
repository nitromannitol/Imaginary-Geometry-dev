import IGBlueprint.Lib.N21_3MeanDifferenceStep
import IGBlueprint.Lib.N21_3EarlyMean
import IGBlueprint.Lib.N21_3InnovationRead

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem meanDifference_constant {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (f : PlaneTest) (hf : mass f=0) {m n : ℝ→CenterRec→ℝ}
    (hm : ∀ t,Measurable (m t)) (hn : ∀ t,Measurable (n t))
    (hmE : ∀ t,J[fun x=>x.2.rep f|visibleFilt p J t]=ᵐ[J] m t ∘ VisibleRecord p t)
    (hnE : ∀ t,K[fun x=>x.2.rep f|visibleFilt p K t]=ᵐ[K] n t ∘ VisibleRecord p t)
    {s t : ℝ} (hst : s ≤ t) : meanDifference p m n t=ᵐ[J] meanDifference p m n s := by
  haveI := hJ.1
  letI : Fact (0<p.r) := ⟨seed_r_pos hp⟩
  let D := meanDifference p m n
  have hi := meanDifference_integrable hp hJ hK f hm hn hmE hnE
  have hd := meanDifference_adapted (J:=J) hm hn
  have hδ (a b : ℝ) : circleDelta p a b=circleIncrement (noiseCircle p) a b := by
    funext x
    exact AddCircle.coe_sub p.r _ _
  have hc (a b : ℝ) (hab : a ≤ b) :
      Measurable[visibleFilt p J b] (circleIncrement (noiseCircle p) a b) :=
    hδ a b ▸ circleDelta_adapted hp hJ hab
  have hind (a b : ℝ) (hab : a ≤ b) :
      Indep (observed (circleIncrement (noiseCircle p) a b)) (visibleFilt p J a) J :=
    hδ a b ▸ circleDelta_indep hp hJ hab
  have hstep (a b : ℝ) (hab : a ≤ b) :
      J[D b|visibleFilt p J a⊔observed (circleIncrement (noiseCircle p) a b)]=ᵐ[J] D a :=
    hδ a b ▸ meanDifference_step hp hJ hK hKray f hf hm hn hmE hnE hab
  have h := allInnovation_condExp (visibleFilt p J) (noiseCircle p) D hc hd hi hind hstep hst
  let R := innovationRecord p s t
  have hR : Measurable R := measurable_innovationRecord p s t
  have hRead : StronglyMeasurable[readSigma J R] (D t) :=
    (((hm t).sub (hn t)).comp (visibleRecord_read_innovation hp hJ hst)).stronglyMeasurable
  have hEq : J[D t|observed R]=ᵐ[J] D t :=
    (condExp_read_eq_observed hR (hi t)).symm.trans
      (ae_of_all _ fun x=>congrFun (condExp_of_stronglyMeasurable (readSigma_le J R) hRead (hi t)) x)
  have hle := observed_innovation_le hp J s t
  have hle' : allInnovation (visibleFilt p J) (noiseCircle p) s t≤(inferInstance : MeasurableSpace (PlanePair p)) := by
    rw [allInnovation_finsets]
    exact iSup_le fun S=>(finiteInnovation_le (visibleFilt p J) (noiseCircle p) hc hst (S.image Subtype.val)
      (fun _ hu=>by obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 hu;exact v.2)).trans ((visibleFilt p J).le t)
  have hAll : J[D t|allInnovation (visibleFilt p J) (noiseCircle p) s t]=ᵐ[J] D t := by
    have hAE : AEStronglyMeasurable[observed R] (D t) J :=
      stronglyMeasurable_condExp.aestronglyMeasurable.congr hEq
    exact condExp_of_aestronglyMeasurable' hle' (hAE.mono hle) (hi t)
  exact hAll.symm.trans h

theorem projected_mean_unique {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (f : PlaneTest) (hf : mass f=0) (hAway : 0∉tsupport f) (t : ℝ) :
    ∃ c : CenterRec→ℝ,Measurable c ∧
      J[fun x=>x.2.rep f|visibleFilt p J t]=ᵐ[J] c ∘ VisibleRecord p t ∧
      K[fun x=>x.2.rep f|visibleFilt p K t]=ᵐ[K] c ∘ VisibleRecord p t := by
  obtain ⟨m,hm,hmE⟩ := exists_visible_mean_family hp hJ f hf
  obtain ⟨n,hn,hnE⟩ := exists_visible_mean_family hp hK f hf
  obtain ⟨s,hst,hs⟩ := support_uniform_early f hAway t
  have h := (meanDifference_constant hp hJ hK hKray f hf hm hn hmE hnE hst).trans
    (meanDifference_early hp hJ hK hKray f hf hn hmE hnE s hs)
  refine ⟨n t,hn t,?_,hnE t⟩
  filter_upwards [hmE t,h] with x hx hy
  exact hx.trans (sub_eq_zero.1 hy)

end IGBlueprint.Lib.N21_3
