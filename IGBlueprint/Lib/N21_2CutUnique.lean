import IGBlueprint.Lib.N21_2PlaneRecordRead
import IGBlueprint.Lib.N21_2GivenUnique

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

/-- Given the deterministic cut record and inward radial joint kernel,
there is a unique law on the actual entire plane ray and disk field. -/
theorem plane_cut_joint_unique (p : Seed) (hp : p.good) (s : ℝ)
    {Q₁ Q₂ : Measure (PlaneRay × DiskField)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : Q₁.map Prod.fst=p.rayLaw) (hQ₂ : Q₂.map Prod.fst=p.rayLaw)
    {L : CircleWord→Measure DiskPair}
    (h₁ : Given Q₁ (fun x=>x.1.record p.ρ s) (fun x=>(x.1.inward s,x.2)) (fun z=>L z.2.2))
    (h₂ : Given Q₂ (fun x=>x.1.record p.ρ s) (fun x=>(x.1.inward s,x.2)) (fun z=>L z.2.2)) :
    Q₁=Q₂ := by
  let F (x : PlaneRay × DiskField) := x.1.record p.ρ s
  let G (x : PlaneRay × DiskField) := (x.1.inward s,x.2)
  have hf : AEMeasurable (fun e : PlaneRay=>e.record p.ρ s) p.rayLaw :=
    (N21_3.rayLaw_planeLaw p hp).2.2 s |>.2.2.1
  have hF₁ : Q₁.map F=p.rayLaw.map (fun e=>e.record p.ρ s) := by
    rw [← hQ₁,AEMeasurable.map_map_of_aemeasurable (hQ₁.symm ▸ hf) measurable_fst.aemeasurable]
    rfl
  have hF₂ : Q₂.map F=p.rayLaw.map (fun e=>e.record p.ρ s) := by
    rw [← hQ₂,AEMeasurable.map_map_of_aemeasurable (hQ₂.symm ▸ hf) measurable_fst.aemeasurable]
    rfl
  have hEq := given_joint_unique (F:=F) (G:=G) (hF₁.trans hF₂.symm) h₁ h₂
  obtain ⟨d,hd,he⟩ := exists_plane_cut_decoder p hp s
  let H (x : (ℝ × PlanePast × CircleWord) × DiskPair) :=
    (d (encodePlanePast x.1.2.1,encodeRadial x.2.1),x.2.2)
  have hH : Measurable H := (hd.comp ((measurable_encodePlanePast.comp measurable_fst.snd.fst).prodMk
    (measurable_encodeRadial.comp measurable_snd.fst))).prodMk measurable_snd.snd
  let U (x : PlaneRay × DiskField) := (F x,G x)
  have hU₁ : AEMeasurable U Q₁ := h₁.1.prodMk h₁.2.1
  have hU₂ : AEMeasurable U Q₂ := h₂.1.prodMk h₂.2.1
  have hE₁ : H ∘ U=ᵐ[Q₁] id := by
    have he' := ae_of_ae_map measurable_fst.aemeasurable (hQ₁.symm ▸ he)
    filter_upwards [he'] with x hx
    exact Prod.ext hx rfl
  have hE₂ : H ∘ U=ᵐ[Q₂] id := by
    have he' := ae_of_ae_map measurable_fst.aemeasurable (hQ₂.symm ▸ he)
    filter_upwards [he'] with x hx
    exact Prod.ext hx rfl
  have h' := congrArg (fun μ : Measure ((ℝ × PlanePast × CircleWord) × DiskPair)=>μ.map H) hEq
  change (Q₁.map U).map H=(Q₂.map U).map H at h'
  rwa [AEMeasurable.map_map_of_aemeasurable hH.aemeasurable hU₁,
    AEMeasurable.map_map_of_aemeasurable hH.aemeasurable hU₂,Measure.map_congr hE₁,Measure.map_congr hE₂,
    Measure.map_id,Measure.map_id] at h'

end IGBlueprint.Lib.N21_2
