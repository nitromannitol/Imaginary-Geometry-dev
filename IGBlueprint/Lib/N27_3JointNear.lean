import IGBlueprint.Lib.N27_3IndexedJoint
import IGBlueprint.Lib.N27_5CrossDefs

/-! Node 27.3: the joint rule with the first launch below a given time, in the form
asked by node 27.5 (`N27_5.JointNear`). -/

set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib

theorem jointNear {k : ℝ} (hk : flowing k) : N27_5.JointNear k := by
  intro Ω mΩ d P z θ h γ ho E hE V hV hc hn
  letI : IsProbabilityMeasure P := ho.2.2.1
  have ht : ChartTypical k (fun g _ => E g) := by
    intro g hg X mX C W _ _ _ _
    obtain ⟨A, hs, hA, hf⟩ := (hE g hg).exists_measurable_mem
    exact ⟨Prod.snd ⁻¹' A, measurable_snd hA, fun _ => hs, fun _ y hy => hf y hy⟩
  obtain ⟨L,hL⟩ := innerDisks V hc hn
  obtain ⟨R,M,hS⟩ := saveCuts d P z θ h γ ho
  obtain ⟨B,hB,hcov⟩ := panelCoverNear hk jointCodes reflectJoint (ownTests hk)
    collarTest d P z θ h γ ho V hV L hL R M hS
  letI : Countable B := hB.to_subtype
  have hall := (ae_all_iff (μ := P) (ι := ↥B)).2 (fun w : B =>
    indexedCompletion (P := P) (R := R w.val.c) (Y := fun y => h y - M w.val.c y)
      (hS w.val.c).1 (hS w.val.c).2.2.2.1 hk ht w.val)
  filter_upwards [hcov, hall] with x hx hx'
  intro a l r m n T s t hcl hs hT ht' hfirst d' hd'
  obtain ⟨w,hw,u,hu,v,hv,p,q,huse⟩ := hx l r m n T s t hcl hs hT ht' hfirst d' hd'
  obtain ⟨hg,hC,hr,hac,hsec,hp,hq,he,hpred⟩ := huse
  obtain ⟨H',hE',hS',hJ,hx₁,hx₂⟩ := hx' ⟨w,hw⟩ hg hac hsec
  obtain ⟨h₁,h₂⟩ := hpred H' hS' hJ
  obtain ⟨f,hf,hfa⟩ := followPrefix hp hC.1 hx₁ h₁
  obtain ⟨j,hj,hjb⟩ := followPrefix hq hC.1 hx₂ h₂
  obtain ⟨e,he'⟩ := orientPrefix (h := H') hg hC.1 hC.2.2.2.1 hp hq
    ⟨hu.2.trans hd'.2,hs.2⟩ hT ⟨hv.2,ht'.2⟩ hfirst he hx₁ hx₂ hf hj hfa hjb
  refine ⟨w.g,H',w.C (R w.c x),e,f,j,u,v,hg,hE',hC,?_,hu,hv,hfa,hjb,he'⟩
  exact hr H' hJ

end IGBlueprint.Lib.N27_3
