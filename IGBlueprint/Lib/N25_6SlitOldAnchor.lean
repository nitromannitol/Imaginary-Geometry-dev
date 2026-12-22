import IGBlueprint.Lib.N25_6SurvivingAnchor
import IGBlueprint.Lib.N25_6BankReflectionFamily

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE N21_3

/-- A single protected old bank remains in the true exterior at
every intervening cut. Its absolute angular track is supplied by
the actual generated radial maps. -/
theorem slit_old_anchor {e : PlaneRay} (he : e.generated) {s t R d : ℝ} (hst : s<t) (hd : 0<d)
    {F : SphereMap} {z : ℂ}
    (hFc : ContinuousOn F (closure half)) (hFin : ∀ w∈H,F (pt w)≠pole)
    (hFd : DifferentiableOn ℂ (localCoord F) H)
    {A : Set ℂ} (hD : Disjoint (ball (R:ℂ) d) A)
    (hExt : MapsTo (fun w=>localCoord F w-z) (H\A) (e.exterior t))
    (hOld : ∀ a:ℝ,(a:ℂ)∈ball (R:ℂ) d→F (realPt a)∈translate z '' (pt '' e.trace s))
    {y : ℂ} (hy : F (realPt R)=pt (y+z))
    (hTip : ∀ u∈Icc s t,y≠e.η u) :
    ∃ q : ℝ→ℝ,(∀ u∈Icc s t,q u+e.U u∈Ioo 0 fullTurn)∧
      (∀ u∈Icc s t,∀ᶠ w in 𝓝[H] (R:ℂ),localCoord F w-z∈e.exterior u)∧
      ∀ u∈Icc s t,Tendsto (fun w=>e.jCoord u (localCoord F w-z))
        (𝓝[H] (R:ℂ)) (𝓝[D] (cis (q u))) := by
  let f (w:ℂ):=localCoord F w-z
  have hE (u:ℝ) (hu:u∈Icc s t) : MapsTo f (ball (R:ℂ) d∩H) (e.exterior u) := by
    intro w hw
    exact unboundedComp_anti (trace_mono e hu.2) (hExt ⟨hw.2,Set.disjoint_left.1 hD hw.1⟩)
  have hB (u:ℝ) (hu:u∈Icc s t) (a:ℝ) (ha:(a:ℂ)∈ball (R:ℂ) d) :
      ∃ y∈pt '' e.trace u,Tendsto (pt∘f) (𝓝[H] (a:ℂ)) (𝓝 y) := by
    obtain ⟨q,⟨v,hv,rfl⟩,hFv⟩:=hOld a ha
    exact ⟨pt v,⟨v,trace_mono e hu.1 hv,rfl⟩,physical_bank_limit hFc hFin hFv.symm⟩
  obtain ⟨q,hq,hJ⟩:=surviving_anchor_track he hd ((hFd.sub_const z).mono inter_subset_right)
    hE hB (physical_bank_limit hFc hFin hy)
    (fun u hu h=>hTip u hu (OnePoint.coe_injective h))
  refine ⟨q,hq,?_,hJ⟩
  intro u hu
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds _ hd)] with w hw hwB
  exact hE u hu ⟨hwB,hw⟩

end IGBlueprint.Lib.N25_6
