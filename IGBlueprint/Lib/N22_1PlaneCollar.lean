import IGBlueprint.Lib.N22_1PlaneLocal
import IGBlueprint.Lib.N22_1CollarProduct

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 LQGMetric InteractingSLE.GFF

/-- The two disjoint collar observations under the absolute plane
intensity have precisely the null sets of independent Dirichlet collars. -/
theorem plane_collar_equiv_product {W₁ W₂ V₁ V₂ : Window}
    (hWne : (points (W₁⊔W₂)).Nonempty) (hb : Bornology.IsBounded (points (W₁⊔W₂)))
    (hd : Disjoint (points W₁) (points W₂)) (hV₁ : insideCompactly V₁ W₁) (hV₂ : insideCompactly V₂ W₂)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld ⊤} (hh : IsWholePlaneGFF h P) :
    Equivalent (((P.prod volume).map (model 1 h)).map (fun T=>(restrictDist V₁ T,restrictDist V₂ T)))
      (((gffLaw W₁ (fun _=>0)).map (restrictDist V₁)).prod ((gffLaw W₂ (fun _=>0)).map (restrictDist V₂))) := by
  let W := W₁⊔W₂
  let V := V₁⊔V₂
  have hVW : V≤W := sup_le ((show V₁≤W₁ from fun z hz=>hV₁.2 (subset_closure hz)).trans le_sup_left)
    ((show V₂≤W₂ from fun z hz=>hV₂.2 (subset_closure hz)).trans le_sup_right)
  have hVc : IsCompact (closure (points V)) := by
    change IsCompact (closure (points V₁∪points V₂))
    rw [closure_union]
    exact hV₁.1.union hV₂.1
  have hcl : closure (points V)⊆points W := by
    change closure (points V₁∪points V₂)⊆points W₁∪points W₂
    rw [closure_union]
    exact union_subset_union hV₁.2 hV₂.2
  have hEq := unpinned_local_equiv hb hWne (show insideCompactly V W from ⟨hVc,hcl⟩) hh
  let R (T : Fld V) := (restrictDist V₁ T,restrictDist V₂ T)
  have hR : Measurable R := (measurable_restrictDist V₁).prodMk (measurable_restrictDist V₂)
  have hMap := equivalent_map hR hEq
  have hComp {A : Window} (hVA : V≤A) : R ∘ (restrictDist (D:=A) V)=fun T=>(restrictDist V₁ T,restrictDist V₂ T) := by
    funext T
    exact Prod.ext (N25_2.restrictDist_restrictDist le_sup_left hVA T) (N25_2.restrictDist_restrictDist le_sup_right hVA T)
  rw [Measure.map_map hR (measurable_restrictDist V),Measure.map_map hR (measurable_restrictDist V),hComp le_top,hComp hVW] at hMap
  rw [disjoint_zb_restrict_product hb hd (fun _ hz=>hV₁.2 (subset_closure hz)) (fun _ hz=>hV₂.2 (subset_closure hz))] at hMap
  exact hMap

end IGBlueprint.Lib.N22_1
