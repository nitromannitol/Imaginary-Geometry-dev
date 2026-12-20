import IGBlueprint.Lib.N22_1CutCore
import LQGMetric.Papers.GM.S2.SpatialIndepZB

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 LQGMetric InteractingSLE.GFF

/-- The independent Dirichlet reference noises in two disjoint bounded
collars give a product reference law for their interior observations. -/
theorem disjoint_zb_restrict_product {W₁ W₂ V₁ V₂ : Window}
    (hb : Bornology.IsBounded (points (W₁⊔W₂))) (hd : Disjoint (points W₁) (points W₂))
    (hV₁ : V₁≤W₁) (hV₂ : V₂≤W₂) :
    (gffLaw (W₁⊔W₂) (fun _=>0)).map (fun T=>(restrictDist V₁ T,restrictDist V₂ T)) =
      ((gffLaw W₁ (fun _=>0)).map (restrictDist V₁)).prod ((gffLaw W₂ (fun _=>0)).map (restrictDist V₂)) := by
  let W := W₁⊔W₂
  have hW : ZBAdmissible W := zbAdmissible_of_isBounded hb
  haveI := isProbabilityMeasure_gffLaw hW (m:=fun _=>0) locallyIntegrableOn_zero
  obtain ⟨Ω,_,P,h,hP,hh⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP
  obtain ⟨z,_,_,hzm,hza,_,_,_,_⟩ := exists_markovMap_of_wholePlane hh (le_refl W) hW
  let T (ω : Ω) := restrictTo W (z ω)
  have hT := SupercriticalConformalCovariance.Markov.isZeroBoundaryGFF_restrict_of_version hh hW hzm hza
  have hTm : Measurable T := hT.measurable
  have hLaw : P.map T=gffLaw W (fun _=>0) := map_eq_gffLaw_zero hW hT
  let C (i : Bool) : Window := if i then W₁ else W₂
  have hC (i : Bool) : C i≤W := by cases i <;> simp [C,W,le_sup_left,le_sup_right]
  have hCd : Pairwise fun i j=>Disjoint (points (C i)) (points (C j)) := by
    intro i j hij
    cases i <;> cases j <;> simp [C,hd,hd.symm] at *
  have hCo (i : Bool) : IsOpen (points W\points (C i)) := by
    cases i
    · have he : points W\points (C false)=points W₁ := by
        change (points W₁∪points W₂)\points W₂=points W₁
        exact union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.mp hd).subset
      rw [he];exact W₁.isOpen
    · have he : points W\points (C true)=points W₂ := by
        change (points W₁∪points W₂)\points W₁=points W₂
        rw [union_comm];exact union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.mp hd.symm).subset
      rw [he];exact W₂.isOpen
  have hInd := GM.iIndepFun_restrictTo_of_zeroBoundary hb C hC hCd hCo hT
  have hInd' : IndepFun (fun ω=>restrictTo W₁ (z ω)) (fun ω=>restrictTo W₂ (z ω)) P :=
    hInd.indepFun (i:=true) (j:=false) (by decide)
  have hZ₁ := GM.isZeroBoundaryGFF_restrict_component (hC true) (hCo true) hT
  have hZ₂ := GM.isZeroBoundaryGFF_restrict_component (hC false) (hCo false) hT
  change IsZeroBoundaryGFF W₁ (fun ω=>restrictTo W₁ (z ω)) P at hZ₁
  change IsZeroBoundaryGFF W₂ (fun ω=>restrictTo W₂ (z ω)) P at hZ₂
  have hL₁ : P.map (fun ω=>restrictTo W₁ (z ω))=gffLaw W₁ (fun _=>0) := map_eq_gffLaw_zero (zbAdmissible_mono le_sup_left hW) hZ₁
  have hL₂ : P.map (fun ω=>restrictTo W₂ (z ω))=gffLaw W₂ (fun _=>0) := map_eq_gffLaw_zero (zbAdmissible_mono le_sup_right hW) hZ₂
  have hR {V A : Window} (hVA : V≤A) (ω : Ω) : restrictDist V (restrictTo A (z ω))=restrictTo V (z ω) := by
    apply fld_ext
    intro φ
    rw [restrictDist_apply]
    exact (GM.restrictTo_apply_testIncl hVA (z ω) φ).symm
  have hR₁ : (fun ω=>restrictDist V₁ (T ω))=(fun ω=>restrictDist V₁ (restrictTo W₁ (z ω))) := by
    funext ω
    rw [hR (hV₁.trans le_sup_left) ω,hR hV₁ ω]
  have hR₂ : (fun ω=>restrictDist V₂ (T ω))=(fun ω=>restrictDist V₂ (restrictTo W₂ (z ω))) := by
    funext ω
    rw [hR (hV₂.trans le_sup_right) ω,hR hV₂ ω]
  have hm₁ := (measurable_restrictDist (D:=W₁) V₁).comp hZ₁.measurable
  have hm₂ := (measurable_restrictDist (D:=W₂) V₂).comp hZ₂.measurable
  have hi := (indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable).1
    (hInd'.comp (measurable_restrictDist V₁) (measurable_restrictDist V₂))
  change P.map (fun ω=>(restrictDist V₁ (restrictTo W₁ (z ω)),restrictDist V₂ (restrictTo W₂ (z ω))))=
    (P.map (fun ω=>restrictDist V₁ (restrictTo W₁ (z ω)))).prod (P.map (fun ω=>restrictDist V₂ (restrictTo W₂ (z ω)))) at hi
  change (gffLaw W (fun _=>0)).map _=_
  rw [←hLaw,Measure.map_map ((measurable_restrictDist V₁).prodMk (measurable_restrictDist V₂)) hTm]
  change P.map (fun ω=>(restrictDist V₁ (T ω),restrictDist V₂ (T ω)))=_
  rw [show (fun ω=>(restrictDist V₁ (T ω),restrictDist V₂ (T ω)))=(fun ω=>(restrictDist V₁ (restrictTo W₁ (z ω)),restrictDist V₂ (restrictTo W₂ (z ω)))) from funext fun ω=>Prod.ext (congrFun hR₁ ω) (congrFun hR₂ ω),hi]
  change (P.map (restrictDist V₁ ∘ fun ω=>restrictTo W₁ (z ω))).prod (P.map (restrictDist V₂ ∘ fun ω=>restrictTo W₂ (z ω)))=_
  rw [←Measure.map_map (measurable_restrictDist V₁) hZ₁.measurable,←Measure.map_map (measurable_restrictDist V₂) hZ₂.measurable,hL₁,hL₂]

end IGBlueprint.Lib.N22_1

namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 LQGMetric InteractingSLE.GFF

/-- Any proper field, also on an open complement containing the two
collars, has a joint local restriction law equivalent to the independent
Dirichlet reference restrictions. -/
theorem proper_collar_equiv_product {U W₁ W₂ V₁ V₂ : Window} {m : ℂ→ℝ}
    (hU : ZBAdmissible U) (hm : Harmonic (points U) m)
    (hW₁ : W₁≤U) (hW₂ : W₂≤U) (hWne : (points (W₁⊔W₂)).Nonempty)
    (hb : Bornology.IsBounded (points (W₁⊔W₂))) (hd : Disjoint (points W₁) (points W₂))
    (hV₁ : insideCompactly V₁ W₁) (hV₂ : insideCompactly V₂ W₂) :
    Equivalent ((gffLaw U m).map (fun T=>(restrictDist V₁ T,restrictDist V₂ T)))
      (((gffLaw W₁ (fun _=>0)).map (restrictDist V₁)).prod ((gffLaw W₂ (fun _=>0)).map (restrictDist V₂))) := by
  let W := W₁⊔W₂
  let V := V₁⊔V₂
  have hVW : V≤W := sup_le ((show V₁≤W₁ from fun z hz=>hV₁.2 (subset_closure hz)).trans le_sup_left)
    ((show V₂≤W₂ from fun z hz=>hV₂.2 (subset_closure hz)).trans le_sup_right)
  have hWU : W≤U := sup_le hW₁ hW₂
  have hVc : IsCompact (closure (points V)) := by
    change IsCompact (closure (points V₁∪points V₂))
    rw [closure_union]
    exact hV₁.1.union hV₂.1
  have hcl : closure (points V)⊆points W := by
    change closure (points V₁∪points V₂)⊆points W₁∪points W₂
    rw [closure_union]
    exact union_subset_union hV₁.2 hV₂.2
  have hEq := proper_equiv_ref hU hm hWU hVc hcl hWne
  let R (T : Fld V) := (restrictDist V₁ T,restrictDist V₂ T)
  have hR : Measurable R := (measurable_restrictDist V₁).prodMk (measurable_restrictDist V₂)
  have hMap := equivalent_map hR hEq
  have hComp {A : Window} (hVA : V≤A) : R ∘ restrictField (U:=A) V=fun T=>(restrictDist V₁ T,restrictDist V₂ T) := by
    funext T
    rw [Function.comp_apply,restrictField_eq hVA]
    exact Prod.ext (N25_2.restrictDist_restrictDist le_sup_left hVA T) (N25_2.restrictDist_restrictDist le_sup_right hVA T)
  rw [Measure.map_map hR (measurable_restrictField (hVW.trans hWU)),Measure.map_map hR (measurable_restrictField hVW),hComp (hVW.trans hWU),hComp hVW] at hMap
  rw [disjoint_zb_restrict_product hb hd (fun _ hz=>hV₁.2 (subset_closure hz)) (fun _ hz=>hV₂.2 (subset_closure hz))] at hMap
  exact hMap

end IGBlueprint.Lib.N22_1
