import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import LQGMetric.Papers.GM.S2.SpatialIndepZB

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- The Dirichlet reference on the union of two disjoint bounded
collar windows is exactly the product of their Dirichlet restrictions. -/
theorem collar_reference_product {B C X Y : Window} (hB : Bornology.IsBounded (points B))
    (hC : Bornology.IsBounded (points C)) (hBC : Disjoint (points B) (points C))
    (hXB : X≤B) (hYC : Y≤C) :
    (gffLaw (B⊔C) (fun _=>0)).map (fun T=>(restrictDist X T,restrictDist Y T))=
      ((gffLaw B (fun _=>0)).map (restrictDist X)).prod
        ((gffLaw C (fun _=>0)).map (restrictDist Y)) := by
  let U := B⊔C
  have hUb : Bornology.IsBounded (points U) := hB.union hC
  have hU := zbAdmissible_of_isBounded hUb
  have hB' := zbAdmissible_of_isBounded hB
  have hC' := zbAdmissible_of_isBounded hC
  obtain ⟨ν,hν,hZ,_⟩ := exists_plane_ambient_zb_law hU
  letI := hν
  have hG : IsZeroBoundaryGFF U (fun T : PlaneField=>restrictTo U T) ν :=
    hZ.isZeroBoundaryGFF_restrictDist le_top
  let D : Fin 2→Window := ![B,C]
  have hDU (i : Fin 2) : D i≤U := by
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  have hd : Pairwise fun i j=>Disjoint (D i:Set ℂ) (D j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hBC
    · exact hBC.symm
    · exact (hij rfl).elim
  have hsplit (i : Fin 2) : IsOpen ((U:Set ℂ)\D i) := by
    fin_cases i
    · change IsOpen ((points B∪points C)\points B)
      rw [show (points B∪points C)\points B=points C by
        ext z;constructor
        · rintro ⟨h,hz⟩; exact h.resolve_left hz
        · intro h;exact ⟨Or.inr h,fun hz=>Set.disjoint_left.1 hBC hz h⟩]
      exact C.isOpen
    · change IsOpen ((points B∪points C)\points C)
      rw [show (points B∪points C)\points C=points B by
        ext z;constructor
        · rintro ⟨h,hz⟩; exact h.resolve_right hz
        · intro h;exact ⟨Or.inl h,fun hz=>Set.disjoint_left.1 hBC h hz⟩]
      exact B.isOpen
  have hInd := LQGMetric.GM.iIndepFun_restrictTo_of_zeroBoundary hUb D hDU hd hsplit hG
  have hInd' : IndepFun (restrictTo B) (restrictTo C) ν := hInd.indepFun (i:=0) (j:=1) (by decide)
  have hGB : IsZeroBoundaryGFF B (restrictTo B) ν :=
    LQGMetric.GM.isZeroBoundaryGFF_restrict_component (hDU 0) (hsplit 0) hG
  have hGC : IsZeroBoundaryGFF C (restrictTo C) ν :=
    LQGMetric.GM.isZeroBoundaryGFF_restrict_component (hDU 1) (hsplit 1) hG
  have hUlaw := map_eq_gffLaw_zero hU hG
  have hBlaw := map_eq_gffLaw_zero hB' hGB
  have hClaw := map_eq_gffLaw_zero hC' hGC
  rw [←hUlaw,←hBlaw,←hClaw,Measure.map_map ((measurable_restrictDist X).prodMk (measurable_restrictDist Y)) (measurable_restrictTo U),
    Measure.map_map (measurable_restrictDist X) (measurable_restrictTo B),Measure.map_map (measurable_restrictDist Y) (measurable_restrictTo C)]
  have hX : (restrictDist X : Fld U→Fld X) ∘ restrictTo U = (restrictDist X : Fld B→Fld X) ∘ restrictTo B := by
    funext T
    change restrictDist X (restrictDist U T)=restrictDist X (restrictDist B T)
    rw [N25_2.restrictDist_restrictDist (hXB.trans le_sup_left) le_top,N25_2.restrictDist_restrictDist hXB le_top]
  have hY : (restrictDist Y : Fld U→Fld Y) ∘ restrictTo U = (restrictDist Y : Fld C→Fld Y) ∘ restrictTo C := by
    funext T
    change restrictDist Y (restrictDist U T)=restrictDist Y (restrictDist C T)
    rw [N25_2.restrictDist_restrictDist (hYC.trans le_sup_right) le_top,N25_2.restrictDist_restrictDist hYC le_top]
  have he : (fun T : Fld U=>(restrictDist X T,restrictDist Y T))∘restrictTo U=
      fun T=>(restrictDist X (restrictTo B T),restrictDist Y (restrictTo C T)) := by
    funext T
    exact Prod.ext (congrFun hX T) (congrFun hY T)
  rw [he]
  exact (hInd'.comp (measurable_restrictDist X) (measurable_restrictDist Y)).map_prod_eq_prod_map_map
    ((measurable_restrictDist X).comp (measurable_restrictTo B)).aemeasurable
    ((measurable_restrictDist Y).comp (measurable_restrictTo C)).aemeasurable

end IGBlueprint.Lib.N22_1
