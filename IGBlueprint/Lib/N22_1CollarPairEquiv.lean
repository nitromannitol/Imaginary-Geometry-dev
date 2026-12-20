import IGBlueprint.Lib.N22_1CollarProduct
import IGBlueprint.Lib.N22_1PlaneLocal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- Both proper and plane local equivalences become equivalence to the
same product upon reading the two disjoint buffered collars. -/
theorem collar_pair_equiv_of_local {U X Y B C : Window} {μ : Measure (Fld U)}
    (hX : insideCompactly X B) (hY : insideCompactly Y C)
    (hB : Bornology.IsBounded (points B)) (hC : Bornology.IsBounded (points C))
    (hBC : Disjoint (points B) (points C)) (hBU : B≤U) (hCU : C≤U)
    (h : Equivalent (μ.map (restrictDist (X⊔Y)))
      ((gffLaw (B⊔C) (fun _=>0)).map (restrictDist (X⊔Y)))) :
    Equivalent (μ.map (fun T=>(restrictDist X T,restrictDist Y T)))
      (((gffLaw B (fun _=>0)).map (restrictDist X)).prod
        ((gffLaw C (fun _=>0)).map (restrictDist Y))) := by
  have hXB : X≤B := fun _ hx=>hX.2 (subset_closure hx)
  have hYC : Y≤C := fun _ hy=>hY.2 (subset_closure hy)
  have hXY : X⊔Y≤B⊔C := sup_le_sup hXB hYC
  have hXYU : X⊔Y≤U := hXY.trans (sup_le hBU hCU)
  let H (T : Fld (X⊔Y)) := (restrictDist X T,restrictDist Y T)
  have hH : Measurable H := (measurable_restrictDist X).prodMk (measurable_restrictDist Y)
  have he := equivalent_map hH h
  rw [Measure.map_map hH (measurable_restrictDist (X⊔Y)),Measure.map_map hH (measurable_restrictDist (X⊔Y))] at he
  have hComp {D : Window} (hD : X⊔Y≤D) : H∘(restrictDist (X⊔Y) : Fld D→Fld (X⊔Y))=
      fun T=>(restrictDist X T,restrictDist Y T) := by
    funext T
    change (restrictDist X (restrictDist (X⊔Y) T),restrictDist Y (restrictDist (X⊔Y) T))=_
    rw [N25_2.restrictDist_restrictDist le_sup_left hD,N25_2.restrictDist_restrictDist le_sup_right hD]
  rw [hComp hXYU,hComp hXY,disjoint_zb_restrict_product (hB.union hC) hBC hXB hYC] at he
  exact he

theorem insideCompactly_sup {X Y B C : Window} (hX : insideCompactly X B) (hY : insideCompactly Y C) :
    insideCompactly (X⊔Y) (B⊔C) := by
  change IsCompact (closure (points X∪points Y)) ∧ closure (points X∪points Y)⊆points B∪points C
  rw [closure_union]
  exact ⟨hX.1.union hY.1,union_subset_union hX.2 hY.2⟩

theorem proper_joint_collars_equiv {U X Y B C : Window} (hU : ZBAdmissible U)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (hX : insideCompactly X B) (hY : insideCompactly Y C)
    (hB : Bornology.IsBounded (points B)) (hC : Bornology.IsBounded (points C))
    (hBne : (points B).Nonempty) (hBC : Disjoint (points B) (points C)) (hBU : B≤U) (hCU : C≤U) :
    Equivalent ((gffLaw U m).map (fun T=>(restrictDist X T,restrictDist Y T)))
      (((gffLaw B (fun _=>0)).map (restrictDist X)).prod
        ((gffLaw C (fun _=>0)).map (restrictDist Y))) := by
  have hV := insideCompactly_sup hX hY
  have hV' : X⊔Y≤B⊔C := fun _ hz=>hV.2 (subset_closure hz)
  have hWU := sup_le hBU hCU
  have he := proper_equiv_ref hU hm hWU hV.1 hV.2 (hBne.mono le_sup_left)
  rw [show (restrictField (U:=U) (X⊔Y))=restrictDist (X⊔Y) from funext (restrictField_eq (hV'.trans hWU)),
    show (restrictField (U:=B⊔C) (X⊔Y))=restrictDist (X⊔Y) from funext (restrictField_eq hV')] at he
  exact collar_pair_equiv_of_local hX hY hB hC hBC hBU hCU he

theorem plane_joint_collars_equiv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {X Y B C : Window} (hX : insideCompactly X B) (hY : insideCompactly Y C)
    (hB : Bornology.IsBounded (points B)) (hC : Bornology.IsBounded (points C))
    (hBne : (points B).Nonempty) (hBC : Disjoint (points B) (points C)) :
    Equivalent (((P.prod volume).map (model 1 h)).map (fun T=>(restrictDist X T,restrictDist Y T)))
      (((gffLaw B (fun _=>0)).map (restrictDist X)).prod
        ((gffLaw C (fun _=>0)).map (restrictDist Y))) := by
  have hV := insideCompactly_sup hX hY
  have he := unpinned_local_equiv (W:=B⊔C) (hB.union hC) (hBne.mono le_sup_left) hV hh
  exact collar_pair_equiv_of_local hX hY hB hC hBC le_top le_top he

end IGBlueprint.Lib.N22_1
