import IGBlueprint.Lib.N22_1PlaneSplit
import IGBlueprint.Lib.N22_1IntensityMixture
import IGBlueprint.Lib.N22_1UnpinnedLaw
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N21_2EntranceAssembly

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N25_2 LQGMetric InteractingSLE.GFF

/-- The absolute plane field intensity has the same null sets locally as
any bounded Dirichlet reference on a larger window. -/
theorem unpinned_local_equiv {V W : Window} (hWb : Bornology.IsBounded (points W))
    (hWne : (points W).Nonempty) (hV : insideCompactly V W)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld ⊤} (hh : IsWholePlaneGFF h P) :
    Equivalent (((P.prod volume).map (model 1 h)).map (restrictDist V))
      ((gffLaw W (fun _=>0)).map (restrictDist V)) := by
  obtain ⟨Ξ,_,Q,hQ,h',Z,K,hh',hZm,hKm,hZg,hInd,hH,hS⟩ := exists_plane_split hWb
  letI := hQ
  have hEq : (P.prod volume).map (model 1 h)=(Q.prod volume).map (model 1 h') := by
    rw [←unpinned_eq_model hh one_pos mass_entrancePlaneAnchor,←unpinned_eq_model hh' one_pos mass_entrancePlaneAnchor]
  rw [hEq,Measure.map_map (measurable_restrictDist V) (measurable_model 1 hh'.measurable)]
  refine equivalent_intensity_mixture (ν:=volume) (NeZero.ne (volume : Measure ℝ)) ?_ ?_
  · exact (measurable_restrictDist V).comp (measurable_model 1 hh'.measurable)
  · intro c
    let L := fun x : Ξ=>shift (K x) c
    have hLm : Measurable L := by
      apply measurable_distOn_iff.2
      intro φ
      simp only [L,shift_apply_window]
      exact ((measurable_distOn_apply φ).comp hKm).add_const _
    have hShift : Measurable (fun T : Fld W=>shift T c) := by
      apply measurable_distOn_iff.2
      intro φ
      simp only [shift_apply_window]
      exact (measurable_distOn_apply φ).add_const _
    have hInd' : IndepFun Z L Q := hInd.comp measurable_id hShift
    have hHL : ∀ᵐ x∂Q,HarmonicDist (L x) (points W) := by
      filter_upwards [hH] with x hx
      obtain ⟨g,hg,hR⟩ := hx
      refine ⟨fun z=>g z+c,fun z hz=>(hg z hz).add (InnerProductSpace.harmonicAt_const c),?_⟩
      intro φ hφ
      rw [shift_apply_window,hR φ hφ]
      unfold mass
      have hgI : Integrable (fun z=>g z*φ z) := by
        apply Continuous.integrable_of_hasCompactSupport
        · apply continuous_iff_continuousAt.2
          intro z
          by_cases hz : z∈points W
          · exact (hg z hz).1.continuousAt.mul φ.continuous.continuousAt
          · have hn : ∀ᶠ w in 𝓝 z,w∉tsupport φ := (isClosed_tsupport (φ : ℂ → ℝ)).isOpen_compl.mem_nhds (fun h=>hz (hφ h))
            exact (continuousAt_const (y:=(0:ℝ))).congr (hn.mono fun w hw=>by simp [image_eq_zero_of_notMem_tsupport hw])
        · exact φ.hasCompactSupport.mul_left
      rw [show (fun z=>(g z+c)*φ z)=(fun z=>g z*φ z+c*φ z) from funext fun z=>by ring,
        integral_add hgI ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _),integral_const_mul]
    have hV' : V≤W := fun z hz=>hV.2 (subset_closure hz)
    have he (x : Ξ) : restrictDist V (model 1 h' (x,c))=restrictDist V (Z x+L x) := by
      have hM : model 1 h' (x,c)=shift (h' x) c := by
        apply field_ext
        intro φ
        simp only [model,GFFInv.addConst_apply,shift_apply_window,one_mul]
        unfold mass
        ring
      rw [hM,←N25_2.restrictDist_restrictDist hV' le_top,←restrictField_eq le_top,restrict_shift le_top,
        restrictField_eq le_top,hS]
      simp only [shift,L,add_assoc]
    simp_rw [Function.comp_apply,he]
    exact split_equiv_ref (zbAdmissible_of_isBounded hWb) hWne hV.1 hV.2 hZm hLm hZg hInd' hHL

end IGBlueprint.Lib.N22_1
