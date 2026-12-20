import IGBlueprint.RealReadings
import IGBlueprint.Lib.N59_2SlitNeighborhood
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N59_2FiniteHydro

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N59_2

/-- The finite planar track agrees with the value image of the trace. -/
theorem halfCut_track_trace (A : Curve) : A.halfCut.track 1=value '' A.trace := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨A.run t,⟨t,⟨t.property,by exact_mod_cast ht.2⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨⟨t,ht.1⟩,⟨zero_le,by exact_mod_cast ht.2⟩,rfl⟩

/-- An exposed incoming tip with a simple disjoint outgoing continuation
admits a finite-plane local straightening of its entire old track. -/
theorem exposed_slit_neighborhood {A Y : Curve} (ha : A.exposedTip)
    (hy : Y.Simple) (hj : Y.start=A.finish) (hdis : Y.trace∩A.trace={A.finish}) :
    ∃ F : ℂ ≃ₜ ℂ, F 0=value A.finish ∧ ∃ r>0,F '' ball 0 r⊆H ∧
      F ⁻¹' (A.halfCut.track 1)∩ball 0 r=(Complex.ofReal '' Iic (0:ℝ))∩ball 0 r := by
  obtain ⟨t,ht,hT,hTH,hsep⟩ := ha.2.2.2
  let T := A.part t 1
  have hTf : T.finish=A.finish := N1_1J.part_finish A t 1
  have hTs : T.start=A.run t := N1_1J.part_start A t 1
  have hY0 : Y.run 0∈half := by change Y.start∈half; rw [hj]; exact ha.2.1
  obtain ⟨δ,hδ,hδH⟩ := Metric.mem_nhds_iff.1 ((N1_1.isOpen_half.preimage (N17_2Window.continuous_run Y)).mem_nhds hY0)
  let e := min (δ/2) (1/2)
  have he : 0<e := lt_min (by positivity) (by norm_num)
  have he1 : e<1 := (min_le_right _ _).trans_lt (by norm_num)
  have heδ : e<δ := (min_le_left _ _).trans_lt (by linarith)
  let V := Y.part 0 e
  have hV := N4_5B.simple_part hy le_rfl he he1.le
  have hVs : V.start=Y.start := N1_1J.part_start Y 0 e
  have hVtrace := N15_1.trace_part Y le_rfl he.le he1.le
  have hTtrace := N15_1.trace_part A ht.1.le ht.2.le le_rfl
  have hVH : V.trace⊆half := by
    rw [hVtrace]
    rintro _ ⟨s,hs,rfl⟩
    exact hδH (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]; exact hs.2.trans_lt heδ)
  have hTv : T.trace⊆A.trace := by rw [hTtrace]; exact image_mono fun s hs => ⟨ht.1.le.trans hs.1,hs.2⟩
  have hVv : V.trace⊆Y.trace := by rw [hVtrace]; exact image_mono fun s hs => ⟨hs.1,hs.2.trans he1.le⟩
  have hTV : T.finish=V.start := hTf.trans (hj.symm.trans hVs.symm)
  have hTVdis : T.trace∩V.trace={T.finish} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      have hh : z∈Y.trace∩A.trace := ⟨hVv hz.2,hTv hz.1⟩
      rwa [hdis,←hTf] at hh
    · rintro _ rfl
      refine ⟨⟨1,unitInterval.one_mem,rfl⟩,?_⟩
      rw [hTV]
      exact ⟨0,unitInterval.zero_mem,rfl⟩
  have hnP : pole∉half := by rintro ⟨z,hz,he⟩; exact OnePoint.coe_ne_infty z he
  obtain ⟨F,hF,hFin,hFout⟩ := joined_planar_arc hT hV (fun h => hnP (hTH h)) (fun h => hnP (hVH h)) hTV hTVdis
  let D := value '' (A.run '' Icc 0 t)
  let C := value '' (T.trace\{T.start})
  have hD : IsClosed D := by
    apply IsCompact.isClosed
    apply (isCompact_Icc.image (N17_2Window.continuous_run A)).image_of_continuousOn
    intro p hp
    have hpA : p∈A.trace := by obtain ⟨s,hs,rfl⟩ := hp; exact ⟨s,⟨hs.1,hs.2.trans ht.2.le⟩,rfl⟩
    exact (N4_5.continuousAt_value (fun he => (ha.1 hpA).2 (by simp [he]))).continuousWithinAt
  have hpD : value A.finish∉D := by
    rintro ⟨_,⟨s,hs,rfl⟩,he⟩
    have hfinA (p : Sph) (hp : p∈A.trace) : p≠pole := fun e => (ha.1 hp).2 (by simp [e])
    have hsA : A.run s∈A.trace := ⟨s,⟨hs.1,hs.2.trans ht.2.le⟩,rfl⟩
    have hfA : A.finish∈A.trace := ⟨1,unitInterval.one_mem,rfl⟩
    have hEq : A.run s=A.finish := by rw [←N4_5.pt_value' (hfinA _ hsA),←N4_5.pt_value' (hfinA _ hfA),he]
    have htimes : s∈A.times A.finish := ⟨⟨hs.1,hs.2.trans ht.2.le⟩,hEq⟩
    rw [ha.2.2.1] at htimes
    have hs1 : s=1 := htimes
    linarith [hs.2,ht.2]
  have hpH : value A.finish∈H := by obtain ⟨z,hz,hz'⟩ := ha.2.1; rw [←hz']; exact hz
  have htrack : A.halfCut.track 1=C∪D := by
    rw [halfCut_track_trace]
    dsimp [C,D]
    rw [←image_union]
    congr 1
    ext p
    constructor
    · rintro ⟨s,hs,rfl⟩
      by_cases hst : s≤t
      · exact Or.inr ⟨s,⟨hs.1,hst⟩,rfl⟩
      · left
        refine ⟨?_,?_⟩
        · rw [hTtrace]; exact ⟨s,⟨le_of_not_ge hst,hs.2⟩,rfl⟩
        · intro he
          rw [show T.start=A.run t from hTs] at he
          exact (disjoint_left.1 hsep ⟨s,⟨lt_of_not_ge hst,hs.2⟩,rfl⟩) ⟨t,⟨ht.1.le,le_rfl⟩,he.symm⟩
    · rintro (hp|⟨s,hs,rfl⟩)
      · exact hTv hp.1
      · exact ⟨s,⟨hs.1,hs.2.trans ht.2.le⟩,rfl⟩
  have hp : F 0=value A.finish := hF.trans (congrArg value hTf)
  obtain ⟨r,hr,hH,hflat⟩ := exists_slit_neighborhood hD hpD hpH F hp hFin
  exact ⟨F,hp,r,hr,hH,htrack.symm ▸ hflat⟩

end IGBlueprint.Lib.N59_2
