import IGBlueprint.Lib.N4_1LaunchPathAC
import IGBlueprint.Lib.N4_1CommonReferenceLaw
import IGBlueprint.Lib.N4_1ProtectedHullData
import IGBlueprint.Lib.N61_1U

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper ConformalImage

/-- The physical path segments of any two matching coupled launches
have mutually absolutely continuous laws. -/
theorem launch_path_pair_ac {N : Nest} {A B : Launch} {q : ℝ} (hq : 0<q)
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B)
    {eA eB : Experiment} {XA : eA.space → Stage} {XB : eB.space → Stage}
    {hAfield : eA.space → HField} {hBfield : eB.space → HField}
    (hCCA : CompletedCoupling q A.word eA.law XA hAfield)
    (hCCB : CompletedCoupling q B.word eB.law XB hBfield) :
    Equivalent (eA.law.map fun ω => A.segment N (XA ω).path)
      (eB.law.map fun ω => B.segment N (XB ω).path) := by
  obtain ⟨L,R,x,hL,hRi,hRx,hxm,hm⟩ := exists_common_buffer hN hA hAB
  have hx : x∈Ioo N.inner.r N.middle.r := ⟨hRi.trans hRx,hxm⟩
  have hmL := hm L (by simp)
  have hmR := hm R (by simp)
  let KA := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
  let KB := H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)
  have hKA : IsHPHull KA := launch_target_outer_hull hN hA hx
  have hKB : IsHPHull KB := launch_target_outer_hull hN hB hx
  let φ := mapOut KA
  let ψ := mapOut KB
  have hφ : IsMapOut KA φ := ConformalImage.isMapOut_mapOut hKA
  have hψ : IsMapOut KB ψ := ConformalImage.isMapOut_mapOut hKB
  obtain ⟨c,nAL,nAR,nBL,nBR,hAL,hAR,hBL,hBR,hc,hu,hv,hlaw,hmAL,hmAR,hmBL,hmBR,hoAL,hoAR,hoBL,hoBR,hchart⟩ :=
    common_target_words hq hN hA hB hAB hx hL.1 hL.2 hRi hRx hmL hmR hKA hKB hφ hψ
  have hL0 : L<0 := hL.2.trans hN.1.1
  have hR0 : 0<R := hN.1.2.1.trans hRi
  have hI : Icc L R⊆Ioo N.outer.l N.outer.r := fun y hy =>
    ⟨(hN.2.2.2.2.1.trans hL.1).trans_le hy.1,hy.2.trans_lt (hRx.trans (hxm.trans hN.2.2.2.2.2.1))⟩
  have hleft (E : Launch) (hE : E.valid N) : E.wall L<0 := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨le_rfl,(hL0.trans hR0).le⟩))
      (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩)) hL0
  have hright (E : Launch) (hE : E.valid N) : 0<E.wall R := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩))
      (Ioo_subset_Icc_self (hI ⟨(hL0.trans hR0).le,le_rfl⟩)) hR0
  let u := prefixWord A.word hAL hAR (initialRealChart (A.wall x) φ)
  let v := prefixWord B.word hBL hBR (fun y => initialRealChart (B.wall x) ψ y/c)
  let v' := prefixWord B.word hBL hBR (initialRealChart (B.wall x) ψ)
  have hv' : N61_1.wdil c v=v' := prefixWord_dilate hBL hBR _ hc
  have hv'o : v'.ordered := hv' ▸ N61_1.ordered_wdil hc hv.1
  have hAc := launch_path_ac_reference hN hA hx hL.1.le hL.2 hRi hRx (hleft A hA) (hright A hA) hKA hq
    hAL hAR (fun i => ⟨(hmAL i).1.le,hA.1.1.2.1 _⟩) (fun i => ⟨hA.1.1.2.2.2 _,(hmAR i).2.le⟩)
    (fun i hi => (hoAL i hi).le) (fun i hi => (hoAR i hi).le) hu.1 hCCA
  have hBc := launch_path_ac_reference hN hB hx hL.1.le hL.2 hRi hRx (hleft B hB) (hright B hB) hKB hq
    hBL hBR (fun i => ⟨(hmBL i).1.le,hB.1.1.2.1 _⟩) (fun i => ⟨hB.1.1.2.2.2 _,(hmBR i).2.le⟩)
    (fun i hi => (hoBL i hi).le) (fun i hi => (hoBR i hi).le) hv'o hCCB
  have hlaw' : chordal q u=chordal q v := hlaw
  have hRef' : (chordal q v').map (referenceRecord N (targetPhysicalChart B x ψ))=
      (chordal q u).map (referenceRecord N (targetPhysicalChart A x φ)) := by
    have h := reference_law_dilate hN hA hB hx hL.1.le hL.2 hRi hRx hKA hKB hφ hψ hc hchart hq hv
    rw [hv',←hlaw'] at h
    exact h
  change (eB.law.map fun ω => B.segment N (XB ω).path)≪
    (chordal q v').map (referenceRecord N (targetPhysicalChart B x ψ)) ∧
    (chordal q v').map (referenceRecord N (targetPhysicalChart B x ψ))≪
    (eB.law.map fun ω => B.segment N (XB ω).path) at hBc
  rw [hRef'] at hBc
  exact ⟨hAc.1.trans hBc.2,hBc.1.trans hAc.2⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.launch_path_pair_ac
