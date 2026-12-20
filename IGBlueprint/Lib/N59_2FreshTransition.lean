import IGBlueprint.Lib.N59_2DeckExterior
import IGBlueprint.Lib.N17_2Far

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace IGBlueprint.Lib.N59_2

theorem mobiusSphere_bijOn_frontier {a b c d : ℝ} (hdet : 0<a*d-b*c) :
    BijOn (mobiusSphere a b c d) (frontier half) (frontier half) := by
  rw [N1_1.isOpen_half.frontier_eq]
  have hc := mobiusSphere_bijOn_closure hdet
  have hh := mobiusSphere_mapsTo_half hdet
  have hi := mobiusSphere_injective hdet
  refine ⟨?_,hi.injOn,?_⟩
  · intro z hz
    refine ⟨hc.mapsTo hz.1,?_⟩
    intro hy
    obtain ⟨w,hw,he⟩ := hh.surjOn hy
    exact hz.2 ((hi he) ▸ hw)
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := hc.surjOn hw.1
    exact ⟨z,⟨hz,fun h => hw.2 (hh.mapsTo h)⟩,rfl⟩

/-- An exact transition between finite slit charts preserves the unique
fresh boundary driver, including its uniqueness clause. -/
theorem deck_fresh_transition {A : Curve} {u : ℂ} (hu : u∈H)
    (ha : A.liftedStem u) (hopen : A.openTrace⊆half)
    {x : ℝ} (hx : A.freshChart x) (n : ℤ)
    {a b c d : ℝ} (hdet : 0<a*d-b*c)
    (he : EqOn ((A.map (coverShift n)).hydroChart ∘ mobiusSphere a b c d)
      (coverShift n ∘ A.hydroChart) (closure half)) :
    ∃ y : ℝ, mobiusSphere a b c d (realPt x)=realPt y ∧
      (A.map (coverShift n)).freshChart y := by
  let B := A.map (coverShift n)
  let M := mobiusSphere a b c d
  let T := coverShift n
  obtain ⟨hb,ho⟩ := coverShift_liftedStem hu ha hopen n
  have hhydro := finite_halfCut_hydro ⟨0,hb.2.1⟩ hb.2.2.1.1
  have hfinish : B.finish=T A.finish := (N74_1Prop.start_finish_map ha.1
    (coverShift_continuous n) (coverShift_injective n)).2
  have hxR : realPt x∈frontier half := by
    rw [N1_1.isOpen_half.frontier_eq]
    exact N4_5B.realPt_mem_frontier x
  have hxC : realPt x∈closure half := (N4_5B.realPt_mem_frontier x).1
  have hMx : M (realPt x)∈frontier half := (mobiusSphere_bijOn_frontier hdet).mapsTo hxR
  have hBx : B.hydroChart (M (realPt x))=B.finish := by
    have h := he hxC
    change B.hydroChart (M (realPt x))=T (A.hydroChart (realPt x)) at h
    rw [hx.2.2.1,←hfinish] at h
    exact h
  have hMfin : M (realPt x)≠pole := by
    intro h
    rw [h,hhydro.2.1] at hBx
    obtain ⟨z,hz,heq⟩ := hb.2.2.1.2.1
    rw [←hBx] at heq
    exact OnePoint.coe_ne_infty _ heq
  obtain ⟨y,hy⟩ := (N17_2Far.frontier_half_cases hMx).resolve_left hMfin
  change M (realPt x)=realPt y at hy
  refine ⟨y,hy,⟨hb.2.2.1,hhydro,?_,?_⟩⟩
  · rw [←hy]
    exact hBx
  · intro y' hy'
    have hyR : realPt y'∈frontier half := by rw [N1_1.isOpen_half.frontier_eq]; exact N4_5B.realPt_mem_frontier y'
    obtain ⟨z,hz,hMz⟩ := (mobiusSphere_bijOn_frontier hdet).surjOn hyR
    change M z=realPt y' at hMz
    have hzC : z∈closure half := by
      rw [N1_1.isOpen_half.frontier_eq] at hz
      exact hz.1
    have hAz := he hzC
    change B.hydroChart (M z)=T (A.hydroChart z) at hAz
    rw [hMz,hy',hfinish] at hAz
    have hAz' : A.hydroChart z=A.finish := (coverShift_injective n hAz).symm
    have hzfin : z≠pole := by
      intro h
      rw [h,hx.2.1.2.1] at hAz'
      obtain ⟨w,hw,heq⟩ := ha.2.2.1.2.1
      rw [←hAz'] at heq
      exact OnePoint.coe_ne_infty _ heq
    obtain ⟨w,hw⟩ := (N17_2Far.frontier_half_cases hz).resolve_left hzfin
    change z=realPt w at hw
    rw [hw] at hAz'
    have hwx := hx.2.2.2 w hAz'
    rw [hw,hwx,hy] at hMz
    exact N4_5D.realPt_inj hMz.symm

end IGBlueprint.Lib.N59_2
