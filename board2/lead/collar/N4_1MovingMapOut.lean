import IGBlueprint.Lib.N4_1LiveChart
import InteractingSLE.Foundations.Loewner.ConformalImageFullAux8

/-! Joint interior continuity of the actual moving map-out of a remote
obstacle, using the conformal-image hull and its capacity clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem continuousOn_movingMapOut {W V : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hV : Continuous V) {T : ℝ} {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint (closure K) (closure (fwdHull W T))) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T))
    (hspos : ∀ t ∈ Icc 0 T, 0 ≤ s t)
    (hhull : ∀ t ∈ Icc 0 T, fwdHull V (s t) = φ '' fwdHull W t)
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ H \ (K ∪ fwdHull W t),
      gmap V (s t) (φ z) = mapOut (obstacle W K t) (gmap W t z))
    {J : Set ℝ} (hJ : J ⊆ Icc 0 T) {O : Set ℂ} (hOH : O ⊆ H) (hO : ∀ t ∈ J, Disjoint O (obstacle W K t)) :
    ContinuousOn (fun p : ℝ × ℂ => mapOut (obstacle W K p.1) p.2) (J ×ˢ O) := by
  have hshift : ∀ t ∈ J, ∀ z ∈ O, z - (W t : ℂ) ∈ H := by
    intro t ht z hz
    change 0 < (z-(W t : ℂ)).im
    rw [sub_im,ofReal_im,sub_zero]
    exact hOH hz
  have hpre : ∀ t ∈ J, ∀ z ∈ O, fwdMapInv W t (z-W t) ∈ H \ (K ∪ fwdHull W t) := by
    intro t ht z hz
    have hp := RS.fwdMapInv_mem_compl_fwdHull hW hW0 (hJ ht).1 (hshift t ht z hz)
    refine ⟨hp.1,fun h => h.elim ?_ hp.2⟩
    intro hk
    have him : gmap W t (fwdMapInv W t (z-W t)) = z := by
      rw [gmap,RS.fwdMap_fwdMapInv hW hW0 (hJ ht).1 (hshift t ht z hz),sub_add_cancel]
    exact Set.disjoint_left.1 (hO t ht) hz ⟨_,hk,him⟩
  have hpreK : ∀ t ∈ J, ∀ z ∈ O, fwdMapInv W t (z-W t) ∈ H \ K := fun t ht z hz =>
    ⟨(hpre t ht z hz).1,fun h => (hpre t ht z hz).2 (Or.inl h)⟩
  have hlive : ∀ t ∈ J, ∀ z ∈ O, (s t,φ (fwdMapInv W t (z-W t))) ∈ LiveFlow V := by
    intro t ht z hz
    refine ⟨hspos t (hJ ht),hφ.1.2.mapsTo (hpreK t ht z hz),?_⟩
    rw [hhull t (hJ ht)]
    rintro ⟨w,hw,he⟩
    have hwK : w ∈ H \ K := ⟨(fwdHull_mono.2 t) hw,fun h => Set.disjoint_left.1 hd
      (subset_closure h) (subset_closure ((fwdHull_mono.1 (hJ ht).2) hw))⟩
    have h := hφ.1.2.injOn hwK (hpreK t ht z hz) he
    exact (hpre t ht z hz).2 (Or.inr (h ▸ hw))
  have hc := continuousOn_transitionInterior hW hW0 hV hJ hOH hφ.1.1.continuousOn hs hpreK hlive
  refine hc.congr ?_
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change t ∈ J at ht
  change z ∈ O at hz
  have he := heq t (hJ ht) _ (hpre t ht z hz)
  have hi : gmap W t (fwdMapInv W t (z-W t)) = z := by
    rw [gmap,RS.fwdMap_fwdMapInv hW hW0 (hJ ht).1 (hshift t ht z hz),sub_add_cancel]
  rw [hi] at he
  exact he.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continuousOn_movingMapOut
