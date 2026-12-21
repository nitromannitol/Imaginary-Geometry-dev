import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow
import QuantumZipper.Proofs.Zipper.JointModDet
import InteractingSLE.Foundations.Loewner.ConformalImageFullAux8


/-! Joint interior continuity of the actual two-flow transition on
its live coordinate region. At each live point one can use a short
longer forward solution and a fixed disc of nearby initial points. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

def LiveFlow (W : ℝ → ℝ) : Set (ℝ × ℂ) :=
  {p | 0 ≤ p.1 ∧ p.2 ∈ H \ fwdHull W p.1}

theorem continuousOn_liveFwdMap {W : ℝ → ℝ} (hW : Continuous W) :
    ContinuousOn (fun p : ℝ × ℂ => fwdMap W p.1 p.2) (LiveFlow W) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  obtain ⟨-,S,hTS,v,hv⟩ := (FwdHolo.mem_compl_fwdHull_iff ht).1 hz
  have hS : 0 ≤ S := ht.trans hTS.le
  obtain ⟨δ,hδ,hl⟩ := exists_two_mul_le_norm_of_isForwardSol hS hv
  have hr : 0 < ZhanGT4.aliveRad S δ := ZhanGT4.aliveRad_pos hδ
  have hc := ZhanGT4.continuousOn_fwdMap_aliveDisc hW hv hδ hl (t,z)
    ⟨⟨ht,hTS.le⟩,mem_ball_self hr⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  have ht' : ∀ᶠ q : ℝ × ℂ in 𝓝[LiveFlow W] (t,z), q.1 < S :=
    ((continuous_fst.tendsto (t,z)).eventually (Iio_mem_nhds hTS)).filter_mono nhdsWithin_le_nhds
  have hz' : ∀ᶠ q : ℝ × ℂ in 𝓝[LiveFlow W] (t,z), q.2 ∈ ball z (ZhanGT4.aliveRad S δ) :=
    ((continuous_snd.tendsto (t,z)).eventually (ball_mem_nhds z hr)).filter_mono nhdsWithin_le_nhds
  have hlive : ∀ᶠ q in 𝓝[LiveFlow W] (t,z), q ∈ LiveFlow W := self_mem_nhdsWithin
  filter_upwards [ht',hz',hlive] with q hqt hqz hq
  exact ⟨⟨hq.1,hqt.le⟩,hqz⟩

def transitionInterior (W V : ℝ → ℝ) (φ : ℂ → ℂ) (s : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  fwdMap V (s t) (φ (fwdMapInv W t (z-W t))) + V (s t)

theorem continuousOn_transitionInterior {W V : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hV : Continuous V) {T : ℝ} {J : Set ℝ} (hJ : J ⊆ Icc 0 T) {O D : Set ℂ} (hOH : O ⊆ H)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T))
    (hD : ∀ t ∈ J, ∀ z ∈ O, fwdMapInv W t (z-W t) ∈ D)
    (hlive : ∀ t ∈ J, ∀ z ∈ O, (s t,φ (fwdMapInv W t (z-W t))) ∈ LiveFlow V) :
    ContinuousOn (fun p : ℝ × ℂ => transitionInterior W V φ s p.1 p.2) (J ×ˢ O) := by
  let P := J ×ˢ O
  have hshift : Continuous (fun p : ℝ × ℂ => (p.1,p.2-(W p.1 : ℂ))) :=
    continuous_fst.prodMk (continuous_snd.sub (continuous_ofReal.comp (hW.comp continuous_fst)))
  have hmap : MapsTo (fun p : ℝ × ℂ => (p.1,p.2-(W p.1 : ℂ))) P (Icc 0 T ×ˢ H) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    refine ⟨hJ ht,?_⟩
    change 0 < (z-(W t : ℂ)).im
    rw [sub_im,ofReal_im,sub_zero]
    exact hOH hz
  have hinv : ContinuousOn (fun p : ℝ × ℂ => fwdMapInv W p.1 (p.2-W p.1)) P :=
    (RegUnif.continuousOn_fwdMapInv_joint hW hW0 T).comp hshift.continuousOn hmap
  have hφc : ContinuousOn (fun p : ℝ × ℂ => φ (fwdMapInv W p.1 (p.2-W p.1))) P :=
    hφ.comp hinv fun p hp => hD _ hp.1 _ hp.2
  have hsc : ContinuousOn (fun p : ℝ × ℂ => s p.1) P := hs.comp continuous_fst.continuousOn fun p hp => hJ hp.1
  have hF := (continuousOn_liveFwdMap hV).comp (hsc.prodMk hφc) fun p hp => hlive _ hp.1 _ hp.2
  exact hF.add (continuous_ofReal.continuousOn.comp (hV.continuousOn.comp hsc (mapsTo_univ _ _)) (mapsTo_univ _ _))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.LiveFlow
#print axioms IGBlueprint.Lib.N4_1.continuousOn_liveFwdMap
#print axioms IGBlueprint.Lib.N4_1.transitionInterior
#print axioms IGBlueprint.Lib.N4_1.continuousOn_transitionInterior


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
