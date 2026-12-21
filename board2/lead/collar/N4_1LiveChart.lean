import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow
import QuantumZipper.Proofs.Zipper.JointModDet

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
