import IGBlueprint.Lib.N4_1CapDisjoint
import InteractingSLE.Foundations.Loewner.ConformalImageFullAux8
import InteractingSLE.Foundations.Loewner.HullExists

/-! The image-rate theorem with the disjoint hull hypotheses supplied
by an actual stopped launch prefix, including the full filled hull. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex Metric Filter
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem launch_retarget_prefix_subset {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    (x : ℝ) {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    anchorMap (A.wall x) '' (c.through (A.embed '' N.inner.edge.trace)).finiteTrace ⊆
      (anchorMap (A.wall x) ∘ localCoord A.embed) '' closure (points N.inner.inside) := by
  rintro _ ⟨z,hz,rfl⟩
  have hj := segment_trace_subset hN hA h0 hc hz
  obtain ⟨y,hy,he⟩ := hj
  have hp : y ≠ pole := fun h => hN.1.2.2.2.2.2.2.2 (h ▸ hy)
  rcases e : y with _ | w
  · exact absurd e hp
  · rw [e] at hy he
    have hw : w ∈ closure (points N.inner.inside) := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      exact hy
    have he' : localCoord A.embed w = z := OnePoint.coe_injective
      ((launch_inner_pt_closure hN hA hw).trans he)
    exact ⟨w,hw,by simp [Function.comp_def,he']⟩

theorem launch_retarget_image_rate {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) {W : ℝ → ℝ} (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T)
    (hseed : (W 0 : ℂ) = anchorMap (A.wall x) 0)
    (hfill : QuantumZipper.fwdHull W T = fillH (anchorMap (A.wall x) ''
      (c.through (A.embed '' N.inner.edge.trace)).finiteTrace)) :
    let K := H \ anchorMap (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    ∃ φ : ℂ → ℂ, IsMapOut K φ ∧
      ∃ (a W' : ℝ → ℝ), Continuous W' ∧ a 0 = 0 ∧ StrictMonoOn a (Icc 0 T) ∧
        ContinuousOn a (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
          (∃ hK : IsHPHull (φ '' QuantumZipper.fwdHull W t), a t = HPHull.hcap ⟨_,hK⟩ / 2) ∧
          QuantumZipper.fwdHull W' (a t) = φ '' QuantumZipper.fwdHull W t ∧
          ∀ R : ℂ → ℂ, IsMapOut ((fun z => QuantumZipper.fwdMap W t z + W t) '' K) R →
            (∀ z ∈ H \ (K ∪ QuantumZipper.fwdHull W t),
              QuantumZipper.fwdMap W' (a t) (φ z) + W' (a t) =
                R (QuantumZipper.fwdMap W t z + W t)) ∧
            Tendsto R (𝓝[H] (W t : ℂ)) (𝓝 (W' (a t) : ℂ)) ∧
            (∃ δ > 0, ∃ Rext : ℂ → ℂ, DifferentiableOn ℂ Rext (ball (W t : ℂ) δ) ∧
              EqOn Rext R (ball (W t : ℂ) δ ∩ H)) ∧
            ∀ δ > 0, ∀ Rext : ℂ → ℂ, DifferentiableOn ℂ Rext (ball (W t : ℂ) δ) →
              EqOn Rext R (ball (W t : ℂ) δ ∩ H) →
              0 < (deriv Rext (W t)).re ∧ (deriv Rext (W t)).im = 0 ∧
                HasDerivWithinAt a ((deriv Rext (W t)).re ^ 2) (Icc 0 T) t := by
  intro K
  have hxmid : x ∈ N.middle.flat := ⟨hN.2.1.1.le.trans (hN.1.2.1.le.trans hx.1.le),hx.2.le⟩
  have hK : IsHPHull K := launch_retarget_hull hN hA (cap_real_mem_closure hN.2.1 hxmid)
  obtain ⟨φ,hφ⟩ := hK.exists_isMapOut
  have hd : Disjoint (closure K) (insert (W 0 : ℂ) (closure (QuantumZipper.fwdHull W T))) := by
    rw [hseed,hfill]
    exact launch_retarget_filled_disjoint hN hA hx (launch_retarget_prefix_subset hN hA x h0 hc)
  exact ⟨φ,hφ,ConformalImageFull.exists_loewner_image_rate hW hT hK hφ hd⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_retarget_prefix_subset
#print axioms IGBlueprint.Lib.N4_1.launch_retarget_image_rate
