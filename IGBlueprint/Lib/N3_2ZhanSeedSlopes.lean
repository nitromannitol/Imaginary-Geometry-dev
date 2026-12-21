import IGBlueprint.Lib.N3_2ZhanCorrectionAxis
import InteractingSLE.Spec.ZhanGT4.DualSeedBoundAnalytic

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open InteractingSLE.ZhanGT4 QuantumZipper
namespace IGBlueprint.Lib.N3_2

/-- Both divided differences of the actual image mapping-out
function are continuous along the moving driver and force point,
including the equal seed-coordinate entrance. -/
theorem intermediate_seed_slopes_continuous {W : ℝ→ℝ} {A : Set ℂ}
    {φ : ℂ→ℂ} {T : ℝ} {a W' : ℝ→ℝ} (h : OwnData W A φ T a W')
    {b c y r : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' A))
    (hWm : ∀ t∈Icc b c,(W t:ℂ)∈ball (y:ℂ) r)
    {V : ℝ→ℝ} (hVc : ContinuousOn V (Icc b c))
    (hVm : ∀ t∈Icc b c,(V t:ℂ)∈ball (y:ℂ) r) :
    let F := fun t (x : ℝ)=>(ownExt W W' a φ t x).re
    ContinuousOn (fun t=>dslope (F t) (W t) (V t)) (Icc b c) ∧
      ContinuousOn (fun t=>dslope (dslope (F t) (W t)) (W t) (V t)) (Icc b c) := by
  intro F
  have hWc : ContinuousOn W (Icc b c) := h.cont.continuousOn
  have h1 := continuousOn_dslope_real_family
    (fun t ht=>(h.box_props hJ hdisj ht).1) (h.continuousOn_box hJ hdisj)
    hWc hVc hWm hVm
  refine ⟨h1,?_⟩
  have h2 := continuousOn_dslope_real_family
    (fun t ht=>h.differentiableOn_q_box hJ hdisj hWm ht)
    (h.continuousOn_q_box hJ hdisj hWm) hWc hVc hWm hVm
  apply h2.congr
  intro t ht
  have hG := ((h.box_props hJ hdisj ht).1).differentiableAt (isOpen_ball.mem_nhds (hWm t ht))
  have he : (fun x : ℝ=>(dslope (ownExt W W' a φ t) (W t) x).re)=dslope (F t) (W t) := by
    funext x
    exact (dslope_restrict_re (v:=x) hG).symm
  rw [he]

end IGBlueprint.Lib.N3_2
