import IGBlueprint.Lib.N4_1MovingMapOut
import IGBlueprint.Lib.N4_1CanonicalReflection
import IGBlueprint.Lib.N4_1ReflectedContinuity
import IGBlueprint.Lib.N4_1JointHolomorphic

/-! On a common protected real disc the actual reflected moving
map-out and all first two spatial derivatives are jointly continuous. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem moving_reflection_on_disc {W V : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hV : Continuous V) {T : ℝ} {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint (closure K) (closure (fwdHull W T))) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T))
    (hspos : ∀ t ∈ Icc 0 T, 0 ≤ s t)
    (hhull : ∀ t ∈ Icc 0 T, fwdHull V (s t) = φ '' fwdHull W t)
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ H \ (K ∪ fwdHull W t),
      gmap V (s t) (φ z) = mapOut (obstacle W K t) (gmap W t z))
    {J : Set ℝ} (hJ : J ⊆ Icc 0 T) (hJc : IsCompact J) {x ρ : ℝ} (hρ : 0 < ρ)
    (hO : ∀ t ∈ J, Disjoint (ball (x : ℂ) ρ) (obstacle W K t)) :
    let O := ball (x : ℂ) (ρ/2)
    let F := fun t => reflectMapOut (mapOut (obstacle W K t))
    (∀ t ∈ J, DifferentiableOn ℂ (F t) O ∧ InjOn (F t) O) ∧
      (∀ t ∈ J, ∀ z ∈ O, F t (conj z) = conj (F t z)) ∧
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (J ×ˢ O) := by
  intro O F
  have hE : ∀ t ∈ J, IsHPHull (obstacle W K t) := by
    intro t ht
    have ht' := hJ ht
    exact (ConformalImageFull.gmap_isMapOut hW hW0 ht'.1).isHPHull_image_of_disjoint_closure
      (isHPHull_fwdHull hW ht'.1) hK (hd.mono_right (closure_mono (QuantumZipper.fwdHull_mono.1 ht'.2))).symm
  have hF := fun t ht => reflectMapOut_protected (hE t ht) (isMapOut_mapOut (hE t ht)) hρ (hO t ht)
  have hupper := continuousOn_movingMapOut hW hW0 hV hK hφ hd hs hspos hhull heq hJ
    (show O ∩ H ⊆ H from inter_subset_right) (fun t ht => (hO t ht).mono_left (inter_subset_left.trans
      (ball_subset_ball (by linarith))))
  have hupper' : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ (O ∩ H)) := by
    apply hupper.congr
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    exact reflectMapOut_of_pos _ hz.2
  have hcont : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) :=
    reflected_joint_continuity (L := 48) (by norm_num) hupper'
      (fun t ht z hz w hw => (hF t ht).2.2.2.1 w hw z hz) (fun t ht => (hF t ht).2.2.1)
  exact ⟨fun t ht => ⟨(hF t ht).1,(hF t ht).2.1⟩,fun t ht => (hF t ht).2.2.1,hcont,
    continuousOn_deriv_family hJc isOpen_ball (fun t ht => (hF t ht).1) hcont,
    continuousOn_second_deriv_family hJc isOpen_ball (fun t ht => (hF t ht).1) hcont⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.moving_reflection_on_disc
