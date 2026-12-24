import IGBlueprint.Lib.N79_1FedSnfKer
import IGBlueprint.Lib.N79_1FofTop
import IGBlueprint.Lib.N79_1TrwSml
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N79_1Angle
import IGBlueprint.Lib.N29_8PropLaw

/-!
# Second line of node 79.1: the followed line in the disk, in the frame of the first line

`diskRefAt_true`: `N79_1Trw.DiskRefAt true`, the followed line in the disk at the words of the cuts, from `fore_followed`: the rays of the angle 0 of the field plus `p.d` are the rays of the angle `pathAngle p true` of the field. (`DiskFollowAt true` also asks for
the words `diskWord p w v true` with `w - v ∈ {0, 2π}`, which are no words of a cut and which `ForeGapStep`, `ForeMoveStep` do not reach.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnd (refWordAt diskRayAt)
open IGBlueprint.Lib.N21_1Parts (DiskKernelsBody)

/-- The rays of the angle 0 of the field plus `p.d` in a disc on which the argument is continuous. -/
theorem diskRay_shift {p : PairParameters} (hp : p.good) {σ β : ℝ} {c z : ℂ} {η : ℝ} (hD : ball c η ⊆ D)
    (hc : ∀ ζ ∈ ball c η, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re) (V U : Window) (φ : DiskField) :
    diskRay p σ β V (win (ball c η)) U z (shift φ p.d) = diskRayAt true p σ β V (win (ball c η)) U z φ := by
  have hpO : points (win (ball c η)) = ball c η := isOpen_ball.interior_eq
  have hle : win (ball c η) ≤ dWin := interior_mono hD
  have hb : ContinuousOn (fun ζ : ℂ => σ * (β + Complex.arg (ζ * Complex.exp (-(β : ℂ) * Complex.I)))) (points (win (ball c η))) := by
    rw [hpO]
    refine continuousOn_const.mul (continuousOn_const.add fun ζ hζ => ?_)
    exact ((Complex.continuousAt_arg (Or.inl (hc ζ hζ))).comp (f := fun ζ : ℂ => ζ * Complex.exp (-(β : ℂ) * Complex.I))
      (continuous_id.mul continuous_const).continuousAt).continuousWithinAt
  have e : moveField (around (win (ball c η)) z) z 0 (diskAngular σ β (win (ball c η)) (shift φ p.d)) =
      moveField (around (win (ball c η)) z) z (AnnularCut.pathAngle p true * chi p.q) (diskAngular σ β (win (ball c η)) φ) := by
    unfold diskAngular
    rw [N21_2.pullAdd_shift_window differentiableOn_id (injOn_id _) hle hb, N29_8Prop.moveField_shift (N79_1Angle.mapsTo_around c z η), zero_add, N79_1FedSnd.angle_true hp]
  unfold diskRay diskRayAt
  rw [e]

/-- **`DiskRefAt true` from `fore_followed`**, that is from the two open parts of `N79_1FofTxt`. -/
theorem diskRefAt_true (h1 : N79_1Fof.ForeGapStep) (h2 : N79_1Fof.ForeMoveStep) : N79_1Trw.DiskRefAt true := by
  intro p I hp hI hs ht L hL Ω hΩ hΩD Z hZ
  have h3 := ae_shift (u := p.d) hp.1.1 hL (fore_legal hp hI hs ht) fun L' hL' => N79_1Fof.fore_followed_of h1 h2 p I hp hI hs ht L' hL' Ω hΩ hΩD Z hZ
  filter_upwards [h3] with y hy t ht0 htΩ N hN e he
  obtain ⟨n, c, δ, η, ε, β, a, b, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := hy t ht0 htΩ N hN e he
  have hηε : ball c (η : ℝ) ⊆ ball c (ε : ℝ) := ball_subset_ball (by exact_mod_cast k3.le)
  refine ⟨n, c, δ, η, ε, β, a, b, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, ?_⟩
  rw [← diskRay_shift hp (fun ζ hζ => (hΩD (k4 (hηε hζ)).2).1) (fun ζ hζ => k12 ζ (hηε hζ))]
  exact k13

end IGBlueprint.Lib.N79_1FedSnf
