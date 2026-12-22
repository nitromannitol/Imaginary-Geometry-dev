import IGBlueprint.Lib.N27_4_HullEscape
import IGBlueprint.Lib.N27_4_JointData
import IGBlueprint.Lib.N27_4_JointTips

/-! The two slots seen through the joint chart (Node 27.4, card 200). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

structure JointView (a b : Stage) (s t : ℝ≥0) (x y : ℝ) (f : ℂ → ℂ) (α : ℂ → ℝ) : Prop where
  diff : DifferentiableOn ℂ f H
  inj : InjOn f H
  lift : Lift H f α
  left : MapsTo f H (H \ fillH (a.track s))
  right : MapsTo f H (H \ fillH (b.track t))
  ext : ∃ F : ℂ → ℂ, ContinuousOn F QuantumZipper.Hbar ∧ EqOn F f H ∧
    F (x : ℂ) = a.η s ∧ F (y : ℂ) = b.η t
  proper : ∀ u : ℝ, ∀ K ⊆ H \ jointSet a b s t, IsCompact K →
    ∀ᶠ z in 𝓝[H] (u : ℂ), f z ∉ K

theorem joint_view {a b : Stage} (ha : InnerStage a) (hb : InnerStage b)
    {u v : ℚ} (hs : ActiveCapSep a b u v) {x y : ℝ} (hxy : x < y) :
    let s := (u : ℝ).toNNReal
    let t := (v : ℝ).toNNReal
    jointLo a b s t < jointHi a b s t →
    JointView a b s t x y (jointF x y a b s t) (jointAngle x y a b s t) := by
  intro s t hlt
  obtain ⟨-, d2, -, d4⟩ := jointSet_data (Ω := Unit) (a := fun _ => a) (b := fun _ => b)
    measurable_const measurable_const (fun _ => ha) (fun _ => hb) s t
  have hK : IsCompact (jointSet a b s t) := d2 ()
  have hh : IsHPHull (fillH (jointSet a b s t)) := d4 ()
  have hc : 0 < jointScale x y a b s t := div_pos (sub_pos.2 hlt) (sub_pos.2 hxy)
  have hc0 : ((jointScale x y a b s t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  obtain ⟨j1, j2, j3, j4⟩ := joint_map_spec hh hc
    (jointLo a b s t - jointScale x y a b s t * x)
  obtain ⟨-, -, -, ψ, p1, p2, p3, p4, p5⟩ := joint_tips ha hb hs
  have ia : a.track s ⊆ jointSet a b s t := fun z hz => Or.inl hz
  have ib : b.track t ⊆ jointSet a b s t := fun z hz => Or.inr hz
  have hf : ∀ z ∈ H, jointF x y a b s t z = ψ (((jointScale x y a b s t : ℝ) : ℂ) * z +
      ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ)) :=
    link_chart p2 p3 j3.mapsTo j1
  have hcx : jointScale x y a b s t * x + (jointLo a b s t - jointScale x y a b s t * x) =
      jointLo a b s t := by ring
  have hcy : jointScale x y a b s t * y + (jointLo a b s t - jointScale x y a b s t * x) =
      jointHi a b s t := by
    have h1 : jointScale x y a b s t * (y - x) = jointHi a b s t - jointLo a b s t :=
      div_mul_cancel₀ _ (sub_pos.2 hxy).ne'
    linarith
  have hx' : ((jointScale x y a b s t : ℝ) : ℂ) * (x : ℂ) +
      ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ) = (jointLo a b s t : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hcx]
  have hy' : ((jointScale x y a b s t : ℝ) : ℂ) * (y : ℂ) +
      ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ) = (jointHi a b s t : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hcy]
  have hm := (ConformalImage.isMapOut_mapOut hh).1
  have hpc : Continuous fun z : ℂ => ((jointScale x y a b s t : ℝ) : ℂ) * z +
      ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ) :=
    (continuous_const.mul continuous_id).add continuous_const
  refine ⟨j2, j3.injOn, j4,
    fun z hz => ⟨(j3.mapsTo hz).1, fun h => (j3.mapsTo hz).2 (fillH_mono ia h)⟩,
    fun z hz => ⟨(j3.mapsTo hz).1, fun h => (j3.mapsTo hz).2 (fillH_mono ib h)⟩, ?_, ?_⟩
  · refine ⟨fun z => ψ (((jointScale x y a b s t : ℝ) : ℂ) * z +
      ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ)), ?_,
      fun z hz => (hf z hz).symm, ?_, ?_⟩
    · refine p1.comp hpc.continuousOn fun z hz => ?_
      change 0 ≤ (((jointScale x y a b s t : ℝ) : ℂ) * z +
        ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ)).im
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_nonneg hc.le hz
    · change ψ (((jointScale x y a b s t : ℝ) : ℂ) * (x : ℂ) +
        ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ)) = a.η s
      rw [hx']
      exact p4
    · change ψ (((jointScale x y a b s t : ℝ) : ℂ) * (y : ℂ) +
        ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ)) = b.η t
      rw [hy']
      exact p5
  · intro u' L hL hLc
    refine escape_hull hK (g := fun z => (ConformalImage.mapOut (fillH (jointSet a b s t)) z -
      ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ)) /
        ((jointScale x y a b s t : ℝ) : ℂ)) j3.mapsTo
      ((hm.1.continuousOn.sub continuousOn_const).div_const _) ?_ ?_ u' hL hLc
    · intro z hz
      change 0 < ((ConformalImage.mapOut (fillH (jointSet a b s t)) z -
        ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ)) /
          ((jointScale x y a b s t : ℝ) : ℂ)).im
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact div_pos (hm.2.mapsTo hz) hc
    · intro z hz
      have h1 := j1 z hz
      change (ConformalImage.mapOut (fillH (jointSet a b s t))
        (jointMap (jointSet a b s t) (jointScale x y a b s t)
          (jointLo a b s t - jointScale x y a b s t * x) z) -
            ((jointLo a b s t - jointScale x y a b s t * x : ℝ) : ℂ)) /
              ((jointScale x y a b s t : ℝ) : ℂ) = z
      rw [h1, add_sub_cancel_right, mul_div_cancel_left₀ _ hc0]

end IGBlueprint.Lib.N27_4
