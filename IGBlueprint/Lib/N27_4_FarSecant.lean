import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N6_4FieldMob
import IGBlueprint.Lib.N27_4_FarBranch

/-!
# Node 27.4: the secants of a chord to its future are the bearings from the tip

For a chord that later leaves a large ball, the continuous argument of the secant from the time `s` to a
later time is the bearing from the tip at `s`, normalized at infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem tail_bearing {s t : ℝ} {D : Set ℂ} {R : ℝ}
    {v : ℝ → ℂ} {A : ℝ → ℝ → ℝ} {a : ℂ → ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ioo s 1)
    (hv : ContinuousOn v (Ico 0 1)) (hv0 : v 0 = 0)
    (hA : liftedSecants (Ico 0 1) v A)
    (hroot : ∀ u ∈ Ioo (0 : ℝ) 1, A 0 u = (v u).arg)
    (hD : MapsTo v (Ioo s 1) D)
    (hc : ContinuousOn a D) (ha : ∀ z ∈ D, ArgOf (a z) (z - v s))
    (hfar : ∀ z ∈ H, R < ‖z‖ → a z = farBearing (v s) z)
    (hw : ∃ u ∈ Ioo s 1, v u ∈ H ∧ R < ‖v u‖ ∧
       ∀ r ∈ Icc 0 s, 2 * ‖v r‖ < ‖v u‖) :
    A s t = a (v t) := by
  obtain ⟨u, hu, huH, huR, hr⟩ := hw
  have hu01 : u ∈ Ico (0 : ℝ) 1 := ⟨hs.1.trans hu.1.le, hu.2⟩
  have hsec : ∀ r ∈ Icc 0 s, (r, u) ∈ secantDomain (Ico (0 : ℝ) 1) := fun r h =>
    ⟨⟨h.1, h.2.trans_lt hs.2⟩, hu01, h.2.trans_lt hu.1⟩
  have hsub : Icc 0 s ⊆ Ico (0 : ℝ) 1 := fun r h => ⟨h.1, h.2.trans_lt hs.2⟩
  have c1 : ContinuousOn (fun r => A r u) (Icc 0 s) :=
    hA.1.comp (f := fun r : ℝ => (r, u)) (continuousOn_id.prodMk continuousOn_const) hsec
  have c2 : ContinuousOn (fun r => farBearing (v r) (v u)) (Icc 0 s) := by
    intro r h
    have h1 : ContinuousWithinAt (fun r => 1 - v r / v u) (Icc 0 s) r :=
      continuousWithinAt_const.sub (((hv.mono hsub) r h).div_const _)
    have h2 : ContinuousWithinAt (fun r => (1 - v r / v u).arg) (Icc 0 s) r :=
      ContinuousAt.comp_continuousWithinAt (f := fun r => 1 - v r / v u) (g := Complex.arg)
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
          (Or.inl (N27_4LandingAngle.abs_arg_le_half (far_ratio (hr r h))).1))) h1
    exact continuousWithinAt_const.add h2
  have h0 : A 0 u = farBearing (v 0) (v u) := by
    unfold farBearing
    rw [hroot u ⟨hs.1.trans_lt hu.1, hu.2⟩, hv0, zero_div, sub_zero, Complex.arg_one, add_zero]
  have e1 := N5_3LiftBase.arg_lifts_eqOn isPreconnected_Icc (f := fun r => v u - v r) c1 c2
    (fun r h => hA.2 (r, u) (hsec r h)) (fun r h => argOf_farBearing (hr r h))
    (left_mem_Icc.2 hs.1) h0 (right_mem_Icc.2 hs.1)
  have hsec' : ∀ r ∈ Ioo s 1, (s, r) ∈ secantDomain (Ico (0 : ℝ) 1) := fun r h =>
    ⟨hs, ⟨hs.1.trans h.1.le, h.2⟩, h.1⟩
  have c3 : ContinuousOn (fun r => A s r) (Ioo s 1) :=
    hA.1.comp (f := fun r : ℝ => (s, r)) (continuousOn_const.prodMk continuousOn_id) hsec'
  have c4 : ContinuousOn (fun r => a (v r)) (Ioo s 1) :=
    hc.comp (hv.mono fun r h => ⟨hs.1.trans h.1.le, h.2⟩) hD
  exact N5_3LiftBase.arg_lifts_eqOn isPreconnected_Ioo (f := fun r => v r - v s) c3 c4
    (fun r h => hA.2 (s, r) (hsec' r h)) (fun r h => ha (v r) (hD h)) hu
    (e1.trans (hfar (v u) huH huR).symm) ht

end IGBlueprint.Lib.N27_4
