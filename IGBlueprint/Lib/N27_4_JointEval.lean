import IGBlueprint.Lib.N27_4_JointMap
import IGBlueprint.Lib.N27_4WindowChartMeas
import IGBlueprint.Lib.N27_4_HistRead

/-! The joint chart is observable at every point (Node 27.4, card 148). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem measurable_joint_chart {Ω : Type} [MeasurableSpace Ω] {K : Ω → Set ℂ}
    (hd : Restart.IsDyadicHitMeasurable K) (hc : ∀ x, IsCompact (K x))
    (hp : ∀ x, IsPreconnected (K x ∪ Restart.lowerHalf))
    {c d : Ω → ℝ} (hm : Measurable c) (hn : Measurable d) (hpos : ∀ x, 0 < c x) :
    (∀ z ∈ H, Measurable fun x => jointMap (K x) (c x) (d x) z) ∧
    (∀ z ∈ H, Measurable fun x => jointArg (K x) (c x) (d x) z) := by
  obtain ⟨F, f1, f2, -⟩ := measurable_mapOut_inv_of_dyadic hd hc hp
  have hh : ∀ x, IsHPHull (fillH (K x)) := fun x => Restart.isHPHull_fillH_of_compact (hc x) (hp x)
  have hb := fun x => (ConformalImage.isMapOut_mapOut (hh x)).1
  have e1 : ∀ x, EqOn (F x)
      (Function.invFunOn (ConformalImage.mapOut (fillH (K x))) (H \ fillH (K x))) H :=
    fun x w hw => by
      refine (hb x).2.injOn (f2 x w hw).1 ((hb x).2.surjOn.mapsTo_invFunOn hw) ?_
      rw [(f2 x w hw).2]
      exact ((hb x).2.surjOn.rightInvOn_invFunOn hw).symm
  have ci : ∀ x, ContinuousOn
      (Function.invFunOn (ConformalImage.mapOut (fillH (K x))) (H \ fillH (K x))) H :=
    fun x => (isConformalBijection_invFunOn (hh x).isOpen (hb x)).1.continuousOn
  have ha : ∀ x, ∀ z ∈ H, (c x : ℂ) * z + (d x : ℂ) ∈ H := fun x z hz => by
    change 0 < ((c x : ℂ) * z + (d x : ℂ)).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_pos (hpos x) hz
  have ma : ∀ z : ℂ, Measurable fun x => (c x : ℂ) * z + (d x : ℂ) := fun z =>
    ((Complex.measurable_ofReal.comp hm).mul_const z).add (Complex.measurable_ofReal.comp hn)
  have m1 : ∀ z ∈ H, Measurable fun x => jointMap (K x) (c x) (d x) z := fun z hz => by
    have h1 := (measurable_gridLim (F := F) fun w => (measurable_pi_apply w).comp f1).comp
      (measurable_id.prodMk (ma z))
    have e : (fun x => jointMap (K x) (c x) (d x) z) =
        fun x => gridLim (F x) ((c x : ℂ) * z + (d x : ℂ)) :=
      funext fun x => (gridLim_eqOn N1_1.isOpen_H (e1 x) (ci x) (ha x z hz)).symm
    rw [e]
    exact h1
  refine ⟨m1, fun z hz => ?_⟩
  have h1 := (measurable_gridLim (F := fun x ζ => ({x | ζ ∈ H \ fillH (K x)}.indicator
    (fun x => Restart.canonDerivLog (fillH (K x)) ζ)) x)
    (fun ζ => Restart.measurable_indicator_canonDerivLog hd hc hp ζ)).comp
      (measurable_id.prodMk (m1 z hz))
  have e : (fun x => jointArg (K x) (c x) (d x) z) = fun x =>
      -(gridLim (fun ζ => ({x | ζ ∈ H \ fillH (K x)}.indicator
        (fun x => Restart.canonDerivLog (fillH (K x)) ζ)) x)
          (jointMap (K x) (c x) (d x) z)).im := funext fun x => by
    have h2 : jointMap (K x) (c x) (d x) z ∈ H \ fillH (K x) :=
      (hb x).2.surjOn.mapsTo_invFunOn (ha x z hz)
    have h3 := gridLim_eqOn (hh x).isOpen
      (F := fun ζ => ({x | ζ ∈ H \ fillH (K x)}.indicator
        (fun x => Restart.canonDerivLog (fillH (K x)) ζ)) x)
      (g := Restart.canonDerivLog (fillH (K x)))
      (fun ζ hζ => indicator_of_mem (show x ∈ {x | ζ ∈ H \ fillH (K x)} from hζ) _)
      (Restart.isCanonicalDerivLog_canonDerivLog (hh x)).1.1.continuousOn h2
    exact (congrArg (fun q : ℂ => -q.im) h3).symm
  rw [e]
  exact (Complex.measurable_im.comp h1).neg

end IGBlueprint.Lib.N27_4
