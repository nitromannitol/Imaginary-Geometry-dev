import IGBlueprint.Lib.N79_1CmnShiCol

/-!
# Node 79.1: `PullStep`

The recharted disk field near the circle is the field at the inner edge of the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnShi

open N79_1Cmn N79_1CmnInn

/-- On the window the disk point is the inner chart. -/
theorem point_chart {I : AnnularCut} (hI : I.marked) {z : ℂ} (hz : z ∈ points I.window) : diskPoint I z = N79_1Cmn.inChart I z := by
  rw [← (phys_props hI).2.2] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨-, j, hj⟩ := strip_phys hI hw
  unfold diskPoint
  rw [hj, stub_turn, in_phys hI hw]

/-- The inverse radial map is a chart of the disk into itself. -/
theorem inv_disk {W : Angle} {t : ℝ≥0} (hA : N23_1Fin.AllGen W) :
    DifferentiableOn ℂ (radialInv W t) D ∧ InjOn (radialInv W t) D ∧ MapsTo (radialInv W t) D D := by
  have hg := hA.gen0 t
  refine ⟨hg.2.1, hg.2.2.1.injOn, fun z hz => ?_⟩
  have h3 := hg.2.2.1.mapsTo hz
  rw [hg.2.2.2.2.2] at h3
  exact (connectedComponentIn_subset _ _ h3).1

/-- The turning of the inverse radial map is continuous. -/
theorem turn_cont (p : PairParameters) (a : CircleWord) {r : Radial} (t : ℝ≥0) (hA : N23_1Fin.AllGen r.W) :
    ContinuousOn (turnTerm p a r t) D := by
  have h1 := (logRatio_radialInv (RadSew.contW hA.cont t)).1.continuousOn
  have h2 := (N21_1Pair.radialInv_logDeriv_spec (RadSew.contW hA.cont t)).1.continuousOn
  exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))

/-- **`PullStep`.** -/
theorem pullStep : PullStep := by
  intro p I x hp hI hs hx
  filter_upwards [ref_good hp hI hs] with r hr J hJr φ h c hc hh hsee
  obtain ⟨h0, hA, -⟩ := hr
  have hJ : J.marked := by obtain ⟨A, -, -, -, -, -, hgr, -⟩ := hJr; exact hgr.2.1
  have hmx : mid I x ∈ Ioo x I.modulus := by unfold mid; exact ⟨by linarith [hx.2], by linarith [hx.2]⟩
  have hm : mid I x ∈ Ioo 0 I.modulus := ⟨hx.1.trans hmx.1, hmx.2⟩
  obtain ⟨hsub, hrel⟩ := chart_rel hI h0 hJr
  obtain ⟨f1, f2, f3, f4⟩ := ref_chart p I hp hI hs (tipRead hI) (mid I x) hm
  obtain ⟨g1, g2, g3⟩ := inv_disk (t := lag I J) hA
  have hcc : ContinuousOn c D := fun z hz => (hc z hz).1.continuousAt.continuousWithinAt
  have hsee' : Sees (pullAdd dWin (r.inv (lag I J)) (turnTerm p (refWord p I) r (lag I J)) φ) dWin id c := by
    have e : fieldAt p (refWord p I) r (lag I J) φ = pullAdd dWin (r.inv (lag I J)) (turnTerm p (refWord p I) r (lag I J)) φ := by
      unfold fieldAt Radial.rechart
      congr 1
      funext z
      unfold turnTerm
      ring
    rwa [e] at hsee
  exact sees_transfer (collar_equivalent p I hp hI hs (tipRead hI) (mid I x) hm).2.1 hsub (chart_in hJ) f1 f2 f3 f4 g1 g2 g3
    (turn_cont p _ _ hA) hcc (fun z hz _ => (point_chart hI (hsub hz)).trans (hrel z hz).2)
    (collar_near hI h0 hJr hmx.1 hmx.2 hm.1) hh hsee'

end IGBlueprint.Lib.N79_1CmnShi
