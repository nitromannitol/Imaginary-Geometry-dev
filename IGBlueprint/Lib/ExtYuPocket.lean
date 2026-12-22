import IGBlueprint.Lib.N4_5PointMean
import InteractingSLE.Foundations.Complex.DerivLog

/-!
# The logarithm of the derivative of a pocket chart

`pocketLog p` is a holomorphic logarithm of the derivative of the calibrated chart of a pocket with imaginary part
`p.arg`; the mean of the field read in a pocket is harmonic.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex
open QuantumZipper (H)

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE IGBlueprint.Lib.N4_5J

/-- The logarithm of the derivative of the chart of a pocket. -/
def pocketLog (p : Pocket) (z : ℂ) : ℂ := (Real.log ‖deriv (localCoord p.chart) z‖ : ℂ) + p.arg z * I

theorem pocketLog_im (p : Pocket) (z : ℂ) : (pocketLog p z).im = p.arg z := by
  simp [pocketLog]

theorem isDerivLog_pocket {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    IsDerivLog (localCoord p.chart) (pocketLog p) H := by
  obtain ⟨hd, -, -, -, harg⟩ := pocket_facts hp
  have hlift : Lift H (localCoord p.chart) p.arg := hp.2.2.2.2.2.2.2.2.2.1
  have hd' : DifferentiableOn ℂ (deriv (localCoord p.chart)) H := hd.deriv QuantumZipper.isOpen_H
  have hexp : ∀ z ∈ H, exp (pocketLog p z) = deriv (localCoord p.chart) z := fun z hz => by
    obtain ⟨hne, he⟩ := hlift.2 z hz
    rw [pocketLog, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 hne)]
    exact he.symm
  refine ⟨differentiableOn_of_continuousOn_of_exp_eq QuantumZipper.isOpen_H ?_ hd' hexp, hexp⟩
  refine ContinuousOn.add ?_ ((continuous_ofReal.comp_continuousOn harg).mul continuousOn_const)
  refine continuous_ofReal.comp_continuousOn (ContinuousOn.log hd'.continuousOn.norm fun z hz => ?_)
  exact (norm_pos_iff.2 (hlift.2 z hz).1).ne'

theorem harmonic_arg {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    InnerProductSpace.HarmonicOnNhd p.arg H := fun z hz => by
  have h1 := ((isDerivLog_pocket hp).1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz)).harmonicAt_im
  simpa only [pocketLog_im] using h1

theorem harmonic_pointMean {p : Pocket} {c : Curve} (hp : p.ofChord c) {k : ℝ} {w : Word} {m : ℂ → ℝ}
    (hm : PointMean k w p m) : InnerProductSpace.HarmonicOnNhd m (points p.dom) := by
  obtain ⟨u, hu, hmean⟩ := hm
  have hc := pc_conformal hp
  have hg : InnerProductSpace.HarmonicOnNhd (fun z => u z + chi k * p.arg z) H := fun z hz =>
    (hu.1 z hz).add ((harmonic_arg hp z hz).const_smul (c := chi k))
  have hdom : ((pc p).dom : Set ℂ) = points p.dom := coe_pc_dom hp
  rw [← hdom]
  have h1 := LQGMetric.harmonicOnNhd_comp_holo (f := (pc p).1) QuantumZipper.isOpen_H (pc p).dom.isOpen hg
    hc.differentiableOn_fwd fun z hz => hc.fwd_mem hz
  refine fun z hz => (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (h1 z hz)
  refine Filter.eventually_of_mem ((pc p).dom.isOpen.mem_nhds hz) fun z hz => ?_
  have e := hmean _ (hc.fwd_mem hz)
  change m ((pc p).2.1 ((pc p).1 z)) = _ at e
  rw [hc.inv_fwd hz] at e
  exact e.symm

end IGBlueprint.Lib.ExtYu
