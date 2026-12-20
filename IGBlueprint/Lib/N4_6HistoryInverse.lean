import IGBlueprint.Lib.N4_6HistoryRead
import IGBlueprint.Lib.N4_6InverseTime

/-! Joint Borel evaluation of the inverse Loewner map read from the recorded
history, with a total zero default away from the upper half-plane. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_6HistoryInverse

open IGBlueprint InteractingSLE InteractingSLE.LocalExt
open QuantumZipper (fwdMapInv)

/-- The inverse chart read at the recorded stop, with zero default outside its
open half-plane of definition. -/
def histInv {nL nR : ℕ} (y : DrivingHist nL nR) (z : ℂ) : ℂ :=
  if z ∈ QuantumZipper.H then (histChart y).2.1 z else 0

/-- At a fixed interior point, the inverse Loewner map at the recorded time
is measurable in the stopped history. -/
theorem measurable_histInv_flow {nL nR : ℕ} {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    Measurable (fun y : DrivingHist nL nR => fwdMapInv (Ito.rpath (histDrv y)) (histTime y) z) :=
  measurable_inv_at_time (W := histDrv) (T := histTime) (fun s => measurable_histDrv_apply s)
    (fun y => continuous_histDrv y) (fun y => histDrv_zero y) measurable_histTime hz

/-- Evaluation of the recorded inverse chart is measurable on the open
half-plane. -/
theorem measurable_histInv_interior {nL nR : ℕ} {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    Measurable fun y : DrivingHist nL nR => (histChart y).2.1 z := by
  change Measurable (fun y : DrivingHist nL nR => fwdMapInv (Ito.rpath (histDrv y)) (histTime y) z)
  exact measurable_histInv_flow hz

/-- The total interior inverse evaluation is jointly Borel. -/
theorem measurable_histInv {nL nR : ℕ} : Measurable fun p : DrivingHist nL nR × ℂ => histInv p.1 p.2 := by
  let Ω := DrivingHist nL nR
  have hc (y : Ω) : Continuous fun z : QuantumZipper.H => (histChart y).2.1 z :=
    continuousOn_iff_continuous_restrict.1 (isConformal_histChart y).1.continuousOn
  have hm (z : QuantumZipper.H) : Measurable fun y : Ω => (histChart y).2.1 z := measurable_histInv_interior z.2
  have h := measurable_uncurry_of_continuous_of_measurable hc hm
  let D : Set (Ω × ℂ) := {p | p.2 ∈ QuantumZipper.H}
  have hD : MeasurableSet D := measurable_snd QuantumZipper.isOpen_H.measurableSet
  let f : D → QuantumZipper.H × Ω := fun p => (⟨p.1.2,p.2⟩,p.1.1)
  have hfm : Measurable f := ((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk
    (measurable_fst.comp measurable_subtype_coe)
  have hm' := Measurable.dite (h.comp hfm) (measurable_const (a := (0 : ℂ))) hD
  convert hm' using 1
  funext p
  by_cases hp : p.2 ∈ QuantumZipper.H <;> simp [histInv,D,f,hp]

end IGBlueprint.Lib.N4_6HistoryInverse
