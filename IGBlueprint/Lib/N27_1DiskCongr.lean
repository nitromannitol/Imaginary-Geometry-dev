import IGBlueprint.Lib.N21_2LaterPast
import IGBlueprint.Lib.N20_1T

/-! Node 27.1 (board draft, igc-c2): **the radial chain at time `t` reads only the driver on
`[0, t]`.**

* `radialDomain_congr`, `radialMap_congr`, `radialInv_congr`: Lib `N21_1Pair.diskSol_congr_driver`
  passed to the frozen radial objects, as inside Lib `N21_2.radialTip_congr_prefix`;
* `radialTip_congr`: the tip at any `u ≤ t`;
* `diskGenerated_congr`: `diskGenerated W t` depends only on `W` on `Iic t`;
* `tipM_congr`: Lib's measurable tip `N20_1T.tipM t` of a continuous driver that agrees on `Iic t` with
  a driver generated at `t` is that driver's radial tip. Read through `tipM`, the tip of a frozen
  driver is therefore measurable, and correct up to the freezing time, with no regularity of the
  frozen chain beyond it. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace DiskCongr

variable {W W' : Angle} {t : ℝ≥0}

theorem diskSol_congr (h : EqOn W W' (Iic t)) (z : ℂ) : DiskSol W t z = DiskSol W' t z :=
  funext fun _ => propext (N21_1Pair.diskSol_congr_driver h)

theorem radialDomain_congr (h : EqOn W W' (Iic t)) : radialDomain W t = radialDomain W' t := by
  ext z
  simp only [radialDomain, mem_setOf_eq, diskSol_congr h]

theorem radialMap_congr (h : EqOn W W' (Iic t)) : radialMap W t = radialMap W' t := by
  funext z
  simp only [radialMap, diskSol_congr h]

theorem radialInv_congr (h : EqOn W W' (Iic t)) : radialInv W t = radialInv W' t := by
  unfold radialInv
  rw [radialDomain_congr h, radialMap_congr h]

theorem radialTip_congr (h : EqOn W W' (Iic t)) {u : ℝ≥0} (hu : u ≤ t) :
    radialTip W u = radialTip W' u :=
  N21_2.radialTip_congr_prefix (r := ⟨W, fun _ => W, ⊤⟩) (R := ⟨W', fun _ => W', ⊤⟩)
    (h.mono (Iic_subset_Iic.2 hu))

/-- **`diskGenerated` reads only the driver on `[0, t]`.** -/
theorem diskGenerated_congr (h : EqOn W W' (Iic t)) (hg : diskGenerated W t) :
    diskGenerated W' t := by
  have himg : radialTip W '' Icc 0 t = radialTip W' '' Icc 0 t :=
    image_congr fun u hu => radialTip_congr h hu.2
  simp only [diskGenerated] at hg ⊢
  rw [← radialInv_congr h, ← radialMap_congr h, ← radialDomain_congr h, ← himg]
  exact hg

/-- **The measurable tip of an agreeing continuous driver.** -/
theorem tipM_congr (hc : Continuous W') (h : EqOn W W' (Iic t)) (hg : diskGenerated W t) :
    N20_1T.tipM t W' = radialTip W t := by
  rw [N20_1T.tipM_eq hc (diskGenerated_congr h hg)]
  exact (radialTip_congr h le_rfl).symm

end DiskCongr

end IGBlueprint.Lib.N27_1
