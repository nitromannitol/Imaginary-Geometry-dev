import IGBlueprint.Lib.N25_6FinFill
import IGBlueprint.Lib.N25_6FinPotB
import IGBlueprint.Lib.N24_1FinPath

/-!
# Node 25.6, general openings: the potential of the interior pole

`Rg.poleHyp` checks the hypotheses of the potential identity `PoleHyp'.greenPot_eq` for the chordal
driver of a general opening.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N25_6Fin.Tube

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.SW
open QuantumZipper (fwdMap fwdHull H Hbar)

/-- The initial chart position of a mark in the clamped chart. -/
theorem Vh_zero_eq (o : Tub) {r : Radial} (h : Rg o r) (g : Ge o)
    (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) {q μ : ℝ} {B : Angle} (hs : r.solves q μ o.a B)
    (i : o.a.Idx) :
    ChartPath.Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) 0 = o.location i := by
  rw [location_eq o.toOpening g.z_pos hm, ChartPath.Vh, bb_zero h g hs]
  have h1 := Ao_zero g h.cont h.zero
  have h2 := Co_zero g h.cont h.zero
  rw [Ao] at h1
  rw [Co] at h2
  rw [h1, h2]

namespace Rg

variable {o : Tub} {r : Radial} (h : Rg o r) (g : Ge o)
include h g

theorem hull_K : fwdHull (Do o r) (eo o r) ⊆ o.K := (h.clear g le_rfl).2.2.2

theorem hull_mono {u v : ℝ} (huv : u ≤ v) : fwdHull (Do o r) u ⊆ fwdHull (Do o r) v := by
  intro z hz
  by_contra hc
  exact (Ito.mem_diff_fwdHull_of_le ⟨hz.1, hc⟩ huv).2 hz

theorem hull_K' {u : ℝ} (hu : u ≤ eo o r) : fwdHull (Do o r) u ⊆ o.K :=
  (h.hull_mono g hu).trans (h.hull_K g)

theorem pole_mem {u : ℝ} (hu : u ≤ eo o r) : o.z ∈ H \ fwdHull (Do o r) u :=
  ⟨g.z_pos, fun hc => g.z_K (h.hull_K' g hu hc)⟩

theorem mapOut {u : ℝ} (hu : 0 ≤ u) : IsMapOut (fwdHull (Do o r) u) (unc (Do o r) u) :=
  isMapOut_fwdMap (Do_cont h g) (Do_zero h g) hu

theorem isHull {u : ℝ} (hu : 0 ≤ u) : IsHPHull (fwdHull (Do o r) u) :=
  isHPHull_fwdHull (Do_cont h g) hu

/-- The hypotheses of the potential identity hold up to the exit. -/
theorem poleHyp (α b : ℝ) : PoleHyp' (Do o r) (eo o r) (ηo o r) o.z α b (o.F α b) o.N where
  cont := Do_cont h g
  zero := Do_zero h g
  t_pos := h.eo_pos g
  trace_cont := h.ηo_cont g
  fill := fun s hs => by
    have hS := h.So_mem g ⟨hs.1.le, hs.2⟩
    have := h.fill_eq g (t := (So o r s).toNNReal) (Real.toNNReal_le_iff_le_coe.2 hS.2)
    rwa [Real.coe_toNNReal _ hS.1, h.u_So g ⟨hs.1.le, hs.2⟩] at this
  pole := h.pole_mem g le_rfl
  open_N := g.N_open
  zero_N := g.zero_N
  pole_N := g.z_N
  hull_N := (closure_minimal (h.hull_K g) g.K_compact.isClosed).trans g.K_N
  f_eq := fun z hz hzH => g.F_eq α b z hz hzH
  dens_N := g.dens_N α b

end Rg

end IGBlueprint.Lib.N25_6Fin.Tube
