import IGBlueprint.Lib.N42_1FinFine
import IGBlueprint.Lib.N42_1FinCutGeo
import IGBlueprint.Lib.N10_1Cut

/-!
# Connected sets off a stopped line which stay outside its hull

For a regular stage, the complement of the hull at a time `t` up to the lifetime is the unbounded
component of the complement of the line. So a connected set off the line up to `t` which has one
point in the closure of the complement of the hull lies wholly outside the hull. Points of the
later line are such points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin InteractingSLE QuantumZipper

variable {w : Word} {a : Stage} {t : ℝ≥0}

/-- The hull is the filling of the line at every time up to the lifetime, also at the lifetime. -/
theorem hull_fill (h : Reg w a) (hl : 0 < a.life) (htl : (t : ℝ≥0∞) ≤ a.life) :
    IsFilling (fwdHull a.toDrive.realDriver t) (a.η '' Icc 0 t) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with h0 | h0
  · exact h.gen.1.2.2 t (by rw [← h0]; exact_mod_cast hl)
  · obtain ⟨b, hb, hbW, hbη, -⟩ := h.exists_fine h0 htl
    have h1 := hb.good.1.1.2.2 t (by rw [hb.good.2.1]; exact ENNReal.coe_lt_top)
    have h2 : b.η '' Icc 0 t = a.η '' Icc 0 t := image_congr fun u hu => hbη u hu.2
    rw [h2, hbW] at h1
    exact h1

theorem off_hull_off_line (h : Reg w a) (hl : 0 < a.life) (htl : (t : ℝ≥0∞) ≤ a.life) :
    H \ fwdHull a.toDrive.realDriver t ⊆ H \ a.η '' Icc 0 t := by
  obtain ⟨⟨z₀, -, hcomp⟩, -⟩ := hull_fill h hl htl
  have h1 : connectedComponentIn (QuantumZipper.H \ a.η '' Icc 0 t) z₀ =
      QuantumZipper.H \ fwdHull a.toDrive.realDriver t := hcomp
  change QuantumZipper.H \ fwdHull a.toDrive.realDriver t ⊆ QuantumZipper.H \ a.η '' Icc 0 t
  rw [← h1]
  exact connectedComponentIn_subset _ _

/-- A preconnected set off the line with a point in the closure of the complement of the hull. -/
theorem sub_off_hull (h : Reg w a) (hl : 0 < a.life) (htl : (t : ℝ≥0∞) ≤ a.life) {C : Set ℂ}
    (hC : IsPreconnected C) (hCo : C ⊆ H \ a.η '' Icc 0 t) {z : ℂ} (hz : z ∈ C)
    (hzc : z ∈ closure (H \ fwdHull a.toDrive.realDriver t)) :
    C ⊆ H \ fwdHull a.toDrive.realDriver t := by
  obtain ⟨⟨z₀, -, hcomp⟩, -⟩ := hull_fill h hl htl
  have hcomp' : connectedComponentIn (QuantumZipper.H \ a.η '' Icc 0 t) z₀ =
      QuantumZipper.H \ fwdHull a.toDrive.realDriver t := hcomp
  have hcl : IsClosed (a.η '' Icc 0 t) := (isCompact_Icc.image_of_continuousOn
    (h.gen.1.2.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans htl)).isClosed
  have ho : IsOpen (QuantumZipper.H \ a.η '' Icc 0 t) := QuantumZipper.isOpen_H.sdiff hcl
  have hCo' : C ⊆ QuantumZipper.H \ a.η '' Icc 0 t := hCo
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho z (hCo' hz)
  have hzc' : z ∈ closure (QuantumZipper.H \ fwdHull a.toDrive.realDriver t) := hzc
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 hzc' ε hε
  rw [← hcomp'] at hy
  have hyb : y ∈ ball z ε := by rw [mem_ball, dist_comm]; exact hyd
  have h1 : z ∈ connectedComponentIn (QuantumZipper.H \ a.η '' Icc 0 t) z₀ := by
    rw [connectedComponentIn_eq hy]
    exact (convex_ball _ ε).isPreconnected.subset_connectedComponentIn hyb hball (mem_ball_self hε)
  change C ⊆ QuantumZipper.H \ fwdHull a.toDrive.realDriver t
  rw [← hcomp', connectedComponentIn_eq h1]
  exact hC.subset_connectedComponentIn hz hCo'

/-- A later point of the line is in the closure of the complement of the hull. -/
theorem later_mem_closure (h : Reg w a) {s : ℝ≥0} (hts : t ≤ s) (hs : (s : ℝ≥0∞) < a.life) :
    a.η s ∈ closure (H \ fwdHull a.toDrive.realDriver t) := by
  have h1 := Lib.N10_1.tip_mem_closure h.gen h.fr.1 h.zero hs
  refine closure_mono ?_ h1
  exact sdiff_subset_sdiff_right ((fwdHull_mono (W := a.toDrive.realDriver)).1
    (NNReal.coe_le_coe.2 hts))

end IGBlueprint.PrintedIV.Segment
