import IGBlueprint.Lib.N11_3FinCls
import IGBlueprint.Lib.N11_1RepAsmC
import IGBlueprint.Lib.N11_1FinStaCap
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N11_1FinOne
import IGBlueprint.Lib.N11_1FinStp
import IGBlueprint.Lib.N11_1FinFin
import IGBlueprint.Lib.N11_1FinCap
import IGBlueprint.Lib.N11_1RepConv
import IGBlueprint.Lib.N11_1RepRead
import IGBlueprint.Lib.N11_1RepNear

/-! # Node 11.3: matching banks near the gates give close initial laws in the gates, the end

`cls`: the version of `N11_1Rep.near` for the empty record. It needs only `ChordData.agrees`, not the lift on the whole
window. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric Function InnerProductSpace
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono cells mem_cells cells_mono Gated exists_local)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinCyc
open IGBlueprint.Lib.N11_1FinDec (Van)

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1Rep IGBlueprint.Lib.N11_1RepNear

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ}

/-- The marks as a finite set. -/
def bd (w : Word) : Finset ℝ := (N4_1.marks_finite w).toFinset

theorem mem_bd {w : Word} {x : ℝ} : x ∈ bd w ↔ x ∈ w.marks := (N4_1.marks_finite w).mem_toFinset

theorem heights_of (h : P.valid N B δ) (h' : P'.valid N B δ) {x y : ℝ} (hx : x ∉ P.d.w.marks) (hy : y ∉ P'.d.w.marks)
    (hs : P.d.sameReading P'.d (realPt x) (realPt y)) :
    Sg x y ∧ P.d.w.heights k x = P'.d.w.heights k y := by
  rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨t, x', hx', y', hy', e1, e2, e3⟩
  · exact absurd hs (OnePoint.coe_ne_infty _)
  · have h0 : x = 0 := realPt_inj (hs.trans (by simp [realPt]))
    exact absurd (h0 ▸ mem_insert _ _) hx
  · rw [realPt_inj e1, realPt_inj e2]
    refine ⟨Sg.of_ray hx' hy', ?_⟩
    rw [N42_1Fin.heights_cum h.1.1.1 hx' (by rwa [← realPt_inj e1]),
      N42_1Fin.heights_cum h'.1.1.1 hy' (by rwa [← realPt_inj e2]), e3]

end IGBlueprint.Lib.N11_3Fin
