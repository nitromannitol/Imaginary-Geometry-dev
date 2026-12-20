import IGBlueprint.Lib.N3_2ActualLeftCover
import IGBlueprint.Lib.N3_2PasteOfCover
import IGBlueprint.Lib.N5_3PassivePolarity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B N5_3

/-- The complete ordered adjacent pair has actual left-paste geometry,
including all real contacts and the possibly infinite family of pockets. -/
theorem actual_left_pasted {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hL0 : L 0=0) (hR0 : R 0=0)
    (hOrd : range L⊆closedLeftSide R ∧ range R⊆closedRightSide L)
    (hav : Disjoint (completedTrace L ⊤).realTrace Side.right.ray)
    (hm : SideThin .left (completedTrace L ⊤)) :
    Pasted (completedTrace R ⊤) (completedTrace L ⊤) .left := by
  let c := completedTrace R ⊤
  let y := completedTrace L ⊤
  have hc : c.Simple ∧ halfChord c := by
    dsimp [c]
    rw [completedTrace_eq_properChord hR]
    exact ⟨N15_1.chordOf_simple hR,N15_1.chordOf_halfChord hR hR0⟩
  have hy : y.Simple ∧ halfChord y := by
    dsimp [y]
    rw [completedTrace_eq_properChord hL]
    exact ⟨N15_1.chordOf_simple hL,N15_1.chordOf_halfChord hL hL0⟩
  have hcF : c.finiteTrace=range R := by
    dsimp [c]
    rw [completedTrace_eq_properChord hR,N15_1.chordOf_finiteTrace]
  have hyF : y.finiteTrace=range L := by
    dsimp [y]
    rw [completedTrace_eq_properChord hL,N15_1.chordOf_finiteTrace]
  have hC : shoreContactTrace .left c⊆y.trace := by
    rintro z ⟨hz,hshore⟩
    rcases shore_cases hshore with rfl|⟨x,hx,rfl⟩
    · rw [←hy.2.2.1]
      exact N9_8.run_mem_trace y 1
    have hx' : x≤0 := by simpa [Side.sign] using hx
    rcases hx'.eq_or_lt with rfl|hx'
    · change pt (0:ℂ)∈y.trace
      rw [←hy.2.1]
      exact N9_8.run_mem_trace y 0
    have hxR : (x:ℂ)∈range R := hcF ▸ (show (x:ℂ)∈c.finiteTrace from hz)
    have hxL := left_contains_real_contacts hL hL0 hOrd.2 x (by simpa [Side.ray,Side.sign] using hx') hxR
    exact (show (x:ℂ)∈y.finiteTrace from hyF.symm ▸ hxL)
  exact pasted_of_side_cover hc hy hm hC (actual_left_pocket_cover hL hR hL0 hR0 hOrd.1 hav)

end IGBlueprint.Lib.N3_2
