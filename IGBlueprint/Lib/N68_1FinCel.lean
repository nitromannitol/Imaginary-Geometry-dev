import IGBlueprint.Lib.N68_1FinEvD
import IGBlueprint.Lib.N68_1FinFil
import IGBlueprint.Lib.N68_1FinUnq
import IGBlueprint.Lib.N64_2Fin

/-!
# Node 68.1: the clauses of the cell hold almost surely

`pick_red`: the reduction of 64.2 for the chosen chart. `pick_cel`: the clauses for this chart. `cel_ae`: for each chart with the data of the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_2Fin (Picks wordAt)

variable {K : ℝ} {w : Word} {e : Sph} {u : ℂ} {D₀ : HField → RoundCell}

/-- **The reduction for the chosen chart** (as in 64.2). -/
theorem pick_red (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (he0 : e ≠ pt 0) (hu : u ∈ H) (hP : Picks K w e u D₀) :
    ∀ᵐ g ∂w.field K, ∀ C, (TargetFrame.mk K w e g).surrounds C u → reduces (TargetFrame.mk K w e g) u C (D₀ g) := by
  have hF := (N64_2Fin.factStep h35 K w hK hw u hu).1 e he he0
  have hB := N64_2Fin.bandStep K w e hK hw he he0
  have hM := N64_2Fin.missStep K w e u hK hw he he0 hu
  have key := hP.cond (N64_2Fin.Inn K) {g | let d := TargetFrame.mk K w e g
      (∃ C, d.surrounds C u) → N64_2Fin.Eqs d (D₀ g) u} (fun b q hf hq => (N64_2Fin.factStep h35 K b hK (N49_4Fin.filling_branching hK hf) q hq).2 hf)
    (N64_2Fin.measStep h35 K w e u D₀ hK hw he he0 hu hP) (by
      filter_upwards [hF, hB, hM, hP.cell] with g g1 g2 g3 g4
      intro d
      rintro ⟨C, hC⟩ hI -
      have hS : N64_2Fin.Setup (TargetFrame.mk K w e g) C (D₀ g) u := ⟨hK, he, he0, hw, g2, g3.1, hC, g4 C hC, g1, hI⟩
      obtain ⟨a1, a0⟩ := N64_2Fin.cutStep _ _ _ _ hS
      have a2 := N64_2Fin.sideStep _ _ _ _ hS a1
      exact fun _ => ⟨N64_2Fin.inner_sub hI, a1, a0, a2, N64_2Fin.tailStep _ _ _ _ hS a1 a2⟩)
  filter_upwards [hF, hB, hP.cell, key] with g g1 g2 g4 g5 C hC
  exact N64_2Fin.reduces_of N64_2Fin.frameStep N64_2Fin.cellEqStep hK he he0 g2 hC (g4 C hC) g1 (g5 ⟨C, hC⟩ ⟨C, hC⟩)

/-- **The clauses for the chosen chart.** -/
theorem pick_cel (J : Inps) (hK : narrow K) (hw : w.stoppedProfile K) (hb : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hu : u ∈ H)
    (hP : Picks K w e u D₀) : ∀ᵐ g ∂w.field K, (∃ C, (TargetFrame.mk K w e g).surrounds C u) →
      (∀ C, (TargetFrame.mk K w e g).surrounds C u → Pre (TargetFrame.mk K w e g) u C (D₀ g)) ∧ Cel (TargetFrame.mk K w e g) (D₀ g) u := by
  have hpre : ∀ᵐ g ∂w.field K, ∀ C, (TargetFrame.mk K w e g).surrounds C u → Pre (TargetFrame.mk K w e g) u C (D₀ g) := by
    filter_upwards [gd_ae J hK hw hu, N64_2Fin.bandStep K w e hK hb he h0, pick_red J.h35 hK hb he h0 hu hP] with g g1 g2 g3 C hC
    exact ⟨hu, he, h0, g1.shape, g2, hC, g3 C hC⟩
  have hdisc := disc_ae J.h35 hK hb he h0 hu hP
  choose T hT hT' using cel_null J.h35 J.h66 hK hb he h0 hu hP
  have key := hP.cond (Inr K) (T .left ∩ T .right) (fun b q hf hq => inr_ae J hK hf hq) ((hT _).inter (hT _)) (by
    filter_upwards [hpre, hdisc, hT' .left, hT' .right] with g g1 g2 g3 g4
    intro d hC hI
    obtain ⟨C, hC'⟩ := id hC
    have S := g1 C hC'
    have hc := S.cel_of (g2 hC) hI
    exact ⟨(g3 hC fun i _ => S.rd_cont _ i).2 (S.cnd_of (g2 hC) hI.exit hc _), (g4 hC fun i _ => S.rd_cont _ i).2 (S.cnd_of (g2 hC) hI.exit hc _)⟩)
  filter_upwards [hpre, hdisc, hT' .left, hT' .right, key] with g g1 g2 g3 g4 g5 hC
  refine ⟨g1, ?_⟩
  obtain ⟨C, hC'⟩ := id hC
  have S := g1 C hC'
  refine S.cel_cnd (g2 hC) fun s => ?_
  cases s
  · exact (g3 hC fun i _ => S.rd_cont _ i).1 (g5 hC).1
  · exact (g4 hC fun i _ => S.rd_cont _ i).1 (g5 hC).2

/-- **The clauses of the cell**, for each chart with its data. -/
theorem cel_ae (J : Inps) (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    ∀ᵐ g ∂w.field K, ∀ C D₁, let d : TargetFrame := ⟨K, w, e, g⟩
      d.surrounds C u → reduces d u C D₁ → Cel d D₁ u := by
  have hb : w.branching K := N51_3Fin.two_branching hK.1 (N56_9Fin.twoEnded_of hw)
  by_cases hf : (wordAt K w e).filling K
  · filter_upwards [fill_ae hK hb he h0 hf] with g h C D₁ d _ hr
    exact absurd hr.1 (h C D₁)
  · obtain ⟨D₀, hP, hS⟩ := exists_pick hK hb he h0 hu hf
    filter_upwards [pick_cel J hK hw hb he h0 hu hP, hS] with g g1 g2 C D₁ d hC hr
    obtain ⟨g3, g4⟩ := g1 ⟨C, hC⟩
    have S := g3 C hC
    have S' : Pre d u C D₁ := ⟨S.hu, S.he, S.he0, S.shape, S.band, hC, hr⟩
    obtain ⟨e1, e2, e3⟩ := same_data S'.frm hr.1 S.red.1 (g2 C hC)
    exact cel_congr e1 e2 e3 g4

end IGBlueprint.Lib.N68_1Fin
