import IGBlueprint.Lib.N79_1RulPstValPts
import IGBlueprint.Lib.N79_1RulLevTop
import IGBlueprint.Lib.N37_4FinLawMeaA
import IGBlueprint.Lib.N8_2Heights
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N79_1RulGro
import IGBlueprint.Lib.N79_1RulEdg

/-!
# `ValueStep`, part 4: the turn for which the field has the law of the word fits the held line

`heldTurn_of`: from `WallStep` (proved: `N79_1.levelWall`) and the heights on the held line, `RailStepOf`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- A right word has the weights of the word of the disk near the entrance. -/
theorem right_cum {w : Word} (hw : rightWord p I A second D w) (hD : D ∈ complete I A second ∨ IsLast I A second D) {r : ℝ} (hr : 0 ≤ r) (s : Side)
    (h : D.chart (realPt (s.sign * r)) ∉ I.oneEdge) : w.cum s r = (AnnularCut.word p second I A D).cum s r := by
  rcases hD with h1 | h1
  · rw [hw.2.1 h1]
  · exact (hw.2.2 h1).2.1 s r hr h

/-- **Two right words with means which differ by a constant have the same mean.** -/
theorem const_zero {w w' : Word} (hw : rightWord p I A second D w) (hw' : rightWord p I A second D w') (hDm : D.marked) (hp : pole ∉ closure D.U)
    (hen : D.enter ∉ I.oneEdge) (hD : D ∈ complete I A second ∨ IsLast I A second D) {c : ℝ} (h : EqOn (fun z => w.mean p.q z + c) (w'.mean p.q) H) :
    c = 0 := by
  have h00 : D.chart (realPt 0) ∉ I.oneEdge := by
    rw [show realPt 0 = pt 0 from congrArg pt Complex.ofReal_zero, chart_zero hDm]; exact hen
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, D.chart (realPt x) ∉ I.oneEdge ∧ x ∉ w.marks ∧ x ∉ w'.marks ∧ 0 < x := by
    have fin : ∀ v : Word, ∀ᶠ x : ℝ in 𝓝[>] 0, x ∉ v.marks := fun v => by
      have h2 := (((N7_1H.finite_marks v).subset (sdiff_subset (t := {0}))).isClosed.isOpen_compl).mem_nhds (show (0 : ℝ) ∈ (v.marks \ {0})ᶜ from fun h => h.2 rfl)
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with x h3 h4 h5
      exact h3 ⟨h5, (show (0 : ℝ) < x from h4).ne'⟩
    filter_upwards [nhdsWithin_le_nhds (off_near hDm hp h00), fin w, fin w', self_mem_nhdsWithin] with x a b c d using ⟨a, b, c, d⟩
  obtain ⟨x, x1, x2, x3, x4⟩ := h1.exists
  have e1 : w.heights p.q x = w'.heights p.q x := by
    rw [N8_2Heights.heights_of_unmarked_cum hw.1.1 _ x2, N8_2Heights.heights_of_unmarked_cum hw'.1.1 _ x3]
    have h2 : D.chart (realPt (Side.right.sign * |x|)) ∉ I.oneEdge := by rw [abs_of_pos x4]; simpa only [Side.sign, one_mul] using x1
    rw [ite_eq_right x4.not_gt, ite_eq_right x4.not_gt, right_cum hw hD (abs_nonneg x) .right h2, right_cum hw' hD (abs_nonneg x) .right h2]
  have h3 := ((N7_1F.mean_spec p.q w).2.2 x x2).add_const c
  have h4 := (N7_1F.mean_spec p.q w').2.2 x x3
  have hne : (𝓝[H] (x : ℂ)).NeBot := N29_3R.neBot x
  have h5 : Tendsto (fun z => w.mean p.q z + c) (𝓝[H] (x : ℂ)) (𝓝 (w'.heights p.q x)) :=
    h4.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (h hz).symm)
  have h6 := tendsto_nhds_unique h3 h5
  rw [e1] at h6
  linarith

/-- **Part 4.** -/
theorem heldTurn_of (hW : WallStep) (hR : ∀ second : Bool, RailStepOf second) : HeldTurn := by
  intro p hp hL I hI hs hm second K hK
  have hP := gaussStep p I hp hI
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hW' : ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      ∀ D ∈ I.disks A second, ∀ a : ℂ → ℝ, Lift H (localCoord D.chart) a →
        ∃ (k : ℤ) (T : ℂ → ℂ → ℝ), Fits I A second D T (fun z => a z + fullTurn*k) ∧ N79_1Rul.Walls I A second D (fun z => a z + fullTurn*k) :=
    push (T := fun A => ∀ D ∈ I.disks A second, ∀ a : ℂ → ℝ, Lift H (localCoord D.chart) a →
      ∃ (k : ℤ) (T : ℂ → ℂ → ℝ), Fits I A second D T (fun z => a z + fullTurn*k) ∧ N79_1Rul.Walls I A second D (fun z => a z + fullTurn*k))
      hK.1 (hW p hp hL I hI hs hm second)
  filter_upwards [hW', hR second p hp hL I hI hs hm K hK, edgeStep p hp hL I hI hs hm second K hK, growStep p hp hL I hI hs hm second K hK]
    with A h1 h2 h3 h4 D hDA a w ha hrw hlw
  have hD : D ∈ I.disks A second := hDA.elim (fun h => h.1) fun h => h.1
  obtain ⟨k, T, h5, h6⟩ := h1 D hD a ha
  have hwH : ∀ v : Word, Harmonic H (v.mean p.q) := fun v => (N7_1F.mean_spec p.q v).1
  have h7 := isMean_turn hI hD h6.1 (show IsMean p I second (K A) D a (w.mean p.q) from ⟨ha, hwH w, hlw⟩) k
  obtain ⟨w', w1, w2⟩ := core hp hI hs hD h7 h6 (h2 D hD _ _ T h7 h5) (h3 D hD _ _ h7) (h4 D hD _ _ h7)
  have h8 : EqOn (fun z => w.mean p.q z + -(chi p.q * (fullTurn * k))) (w'.mean p.q) H :=
    N37_4Fin.mean_of_law N7_1F.hWin_adm h7.2.1 (hwH w') (h7.2.2.2.symm.trans w2.2)
  have h9 := const_zero hrw w1 hD.2.1 h6.2.1 h6.2.2.1 hDA h8
  have hc := N28_4Fin.chi_pos' hp.1
  have hk : (k : ℝ) = 0 := by
    have h10 : chi p.q * (fullTurn * k) = 0 := by linarith
    rcases mul_eq_zero.1 h10 with h | h
    · exact absurd h hc.ne'
    · exact (mul_eq_zero.1 h).resolve_left turn_pos.ne'
  simp only [hk, mul_zero, add_zero] at h5 h6
  exact ⟨⟨T, h5⟩, h6⟩

end IGBlueprint.Lib.N79_1RulPstVal
