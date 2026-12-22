import IGBlueprint.Lib.N27_1_ReadBoth
import IGBlueprint.Lib.N27_1_FiniteMarks
import IGBlueprint.Lib.N27_1_LimitMarks
import IGBlueprint.Lib.N27_1_MatchCode
import IGBlueprint.Lib.N27_1_LateShort
import IGBlueprint.Lib.N27_1_CarryTurn

/-!
Piece 12p of node 27.1: the two books, their finite agreement, the limit and the gluing give the
common code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

namespace Transfer

variable {k : ℝ} {e : Side} {z : ℂ} {g : ℂ → ℂ} {a : ℂ → ℝ}
  {L : ℂ → ℂ → ℝ} {V : ℕ → Window} {P Q : Measure Ray}

theorem finishCodes {u : Background} (h : capOK u.U k e z g a L)
    (hn : nestAt V z (g '' trialDisk)) (ht : through u.U z g L V P Q)
    (θ : ℝ) : commonCode u k θ e z g L P Q := by
  obtain ⟨b, d', hb, hd⟩ := readBoth h hn ht θ
  have hlim := fun i => limitMarks ht hb hd i
    (fun m hi => finiteMarks h hn ht hb hd i m hi)
  have hP : ∀ᵐ v ∂P, regular u.U z v ∧ ∀ i,
      exitCode u.U z v k θ V id (back g) L i (b.X i v) (v ∈ b.tail i) :=
    ht.2.1.and (hb.2.mono fun v hv i => (hv i).1)
  have hQ : ∀ᵐ w ∂Q, regular hWin Complex.I w ∧ ∀ i,
      exitCode hWin Complex.I w k 0 V g id (fun _ _ => 0) i (d'.X i w) (w ∈ d'.tail i) :=
    ht.2.2.1.and (hd.2.mono fun w hw i => (hw i).1)
  refine ⟨V, hn, b.X, d'.X, b.tail, d'.tail,
    fun i => ⟨(hb.1 i).1, (hd.1 i).1, (hb.1 i).2.1, (hd.1 i).2.1⟩,
    hP.mono (fun v hv i => hv.2 i), hQ.mono (fun w hw i => hw.2 i), hlim,
    lateShort h hn ht hd, fun i => ?_⟩
  obtain ⟨M, hM, hMe⟩ := matchCode ht hb hd i (hlim i)
  refine ⟨M, hM.1, hM.2, ?_⟩
  have h1 : ∀ᵐ v ∂M, (regular u.U z v.1 ∧ ∀ i,
      exitCode u.U z v.1 k θ V id (back g) L i (b.X i v.1) (v.1 ∈ b.tail i)) ∧
      v.1 ∈ b.tail i := by
    refine ae_of_ae_map (p := fun x => (regular u.U z x ∧ ∀ i,
      exitCode u.U z x k θ V id (back g) L i (b.X i x) (x ∈ b.tail i)) ∧ x ∈ b.tail i)
      measurable_fst.aemeasurable ?_
    rw [hM.1]
    exact (ae_restrict_of_ae hP).and (ae_restrict_mem (hb.1 i).2.1)
  have h2 : ∀ᵐ v ∂M, (regular hWin Complex.I v.2 ∧ ∀ i,
      exitCode hWin Complex.I v.2 k 0 V g id (fun _ _ => 0) i (d'.X i v.2) (v.2 ∈ d'.tail i)) ∧
      v.2 ∈ d'.tail i := by
    refine ae_of_ae_map (p := fun x => (regular hWin Complex.I x ∧ ∀ i,
      exitCode hWin Complex.I x k 0 V g id (fun _ _ => 0) i (d'.X i x) (x ∈ d'.tail i)) ∧
        x ∈ d'.tail i) measurable_snd.aemeasurable ?_
    rw [hM.2]
    exact (ae_restrict_of_ae hQ).and (ae_restrict_mem (hd.1 i).2.1)
  filter_upwards [hMe, h1, h2] with v hv hv1 hv2
  refine ⟨hv, fun hw => ?_⟩
  have e1 := hv1.1.2 i
  have e2 := hv2.1.2 i
  rw [eq_true hv1.2] at e1
  rw [eq_true hv2.2, ← hv] at e2
  exact carryTurn h hn hv1.1.1 hv2.1.1 e1 e2 hw

end Transfer

end Items

end IGBlueprint.Lib.N27_1.Q025
