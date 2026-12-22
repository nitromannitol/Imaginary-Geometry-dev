import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N25_6TerminalCommonField
import IGBlueprint.Lib.N25_6MaxLevelReadMeas
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data

/-! Piece 4.08 of the first half of node 27.1: on the joint sample every good cap reads the
chordal segment of the common field graph. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Half

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 N25_6

variable {k d y : ℝ} {e : Side} {i : ℕ} {s : ℚ} {r : Rec}
    {f : ℂ → ℂ} {a : ℂ → ℝ} {obs : Window}
    {μ : Measure WallSample} {L : Measure (WallSample × HField)}

theorem capGraph [IsProbabilityMeasure μ] (hk : flowing k)
    (hr : ReadyAt i s k e r y f a) (hs : Slice k e d i s r μ)
    (hj : Joint k e r y f a obs μ L) {b : Cap} (hb : b.ok k e i s r y f a obs) :
    ∀ᵐ z ∂L, b.reads k i s z.1 (graphPath k (wallWordA k e y) z.2) := by
  haveI := hj.prob
  have hEx : Exhausts WallU (exhauster WallU) :=
    exhausts_exhauster n22_1 (Lib.PlaneTurn.flow_good hk) (properData_aroundI 0)
  have hVU : exhauster WallU (i+b.l) ≤ WallU := fun z hz =>
    (hEx.1 (i+b.l)).1.2.2.2 (subset_closure hz)
  obtain ⟨hoa, hus, hunf, hBv, hMatch, hword, hFit, -, hview⟩ := hb
  have hμ : ∀ᵐ x ∂μ, (∀ n, x.1 n ∈ N20_0.planeCont) ∧
      (x.1 (i+b.l)).stoppedAt (exhauster WallU (i+b.l)) ∧
      (s : ℝ) < (x.1 (i+b.l)).exitTime (exhauster WallU (i+b.l)) ∧
      (x.1 (i+b.l)).admissibleTo ((x.1 (i+b.l)).exitTime (exhauster WallU (i+b.l))) ∧
      (x.1 (i+b.l)).absolute s = r.2 := by
    filter_upwards [hs.good] with x hx
    obtain ⟨hty, hsu⟩ := hx
    exact ⟨fun n => (hty.2.1 n).1, (hsu b.l).1, (hsu b.l).2.1, (hty.2.1 (i+b.l)).2,
      (hsu b.l).2.2⟩
  have hbad : reciprocalDisk (r.2.trace s) s (r.2.inv s) := by
    haveI : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨x, -, -, hst, had, habs⟩ := hμ.exists
    have h := (had.1.2.2.2 s hst.le).2.1.1
    rw [← habs, StopAgree.trace_absolute le_rfl, StopAgree.inv_absolute le_rfl]
    exact h
  have hReadM := aemeasurable_maxLevel_fromExit (p := Seed.flow k 0 0) (o := b.o) (N := b.N)
    hVU hbad hus hoa hFit (P := μ) (j := i+b.l)
    (hμ.mono fun x hx => hx.1)
    (hμ.mono fun x hx => ⟨hx.2.1, hx.2.2.1.le, hx.2.2.2.1, hx.2.2.2.2⟩)
  have hTest : b.o.tested b.N k
      ((μ.map (maxLevelRead (i+b.l))).map (b.o.fromExit b.N (Seed.flow k 0 0) s)) := by
    have h := hs.tests b.l b.o b.N (by rw [hr.1]; exact hoa) hus hunf (by rw [hr.1]; exact hFit)
    rw [hr.1] at h
    exact h
  have hμL : ∀ᵐ z ∂L, (z.1.1 (i+b.l)).absolute s = r.2 := by
    refine ae_of_ae_map (p := fun x : WallSample => (x.1 (i+b.l)).absolute s = r.2)
      measurable_fst.aemeasurable ?_
    rw [hj.fst]
    exact hμ.mono fun x hx => hx.2.2.2.2
  have hRead : ∀ᵐ z ∂L, (b.o.fromExit b.N (Seed.flow k 0 0) s (maxLevelRead (i+b.l) z.1)).2 =
      b.B.localField b.N k z.2 := by
    filter_upwards [hμL, hj.read] with z hz hv
    exact hview (maxLevelRead (i+b.l) z.1) hz z.2 hv
  have hsnd : L.map Prod.snd ≪ b.B.word.field k := by
    rw [hword]
    exact hj.snd.1
  have h := terminal_common_cap_graph (p := Seed.flow k 0 0) (o := b.o) (N := b.N) (B := b.B)
    (s := s) (μ := μ) (j := i+b.l) hTest hBv hMatch (P := L) hj.fst hsnd hReadM hRead
    (Lib.PlaneTurn.flow_good hk)
  filter_upwards [h] with z hz
  unfold Cap.reads
  rw [← hword]
  exact hz

end IGBlueprint.Lib.N27_1.Q025.Half
