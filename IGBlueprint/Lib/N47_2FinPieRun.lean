import IGBlueprint.Lib.N47_2FinPieCel
import IGBlueprint.Lib.N47_2FinPieMea

/-!
# Node 47.2, `PieceStep`: a walk follows the curves of the field

`run_fol`: for fixed boundary data which permit a turn, almost surely the walk of this turn follows the curves read from the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N43_1Fin (Basis)

variable {ι : Type} {k θ : ℝ} {s : Side} {b : Steps} {h : HField}

theorem real_not_half : pt 0 ∉ half := by rw [← N7_3Fin.realPt_zero]; exact N7_3Fin.realPt_not_half 0

theorem const_eq {p : Sph} (hp : p ∈ (Curve.const (realPt 0)).trace) : p = pt 0 := by
  rw [N7_3Fin.realPt_zero, DefectA06.trace_const] at hp
  exact hp

theorem const_trace : half \ (Curve.const (realPt 0)).trace = half :=
  sdiff_eq_left.2 (Set.disjoint_left.2 fun _ hp hp' => real_not_half (const_eq hp' ▸ hp))

theorem run_const (t : ℝ) : (Curve.const (realPt 0)).run t = pt 0 :=
  const_eq (N10_9Fin.run_mem _ t)

theorem start_off (t : ℝ) : (Curve.const (realPt 0)).run t ∉ half := by
  rw [run_const]; exact real_not_half

/-- **The tips of the walk.** -/
theorem tip_path (hk : flowing k) (hu : BoundaryPlan.valid [foreverTurn θ s]) (hP : N42_1Fin.Path k b [foreverTurn θ s] h) (n : ℕ) :
    (Outward.atStage k b [foreverTurn θ s] h n).state.past.finish ∉ half := by
  induction n with
  | zero => exact start_off 1
  | succ n ih => rw [atStage_succ]; exact tip_step hk hu (hP.st n) (hP.launch n) ih

/-- **A walk follows the curves of the field.** -/
theorem run_fol [Countable ι] (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) (hb : b.valid)
    (hu : BoundaryPlan.valid [foreverTurn θ s]) (ha : b.permits k [foreverTurn θ s])
    {q : ℕ → ℂ} (hq : denseList hWin q) {w : ι → Window × Window} (hw : Basis (points hWin) w) (n : ℕ) :
    ∀ᵐ g ∂b.law, Fol half (Outward.atStage k b [foreverTurn θ s] g n).state.past.run (cds k θ q w g) := by
  have := prob_law hk hb
  induction n with
  | zero => exact ae_of_all _ fun g => fol_off fun t _ => start_off t
  | succ n ih =>
    obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := inv_all hk hb hu ha n
    obtain ⟨C', m1', m2', d', Φ', γ', hI'⟩ := inv_all hk hb hu ha (n + 1)
    have hN := null_fol (R := fun g => cds k θ q w g) (q := fun _ : HField => Curve.const (realPt 0)) hI'.mo.past aemeasurable_const
      fun p => (measurable_cds (θ := θ) hk hF hw p).aemeasurable (μ := b.law)
    simp only [const_trace] at hN
    have hP := ae_path hk hb hu ha
    refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) hN.compl ?_
    filter_upwards [inv_fiber hk.1 hI, hI.fibers, hI.same, hP, CondKernelAe.ae_ae_condExpKernel (m := observed d) hP,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) ih] with ω₀ a1 a2 a3 a4 a5 a6
    have hO : FibOK (fib b.law d ω₀) k b [foreverTurn θ s] (Φ (d ω₀)) := a2.2.2
    set S := Φ (d ω₀) with hSd
    have key : ∀ᵐ ω ∂fib b.law d ω₀, S.done = false → (S.turn k (foreverTurn θ s)).ready → ∃ codes : ℕ → OpenPath,
        (S.strand k (foreverTurn θ s) ω).interiorPieces S.f codes ∧ ∀ j n, ∃ p, codes j n = cds k θ q w ω p := by
      by_cases hd : S.done = false
      swap
      · exact ae_of_all _ fun _ e => absurd e hd
      by_cases hr : (S.turn k (foreverTurn θ s)).ready
      swap
      · exact ae_of_all _ fun _ _ e => absurd e hr
      have hd0 : (Outward.atStage k b [foreverTurn θ s] ω₀ n).state.done = false := a3.done.trans hd
      obtain ⟨-, -, -, b4⟩ := a1 hd0
      obtain ⟨-, -, hc⟩ := hO.sst.conf hd
      obtain ⟨a, l1, l2⟩ := lifted_skel hc hO.sst.cont a3 hd0 (lifted_path a4 n)
      have hT : (fib b.law d ω₀).map S.fld = (tipSteps k S.w S.l).law := by
        rw [b4, stepMean_eq, a3.w, a3.l]; rfl
      filter_upwards [cell_cds hk hS hF hO hd hr hT l1 l2 hq hw] with ω e _ _ using e
    filter_upwards [a2.2.1, a5, a6, key] with ω e1 e2 e3 e4
    show Fol half _ _
    rw [atStage_succ]
    refine fol_step hk (e2.st n) (e2.launch n) (fun _ => tip_path hk hu e2 n) (fun hd hr => ?_) e3
    have hd' : S.done = false := e1.done.symm.trans hd
    have ht : (Outward.atStage k b [foreverTurn θ s] ω n).state.turn k θ = S.turn k (foreverTurn θ s) := by
      show turnW k _ (θ - _) = turnW k _ (θ - _)
      rw [e1.w, e1.l]; rfl
    obtain ⟨codes, g1, g2⟩ := e4 hd' (ht ▸ hr)
    refine ⟨codes, ?_, g2⟩
    have h1 : (Outward.atStage k b [foreverTurn θ s] ω n).state.strand k θ = S.strand k (foreverTurn θ s) ω := by
      unfold SwitchState.strand Skel.strand
      rw [ht, e1.h hd]; rfl
    rw [h1, e1.f]
    exact g1

end IGBlueprint.Lib.N47_2Fin.Pie
