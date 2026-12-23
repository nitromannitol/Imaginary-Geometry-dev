import IGBlueprint.Lib.N78_XoneMeaRun
import IGBlueprint.Lib.N77_3FinRel

/-!
# The tip is jointly measurable, part 2: `MeasStep`

The pair (lift of the run, time of the capacity) has an analytic graph, so it is a.e. measurable (`aem_run`). The end point of the traversal at the ball
is a.e. measurable in `A` (`aem_fin`). The tip with its flag is a Borel function of these (`meas_read`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N78_XoneMea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N78_XoneFin

/-- The solution of the relation, if there is one. -/
def run (f : ℝ → ℂ) (x : Curve × ℝ) : Ln × ℝ := if h : ∃ w, Rd f x w then h.choose else (0, 0)

theorem run_eq {f : ℝ → ℂ} {x : Curve × ℝ} {w : Ln × ℝ} (h : Rd f x w) : run f x = w := by
  have h1 : ∃ w, Rd f x w := ⟨w, h⟩
  rw [run, dite_eq_left h1]
  exact rd_unique h1.choose_spec h

theorem aem_run (f : Ln) (μ : Measure (Curve × ℝ)) [IsFiniteMeasure μ] : AEMeasurable (run f) μ :=
  (ana_rd f).graph (T := run f) (z₀ := (0, 0)) (fun _ _ h => run_eq h) (fun _ h => dite_eq_right h) μ

/-- The tip with its flag, read on the lift. -/
def read (y : (Ln × ℝ) × Sph) : ℝ × ℂ := if Aft y then (1, y.1.1 y.1.2) else (0, 0)

theorem meas_read : Measurable read := by
  refine Measurable.ite (measurableSet_setOfPred.2 meas_aft) (measurable_const.prodMk ?_) measurable_const
  exact (continuous_eval (F := Ln)).measurable.comp measurable_fst

/-- **The end point at the ball is a.e. measurable.** -/
theorem aem_fin {p : PairParameters} (hp : p.good) {B : Curve} {M : Measure Curve} (h : pairComponents' p B M) {l : Lens} (hl : l ∈ Lns B)
    (d : ℚ × ℚ × ℚ) : AEMeasurable (fun A => l.chart ((trv B l A).through (bal d)).finish) M := by
  have hT := aem_trv h hl
  have h1 : AEMeasurable (fun A => ((trv B l A).through (bal d)).finish) M :=
    (N1_1.measurable_finish.comp (N37_3.measurable_through (isClosed_bal d))).comp_aemeasurable hT
  have h2 : Measurable fun z : Sph => if z ∈ closure half then l.chart z else pt 0 :=
    ContinuousOn.measurable_piecewise (s := closure half) hl.1.1.2.2.1 continuousOn_const isClosed_closure.measurableSet
  have h3 : ∀ᵐ A ∂M, (trv B l A).trace ⊆ closure half := by
    have h4 := N3_2.ae_trace (w := p.word) hp.1.1 (N3_2.ordered_adj _ _)
    rw [← (h.2.1 l hl).2] at h4
    exact ae_of_ae_map hT h4
  refine (h2.comp_aemeasurable h1).congr ?_
  filter_upwards [h3] with A hA
  exact ite_eq_left (hA (N77_3Fin.Sup.thr_sub _ _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩))

/-- **The tip of the first curve, with the flag that it comes before the ball, is jointly measurable in the curve and the capacity.** -/
theorem measStep : MeasStep := by
  intro p hp B M hM h l hl d
  have hG := ae_good h
  obtain ⟨A₀, hA₀⟩ := hG.exists
  let f : Ln := ⟨(heldLift' B).pos, (core_of_ordered hA₀.1).lf.cont⟩
  have key (n : ℕ) : AEMeasurable (fun z : Curve × ℝ => rd B l d z.1 z.2) (M.prod (volume.restrict (Icc (-(n : ℝ)) n))) := by
    have h1 := (aem_fin hp h hl d).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := M) (ν := volume.restrict (Icc (-(n : ℝ)) n)))
    refine (meas_read.comp_aemeasurable ((aem_run f _).prodMk h1)).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG] with x hx
    obtain ⟨w, hw, h2, h3⟩ := exists_rd hx x.2
    show read (run f x, _) = _
    rw [run_eq (f := f) hw]
    unfold read rd
    rw [← h2]
    exact if_congr (h3 l d).symm rfl rfl
  have e : M.prod (volume : Measure ℝ) = (M.prod volume).restrict (⋃ n : ℕ, univ ×ˢ Icc (-(n : ℝ)) n) := by
    rw [← prod_iUnion, show ⋃ n : ℕ, Icc (-(n : ℝ)) n = univ from ?_, univ_prod_univ, Measure.restrict_univ]
    exact eq_univ_of_forall fun s => mem_iUnion.2 ((exists_nat_ge |s|).imp fun n hn => abs_le.1 hn)
  rw [e, aemeasurable_iUnion_iff]
  intro n
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact key n

end IGBlueprint.Lib.N78_XoneMea
