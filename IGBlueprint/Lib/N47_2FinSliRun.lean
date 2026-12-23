import IGBlueprint.Lib.N47_2FinSliFib
import IGBlueprint.Lib.N47_2FinSliMO
import IGBlueprint.Lib.N8_2FinCong

/-!
# Node 47.2, the slit: a boundary program started at the tip

`runOf k v c n`: the stage `n` of the program `v` in the field at the tip of `c`, with the boundary data at the tip. If `c` is a
random stage of a program (node 42.1) and `v` is permitted at the tip, then almost surely all states and all launched strands
of this run are good (`inv_path`), and its stages are measurable (`inv_mo`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {k : ℝ}

/-- The stage `n` of the program `v` started at the tip of `c`. -/
def runOf (k : ℝ) (v : BoundaryPlan) (c : Outward) (n : ℕ) : Outward :=
  Outward.atStage k (c.stepMean k) v c.state.h n

/-- The word at the tip is the word of the heights, read again at the root after a turn. -/
theorem tipSteps_word (hk : 0 < k) (w : Word) (l : ℝ) :
    (tipSteps k w l).word k 0 0 = (turnW k w (-l)).atNewRoot k 0 := by
  have h1 : ∀ y ∉ ({0} : Finset ℝ), (tipSteps k w l).value y = (turnW k w (-l)).heights k y := fun y hy => by
    rw [tipSteps_value, turnW_heights hk _ _ (by simpa using hy)]; ring
  have hL := InteractingSLE.Restart.leftLim_congr h1
  have hR := InteractingSLE.Restart.rightLim_congr h1
  have hB : (turnW k w (-l)).breaks = (tipSteps k w l).changes := by
    refine Finset.coe_injective ?_
    rw [tipSteps_changes, ← turnW_marks k w (-l), N8_2Fin.breaks_eq, N7_1H.coe_marksF]
  have hJ : jumpSet (tipSteps k w l).value (tipSteps k w l).changes =
      jumpSet ((turnW k w (-l)).heights k) (turnW k w (-l)).breaks := by
    rw [hB]; unfold jumpSet; rw [hL, hR]
  have hm : N8_1Fin.jmark k (tipSteps k w l).value 0 = N8_1Fin.jmark k ((turnW k w (-l)).heights k) 0 := by
    funext y; unfold N8_1Fin.jmark; rw [hL, hR]
  have e1 : ((tipSteps k w l).word k 0 0).left = ((turnW k w (-l)).atNewRoot k 0).left := by
    unfold Word.atNewRoot
    rw [N8_1Fin.word_left, N8_1Fin.word_left, hJ, hL, hm]
  have e2 : ((tipSteps k w l).word k 0 0).right = ((turnW k w (-l)).atNewRoot k 0).right := by
    unfold Word.atNewRoot
    rw [N8_1Fin.word_right, N8_1Fin.word_right, hJ, hR, hm]
  cases h2 : (tipSteps k w l).word k 0 0
  cases h3 : (turnW k w (-l)).atNewRoot k 0
  rw [h2, h3] at e1 e2
  exact congrArg₂ Word.mk e1 e2

theorem measurable_tipWord (hk : 0 < k) : Measurable fun p : Word × ℝ => (tipSteps k p.1 p.2).word k 0 0 := by
  simp only [tipSteps_word hk]
  exact measurable_atNewRoot (measurable_turnW measurable_fst k measurable_snd.neg) k measurable_const

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {c : Ω → Outward}

theorem runOf_mo_zero (hk : 0 < k) (v : BoundaryPlan) (h : MO c Q) (hd : ∀ᵐ ω ∂Q, (c ω).state.done = false) :
    MO (fun ω => runOf k v (c ω) 0) Q := by
  refine ⟨aemeasurable_const, aemeasurable_const, aemeasurable_const, aemeasurable_const, ?_, aemeasurable_const,
    fun p _ => aemeasurable_const, (aem_field h hd).congr (Eventually.of_forall fun ω => ?_)⟩
  · show AEMeasurable (fun ω => (tipSteps k (c ω).state.w (c ω).state.last).word k 0 0) Q
    have h1 := (measurable_tipWord hk).comp_aemeasurable (h.w.prodMk h.last)
    exact h1
  · show _ = pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) (c ω).state.h
    rw [pullAdd_zero]

variable {P : Measure HField} [IsProbabilityMeasure P] {b : Steps} {u v : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

omit [IsProbabilityMeasure P] [StandardBorelSpace C] in
theorem inv_live (h : Inv P k b u c n d Φ γ) : NullMeasurableSet {ω | (c ω).state.done = false} P :=
  h.mo.done.nullMeasurableSet_preimage (measurableSet_singleton false)

/-- The stages of the run at the tip are measurable, and the launched strands are good. -/
theorem inv_run (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (m : ℕ) :
    MO (fun ω => runOf k v (c ω) m) (P.restrict {ω | (c ω).state.done = false}) ∧
      ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) v (runOf k v (c ω) m) ∧
        N42_1Fin.Launch k v (runOf k v (c ω) m) := by
  set Q := P.restrict {ω | (c ω).state.done = false} with hQ
  have hE := inv_live h
  have hlive : ∀ᵐ ω ∂Q, (c ω).state.done = false := ae_restrict_mem₀ hE
  have key : ∀ m, MO (fun ω => runOf k v (c ω) m) Q →
      (∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) v (runOf k v (c ω) m)) →
      ∀ᵐ ω ∂P, (c ω).state.done = false → N42_1Fin.Launch k v (runOf k v (c ω) m) := by
    intro m hm hs
    have h1 : NullMeasurableSet {ω | N42_1Fin.Launch k v (runOf k v (c ω) m)} Q := by
      refine mild_launch hm ?_
      filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le hs, hlive] with ω e1 e2
      exact mild_of (e1 e2)
    refine inv_transfer (q := fun b' g => N42_1Fin.Launch k v (Outward.atStage k b' v g m)) hk.1 h hG
      (fun b' hb' hp => (ae_path hk hb' hv hp).mono fun g hg => hg.launch m) ?_
    obtain ⟨t, -, ht, hte⟩ := h1.exists_measurable_superset_ae_eq
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → (ω ∈ t ↔ N42_1Fin.Launch k v (runOf k v (c ω) m)) := by
      have := (ae_restrict_iff'₀ hE).1 hte.mem_iff
      exact this
    refine (hE.compl.union ht.nullMeasurableSet).congr ?_
    filter_upwards [h2] with ω e1
    refine propext ?_
    show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.done = false → _)
    by_cases e : (c ω).state.done = false
    · exact ⟨fun e2 _ => (e1 e).1 (e2.resolve_left fun e3 => e3 e), fun e2 => Or.inr ((e1 e).2 (e2 e))⟩
    · exact ⟨fun _ e2 => absurd e2 e, fun _ => Or.inl e⟩
  induction m with
  | zero =>
    have h1 := runOf_mo_zero hk.1 v (h.mo.mono Measure.restrict_le_self.absolutelyContinuous) hlive
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) v (runOf k v (c ω) 0) :=
      Eventually.of_forall fun ω _ => st_initial hk (tipSteps_valid _ _)
    refine ⟨h1, ?_⟩
    filter_upwards [h2, key 0 h1 h2] with ω e1 e2 e3
    exact ⟨e1 e3, e2 e3⟩
  | succ m ih =>
    have he : (fun ω => runOf k v (c ω) (m + 1)) = fun ω => (runOf k v (c ω) m).step k v :=
      funext fun ω => atStage_succ m
    have h1 : MO (fun ω => runOf k v (c ω) (m + 1)) Q := by
      rw [he]
      have h3 : ∀ᵐ ω ∂Q, St k ((c ω).stepMean k) v (runOf k v (c ω) m) ∧ N42_1Fin.Launch k v (runOf k v (c ω) m) := by
        filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le ih.2, hlive] with ω e1 e2
        exact e1 e2
      exact mo_step hk hv.2.1 ih.1 (h3.mono fun ω e => mild_of e.1) (h3.mono fun ω e => e.2)
    have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → St k ((c ω).stepMean k) v (runOf k v (c ω) (m + 1)) := by
      filter_upwards [ih.2] with ω e1 e2
      rw [show runOf k v (c ω) (m + 1) = (runOf k v (c ω) m).step k v from atStage_succ m]
      exact (e1 e2).1.step hk hv.2.2 fun i hi hr => ((e1 e2).2 i hi hr).ok
    refine ⟨h1, ?_⟩
    filter_upwards [h2, key _ h1 h2] with ω e1 e2 e3
    exact ⟨e1 e3, e2 e3⟩

/-- **The run at the tip is almost surely good.** -/
theorem inv_path (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → Path k ((c ω).stepMean k) v (c ω).state.h := by
  filter_upwards [ae_all_iff.2 fun m => (inv_run hk hv h hG m).2] with ω e1 e2
  exact ⟨fun m => (e1 m e2).1, fun m => (e1 m e2).2⟩

theorem inv_mo (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (m : ℕ) :
    MO (fun ω => runOf k v (c ω) m) (P.restrict {ω | (c ω).state.done = false}) :=
  (inv_run hk hv h hG m).1

end IGBlueprint.Lib.N47_2Fin
