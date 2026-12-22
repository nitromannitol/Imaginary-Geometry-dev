import IGBlueprint.Lib.N42_1Fin
import IGBlueprint.Lib.N47_2FinDefs
import IGBlueprint.Lib.N5_3FinSide
import IGBlueprint.Lib.N7_3FinArc

/-!
# Node 47.2, the slit: the field at the tip

At a stage `c` of a boundary program (node 42.1) the field at the tip is, given the record, a field with the boundary data
`c.stepMean k`. `inv_transfer`: a property which holds almost surely for every such fixed boundary data holds almost surely
for the random stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k : ℝ}

/-- The boundary data at the tip, as a function of the word and of the last angle. -/
def tipSteps (k : ℝ) (w : Word) (l : ℝ) : Steps := (w.wallData k).withHeight (-l * chi k)

theorem stepMean_eq (c : Outward) : c.stepMean k = tipSteps k c.state.w c.state.last := rfl

theorem tipSteps_valid (w : Word) (l : ℝ) : (tipSteps k w l).valid := fun y hy => by
  filter_upwards [N7_3Fin.breaks_valid w k y hy] with z hz
  show w.heights k z + _ = w.heights k y + _
  rw [hz]

theorem tipSteps_value (w : Word) (l x : ℝ) : (tipSteps k w l).value x = w.heights k x - l * chi k := by
  show w.heights k x + -l * chi k = _
  ring

theorem tipSteps_changes (w : Word) (l : ℝ) : ((tipSteps k w l).changes : Set ℝ) = w.marks := by
  show (w.breaks : Set ℝ) = _
  ext x
  rw [← N7_1H.coe_marksF]
  simp [Word.breaks, N7_1H.marksF]

/-- The field of the word, lowered by the last angle, has the law of the boundary data at the tip. -/
theorem tipSteps_law (hk : 0 < k) (w : Word) (l : ℝ) :
    (w.field k).map (fun g => shift g (-(l * chi k))) = (tipSteps k w l).law := by
  rw [← field_word hk (tipSteps_valid w l)]
  refine N5_3Fin.field_shift fun x hx => ?_
  rw [mem_union, not_or] at hx
  have h0 : x ≠ 0 := fun h => hx.1 ((N7_1H.mem_marks w x).2 (Or.inl h))
  rw [N5_2Fin.heights_value hk (tipSteps_valid w l) 0 0 h0 (by
    rw [add_zero, ← Finset.mem_coe, tipSteps_changes]; exact hx.1), add_zero, tipSteps_value]
  ring

variable {P : Measure HField} [IsProbabilityMeasure P] {b : Steps} {u : BoundaryPlan} {c : HField → Outward}
  {n : ℕ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C}

/-- **The field at the tip in a fiber**: the boundary data are fixed and the field has their law. -/
theorem inv_fiber (hk : 0 < k) (h : Inv P k b u c n d Φ γ) : ∀ᵐ ω₀ ∂P, (c ω₀).state.done = false →
    (∀ᵐ ω ∂fib P d ω₀, Same (c ω) ((Φ (d ω₀)).out ω)) ∧ Same (c ω₀) ((Φ (d ω₀)).out ω₀) ∧
      Measurable (Φ (d ω₀)).fld ∧ (fib P d ω₀).map (Φ (d ω₀)).fld = ((c ω₀).stepMean k).law := by
  filter_upwards [h.fibers, h.same] with ω₀ ⟨_, a1, a2⟩ a3 hd
  have hd' : (Φ (d ω₀)).done = false := a3.done.symm.trans hd
  have hm := a2.sst.meas_fld hd'
  refine ⟨a1, a3, hm, ?_⟩
  rw [stepMean_eq, ← tipSteps_law hk, show (c ω₀).state.w = (Φ (d ω₀)).w from a3.w,
    show (c ω₀).state.last = (Φ (d ω₀)).l from a3.l, ← a2.field hd']
  refine Eq.trans ?_ (Measure.map_map (measurable_shift _) ((measurable_shift _).comp hm)).symm
  congr 1
  funext ω
  show _ = shift (shift _ _) _
  rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]

/-- **Almost sure properties of fixed data hold at the tip.** -/
theorem inv_transfer (hk : 0 < k) (h : Inv P k b u c n d Φ γ) {G : Steps → Prop} {q : Steps → HField → Prop}
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → G ((c ω).stepMean k))
    (hq : ∀ b' : Steps, b'.valid → G b' → ∀ᵐ g ∂b'.law, q b' g)
    (hN : NullMeasurableSet {ω | (c ω).state.done = false → q ((c ω).stepMean k) (c ω).state.h} P) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → q ((c ω).stepMean k) (c ω).state.h := by
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) hN.compl ?_
  filter_upwards [inv_fiber hk h, hG, h.fibers, h.same] with ω₀ a1 a2 a3 a4
  by_cases hd : (c ω₀).state.done = false
  · obtain ⟨b1, b2, b3, b4⟩ := a1 hd
    have h1 := hq _ (tipSteps_valid _ _) (a2 hd)
    rw [← stepMean_eq, ← b4] at h1
    filter_upwards [b1, ae_of_ae_map b3.aemeasurable h1] with ω e1 e2 e3
    have e4 : (c ω).stepMean k = (c ω₀).stepMean k := by
      rw [stepMean_eq, stepMean_eq, e1.w, e1.l, b2.w, b2.l]; rfl
    rw [e4, e1.h e3]
    exact e2
  · filter_upwards [a3.2.1] with ω e1 e2
    exact absurd (a4.done.trans (e1.done.symm.trans e2)) hd

end IGBlueprint.Lib.N47_2Fin
