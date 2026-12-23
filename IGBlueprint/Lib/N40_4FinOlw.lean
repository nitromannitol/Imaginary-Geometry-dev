import IGBlueprint.Lib.N40_4FinSqt
import IGBlueprint.Lib.N73_1FinTwo

/-!
# Node 40.4: the law of the own field given the own record

`own_law`: for a law `μ` for which `Y` has the law of the gap field there is an observation `R` with values in a standard Borel space which
is a function of the record of the switched path of `Y` after `m` pieces, and on almost every fibre of `R` where the path is not finished the
state is constant up to the field, and the field has the law given by the word.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Fit Hol fib Skel)
open IGBlueprint.Lib.N42_4Fin
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {k : ℝ} {ps : ℕ → Switch} {m : ℕ}

/-- The state on a fibre. -/
structure Ofb (k : ℝ) (ps : ℕ → Switch) (m : ℕ) (κ : Measure HField) (c : SwitchState) : Prop where
  live : c.done = false
  same : ∀ᵐ g ∂κ, g ∈ Alv k ps m ∧ Eqs (sta k ps g m) c
  fit : ∃ u : BoundaryPlan, (∃ i ∈ u, i.θ = (ps m).1) ∧ Fit k (gapHeights k) u c.chart c.past c.w c.last
  law : κ.map (fun g => shift (sta k ps g m).h (c.last * chi k)) = c.w.field k

/-- The walk on a fibre. -/
theorem walk_law (hk : flowing k) (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (m : ℕ) :
    ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (d : HField → C) (γ : WordLog → C) (κ : C → Measure HField),
      Measurable d ∧ Given (gapHeights k).law d id κ ∧ (∀ᵐ g ∂(gapHeights k).law, g ∈ Alv k ps m → d g = γ ((sta k ps g m).record.map evt)) ∧
      ∀ᵐ g ∂(gapHeights k).law, (∀ᵐ g' ∂κ (d g), d g' = d g) ∧ (g ∈ Alv k ps m → Ofb k ps m (κ (d g)) (sta k ps g m)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : IsProbabilityMeasure (gapHeights k).law := N42_1Fin.prob_law hk (heights_valid k)
  have hpl : ∀ i ∈ seg ps (m + 1), OwnTest.valid i.2 ∧ i.1 ∈ strictAngles := fun i hi => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; exact hp j
  have hv := (low_strict (l := seg ps (m + 1)) (by rw [seg_succ]; simp) hpl).1
  have hper : (gapHeights k).permits k (plan (seg ps (m + 1))) := gap_permits hk fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (hpl j hj).2
  obtain ⟨C, mC, sC, d, Φ, γ, h⟩ := N42_1Fin.inv_all hk (heights_valid _) hv hper m
  refine ⟨C, mC, sC, d, γ, condDistrib id d (gapHeights k).law, h.md, given_self h.md.aemeasurable, ?_, ?_⟩
  · filter_upwards [h.read] with g e hg
    rw [e, ← log_rec le_rfl hg]; rfl
  · filter_upwards [h.fibers, N21_1Pair.condDistrib_id_eq_condExpKernel (P := (gapHeights k).law) h.md, h.same, h.sst] with g a1 a2 a3 a4
    obtain ⟨b1, b2, b3⟩ := a1
    have a2 : condDistrib id d (gapHeights k).law (d g) = fib (gapHeights k).law d g := a2
    rw [a2]
    refine ⟨b1, fun hg => ?_⟩
    obtain ⟨e1, e2⟩ := wlk_eq le_rfl hg
    have a3 : N42_1Fin.Same (wlk k ps m m g) ((Φ (d g)).out g) := a3
    have hd : (Φ (d g)).done = false := by
      have := a3.done
      rw [e1] at this
      exact this.symm.trans hg
    have key : ∀ᵐ g' ∂fib (gapHeights k).law d g, g' ∈ Alv k ps m := by
      filter_upwards [b2] with g' c1
      exact alv_of_log le_rfl hg (c1.log.trans a3.log.symm)
    refine ⟨hg, ?_, ?_, ?_⟩
    · filter_upwards [b2, key] with g' c1 c2
      obtain ⟨f1, f2⟩ := wlk_eq le_rfl c2
      have c1 : N42_1Fin.Same (wlk k ps m m g') ((Φ (d g)).out g') := c1
      refine ⟨c2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← e1, ← f1, c1.f, a3.f]; rfl
      · rw [← e1, ← f1, c1.w, a3.w]; rfl
      · rw [← e1, ← f1, c1.q, a3.q]; rfl
      · rw [← e1, ← f1, c1.l, a3.l]; rfl
      · rw [← e2, ← f2, c1.log, a3.log]; rfl
    · refine ⟨plan (seg ps (m + 1)), ⟨tn (ps m), ?_, rfl⟩, ?_⟩
      · exact List.mem_map.2 ⟨ps m, by rw [seg_succ]; simp, rfl⟩
      · have := (b3.sst.conf hd).1
        rw [← e1, a3.f, a3.q, a3.w, a3.l]
        exact this
    · have := b3.field hd
      rw [← e1, a3.w, a3.l]
      refine Eq.trans (Measure.map_congr ?_) this
      filter_upwards [b2, key] with g' c1 c2
      have c1 : N42_1Fin.Same (wlk k ps m m g') ((Φ (d g)).out g') := c1
      obtain ⟨f1, f2⟩ := wlk_eq le_rfl c2
      rw [← f1, c1.h (by rw [f1]; exact c2)]; rfl

/-- **The law of the own field given the own record.** -/
theorem own_law (hk : flowing k) (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (m : ℕ) {μ : Measure PlaneField}
    [IsProbabilityMeasure μ] {Y : PlaneField → HField} (hY : Measurable Y) (hl : μ.map Y = (gapHeights k).law) :
    ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (R : PlaneField → C) (γ : WordLog → C) (ν : C → Measure PlaneField),
      Measurable R ∧ Given μ R id ν ∧ (∀ᵐ h ∂μ, Y h ∈ Alv k ps m → R h = γ ((sta k ps (Y h) m).record.map evt)) ∧
      ∀ᵐ h ∂μ, IsProbabilityMeasure (ν (R h)) ∧ (Y h ∈ Alv k ps m → Ofb k ps m ((ν (R h)).map Y) (sta k ps (Y h) m)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨C, mC, sC, d, γ, κ, hd, hg, h1, h2⟩ := walk_law hk hp m
  have hR : Measurable (d ∘ Y) := hd.comp hY
  have g1 : Given μ (d ∘ Y) id (condDistrib id (d ∘ Y) μ) := given_self hR.aemeasurable
  rw [← hl] at hg h1 h2
  have g2 := N73_1Fin.given_map_right g1 hY
  have g3 := N73_1Fin.given_pull hY.aemeasurable hg
  have h3 := N27_1Fin.given_unique g2 g3 ⟨HField, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  refine ⟨C, mC, sC, d ∘ Y, γ, _, hR, g1, ae_of_ae_map hY.aemeasurable h1, ?_⟩
  filter_upwards [h3, ae_of_ae_map hY.aemeasurable h2, ae_of_ae_map hR.aemeasurable g1.2.2.2.1] with h e1 e2 e3
  refine ⟨e3, fun hA => ?_⟩
  have := e2.2 hA
  rwa [show κ (d (Y h)) = _ from e1.symm] at this

end IGBlueprint.Lib.N40_4Fin
