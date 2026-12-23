import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N47_2FinWalFix
import IGBlueprint.Lib.N15_6

/-!
# Node 50.2: the restarted path is the joint graph of the restarted word and field

`N4_6.ae_restart_of_hyp` treats one event which has probability one for all the words of a class. Here the event depends on the word: at the times
of a restart family the lifted future is `jointGraph` of the restarted word and the active field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_6 InteractingSLE IGBlueprint.Lib.N2_3KK
open IGBlueprint (jointGraph)

/-- **An event which depends on the word**, for one restart. -/
theorem ae_word_event {k : ℝ} {nL nR : ℕ} {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (R : Restart k nL nR m P) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (h : ∀ u : Word, u.ordered → ∀ᵐ x ∂paired k u, (u, x) ∈ E) :
    ∀ᵐ ω ∂P, ω ∈ R.F → (R.u ω).ordered → (R.u ω, R.Y ω) ∈ E := by
  have hO : MeasurableSet[m] {ω | (R.u ω).ordered} := by
    have h1 := (Exist.Param12.measurableSet_isOrderedForceWord nL nR)
    have h2 := ((measurable_encN nL nR).comp R.mu) h1
    convert h2 using 1
    ext ω
    exact ordered_iff_encN (R.lenL ω) (R.lenR ω)
  have key : ∀ᵐ x ∂(P.trim R.le ⊗ₘ condExpKernel P m), x.1 ∈ R.F → (R.u x.1).ordered → (R.u x.1, R.Y x.2) ∈ E := by
    have hm : @MeasurableSet (Ω × Ω) (m.prod mΩ) {x | x.1 ∈ R.F → (R.u x.1).ordered → (R.u x.1, R.Y x.2) ∈ E} := by
      have h1 : @MeasurableSet (Ω × Ω) (m.prod mΩ) {x | x.1 ∈ R.F} := @measurable_fst Ω Ω m mΩ _ R.mF
      have h2 : @MeasurableSet (Ω × Ω) (m.prod mΩ) {x | (R.u x.1).ordered} := @measurable_fst Ω Ω m mΩ _ hO
      have h3 : @Measurable (Ω × Ω) (Word × (Curve × HField)) (m.prod mΩ) _ fun x => (R.u x.1, R.Y x.2) :=
        (R.mu.comp (@measurable_fst Ω Ω m mΩ)).prodMk (R.mY.comp (@measurable_snd Ω Ω m mΩ))
      have h4 := h3 hE
      have h5 : {x : Ω × Ω | x.1 ∈ R.F → (R.u x.1).ordered → (R.u x.1, R.Y x.2) ∈ E} =
          {x | x.1 ∈ R.F}ᶜ ∪ ({x | (R.u x.1).ordered}ᶜ ∪ (fun x => (R.u x.1, R.Y x.2)) ⁻¹' E) := by
        ext x; simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
      rw [h5]
      exact h1.compl.union (h2.compl.union h4)
    refine (Measure.ae_compProd_iff hm).2 ?_
    have hP : ∀ᵐ a ∂P, ∀ᵐ b ∂condExpKernel P m a, a ∈ R.F → (R.u a).ordered → (R.u a, R.Y b) ∈ E := by
      filter_upwards [R.law] with a ha
      by_cases h1 : a ∈ R.F
      · by_cases h2 : (R.u a).ordered
        · have h3 := h (R.u a) h2
          rw [← ha h1 h2] at h3
          filter_upwards [ae_of_ae_map R.mY.aemeasurable h3] with b hb _ _ using hb
        · exact Eventually.of_forall fun _ _ h => absurd h h2
      · exact Eventually.of_forall fun _ h => absurd h h1
    have hA := @Kernel.measurable_kernel_prodMk_left Ω Ω m mΩ (condExpKernel P m) _ _ hm.compl
    have hA' : MeasurableSet[m] {a | (condExpKernel P m a) (Prod.mk a ⁻¹' {x : Ω × Ω | x.1 ∈ R.F → (R.u x.1).ordered → (R.u x.1, R.Y x.2) ∈ E}ᶜ) = 0}ᶜ :=
      (hA (measurableSet_singleton 0)).compl
    show (P.trim R.le) {a | (condExpKernel P m a) (Prod.mk a ⁻¹' {x : Ω × Ω | x.1 ∈ R.F → (R.u x.1).ordered → (R.u x.1, R.Y x.2) ∈ E}ᶜ) = 0}ᶜ = 0
    rw [trim_measurableSet_eq R.le hA']
    exact hP
  rw [compProd_trim_condExpKernel] at key
  have hd : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag := @Measurable.prodMk Ω mΩ Ω Ω m mΩ id id (measurable_id'' R.le) (@measurable_id Ω mΩ)
  exact @ae_of_ae_map Ω (Ω × Ω) mΩ (m.prod mΩ) P Function.diag (@Measurable.aemeasurable Ω (Ω × Ω) mΩ (m.prod mΩ) _ P hd) _ key

/-- **The restarted path is the joint graph**, at all the times of a restart family. -/
theorem ae_graph_of_hyp {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Ev : Stage → ℝ≥0 → Prop}
    (hR : RestartHyp k w Ev Word.ordered) :
    ∀ᵐ p ∂coupled k w, ∀ t : ℝ≥0, Ev p.1 t →
      (p.1.reword w t).ordered ∧ jointGraph ((k, p.1.reword w t), p.1.active k p.2 t) = p.1.liftedFuture t := by
  obtain ⟨π, hπ, hC, hSB, hπ', ι, hι, m, R, hred⟩ := hR
  obtain ⟨hJ, hJg⟩ := N47_2Fin.Wal.jointGraph_spec
  set E : Set (Word × (Curve × HField)) := {x | jointGraph ((k, x.1), x.2.2) = x.2.1} with hE
  have hEm : MeasurableSet E := measurableSet_eq_fun
    (hJ.comp ((measurable_const.prodMk measurable_fst).prodMk (measurable_snd.comp measurable_snd))) (measurable_fst.comp measurable_snd)
  have h := ae_all_iff.2 fun i => ae_word_event (R i) hEm fun u hu => (hJg k u hk hu).2
  refine ae_coupled_of_canon hk hw hC ?_
  have hlift : ∀ᵐ y ∂Exist.Param12.liftμ.{0} π, ∀ t : ℝ≥0, Ev (canonPair w (y.1.down, y.2)).1 t →
      ((canonPair w (y.1.down, y.2)).1.reword w t).ordered ∧
        jointGraph ((k, (canonPair w (y.1.down, y.2)).1.reword w t), (canonPair w (y.1.down, y.2)).1.active k (canonPair w (y.1.down, y.2)).2 t) =
          (canonPair w (y.1.down, y.2)).1.liftedFuture t := by
    filter_upwards [h, hred] with y hy hry t ht
    obtain ⟨i, hiF, hiu, hiY, hcl⟩ := hry t ht
    have h1 := hy i hiF (by rw [hiu]; exact hcl)
    rw [hiu, hiY] at h1
    exact ⟨hcl, h1⟩
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hlift
  filter_upwards [hlift] with y hy t ht
  exact hy t ht

end IGBlueprint.Lib.N50_2Fin
