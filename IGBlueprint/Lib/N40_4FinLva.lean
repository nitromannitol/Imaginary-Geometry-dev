import IGBlueprint.Lib.N40_4FinGst
import IGBlueprint.Lib.N40_4FinGkn
import IGBlueprint.Lib.N40_4FinQAsm

/-!
# Node 40.4: the residual of the run, given the entry history

`given_uniq`: the conditional law is unique for almost all conditions. `gap_green`: under the conditional law given the entry history the
residual field of the run of the first `n` changes is a free field, for all times `q` after the entry.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N22_1Fin (StdAe RayPath)
open IGBlueprint.Lib.N29_8Plane (Hol)

variable {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]

/-- **Uniqueness of the conditional law**, for almost all conditions. -/
theorem given_uniq {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {K K' : X → Measure Ω}
    (h : Given P F id K) (h' : Given P F id K') : ∀ᵐ x ∂P.map F, K x = K' x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨-, -, h3', h4', h5'⟩ := h'
  have key : ∀ B, MeasurableSet B → ∀ᵐ x ∂P.map F, K x B = K' x B := fun B hB => by
    have a1 : AEMeasurable (fun x => K x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable h3
    have a2 : AEMeasurable (fun x => K' x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable h3'
    refine AEMeasurable.ae_eq_of_forall_setLIntegral_eq a1 a2 ?_ ?_ fun A hA _ => ?_
    · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp))
      filter_upwards [h4] with x hx; exact prob_le_one
    · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp))
      filter_upwards [h4'] with x hx; exact prob_le_one
    · have hA' : NullMeasurableSet (F ⁻¹' A) P := h1.nullMeasurable hA
      have e : ∀ (K : X → Measure Ω), AEMeasurable (fun x => K x B) (P.map F) →
          ∫⁻ x in A, K x B ∂P.map F = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P := fun K hK => by
        rw [← lintegral_indicator hA, lintegral_map' (hK.indicator hA) h1, ← lintegral_indicator₀ hA']
        rfl
      rw [e K a1, e K' a2, ← h5 A B hA hB, ← h5' A B hA hB]
  obtain ⟨C, hcount, hπ, -, hCm, hgen⟩ := N21_2Fin.exists_countable_pi Ω
  have hall : ∀ᵐ x ∂P.map F, ∀ B ∈ C, K x B = K' x B := (ae_ball_iff hcount).2 fun B hB => key _ (hCm B hB)
  filter_upwards [hall, h4, h4'] with x x1 x2 x3
  exact ext_of_generate_finite _ hgen hπ x1 (by rw [measure_univ, measure_univ])

variable {p : Seed} {u : StrictPlan} {d : Walls} {l : Lens} {J : Measure PlaneField} [IsProbabilityMeasure J]
  {κ : Option (ℝ × ℤ × PlaneRay × Instructions × (ℝ → N40_2Rep.WL)) → Measure PlaneField}

/-- The conditional law given a datum, from the one given its code. -/
theorem given_code {X : Type} [MeasurableSpace X] {k : X → Measure PlaneField} {X' : Type} [MeasurableSpace X'] {B : PlaneField → X'} {κ : X' → Measure PlaneField} (hB : AEMeasurable B J) (hκ : Given J B id κ)
    {f : X' → X} (hf : Measurable f) {g : X → X'} (hg : Measurable g) (hgf : ∀ᵐ ω ∂J, g (f (B ω)) = B ω) (hk : Given J (fun ω => f (B ω)) id k) :
    ∀ᵐ b ∂J.map B, κ b = k (f b) := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have e1 : J.map (fun ω => f (B ω)) = (J.map B).map f := (AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hB).symm
  have h2 : Given J B id fun x => k (f x) := by
    refine ⟨hB, aemeasurable_id, ?_, ?_, fun S C hS hC => ?_⟩
    · have := hk.2.2.1; rw [e1] at this; exact this.comp_measurable hf
    · have := hk.2.2.2.1; rw [e1] at this; exact ae_of_ae_map hf.aemeasurable this
    · have h3 := hk.2.2.2.2 (g ⁻¹' S) C (hg hS) hC
      have h4 : {ω | B ω ∈ S ∧ id ω ∈ C} =ᵐ[J] {ω | f (B ω) ∈ g ⁻¹' S ∧ id ω ∈ C} := by
        filter_upwards [hgf] with ω a
        refine propext ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
        · show g (f (B ω)) ∈ S; rw [a]; exact h.1
        · have : g (f (B ω)) ∈ S := h.1; rwa [a] at this
      have h5 : B ⁻¹' S =ᵐ[J] (fun ω => f (B ω)) ⁻¹' (g ⁻¹' S) := by
        filter_upwards [hgf] with ω a
        refine propext (Iff.of_eq ?_)
        show (B ω ∈ S) = (g (f (B ω)) ∈ S); rw [a]
      rw [measure_congr h4, h3, Measure.restrict_congr_set h5]
  exact given_uniq hκ h2

/-- The entry history from its code. -/
def dg (l : Lens) (z : ℤ × N40_2Rep.Cd) : Option (ℝ × ℤ × PlaneRay × Instructions × (ℝ → N40_2Rep.WL)) := by
  classical exact if l.entry = pt (-1) then none else some ((N40_2Rep.uncd z.2).1, z.1, (N40_2Rep.uncd z.2).2)

theorem measurable_dg (l : Lens) : Measurable (dg l) := by
  unfold dg
  by_cases h0 : l.entry = pt (-1)
  · simp only [h0, ite_true]; exact measurable_const
  · simp only [h0, ite_false]
    have h : Measurable fun z : ℤ × N40_2Rep.Cd => N40_2Rep.uncd z.2 := N40_2Rep.measurable_uncd.comp measurable_snd
    exact N21_3.measurable_some_comp (h.fst.prodMk (measurable_fst.prodMk h.snd))

theorem dg_cg {h : PlaneField} (H : Dcd u p h) : dg l (cg (beforeGap u p l h)) = beforeGap u p l h := by
  unfold dg beforeGap
  by_cases h0 : l.entry = pt (-1)
  · simp only [h0, ite_true]
  · simp only [h0, ite_false]
    have e := H (Classical.epsilon fun t => packed ((line u p h).pos t) = l.entry)
    exact congrArg some (triple e rfl)

theorem meas_erl (n : ℕ) (q : ℝ) : MeasurableSet {b | Erl n q b} := by
  have h : Measurable fun b : Option (ℝ × ℤ × PlaneRay × Instructions × (ℝ → N40_2Rep.WL)) => b.elim True fun y => y.1 < q ∧ y.2.2.2.1.length ≤ n := by
    refine N34_5Fin.meas_opt (measurableSet_setOf.1 ?_)
    exact (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_le (N40_2Rep.measurable_lc.fst.comp measurable_snd.snd.snd.fst) measurable_const)
  have e : {b | Erl n q b} = {b | b.elim True fun y => y.1 < q ∧ y.2.2.2.1.length ≤ n} := by
    ext b; cases b with
    | none => exact ⟨fun _ => trivial, fun _ y h => absurd h (by simp)⟩
    | some y => exact ⟨fun h => h y rfl, fun h y' e => by rw [← Option.some.inj e]; exact h⟩
  rw [e]; exact measurableSet_setOf.2 h

/-- **The residual of the run, given the entry history.** -/
theorem gap_green (hu : u.valid) (hv : l.valid) (hκ : Given J (beforeGap u p l) id κ) (hG : ∀ᵐ h ∂J, Nic u p d l h ∧ Mf u p h ∧ Dcd u p h)
    {n : ℕ} {q : ℝ} {D : PlaneField → PlaneField} (R : GapRes (cut u n) p q d J D) (hO : ∀ᵐ h ∂J, Hol (offH (cut u n) p d q h)) :
    ∀ᵐ b ∂J.map (beforeGap u p l), Erl n q b →
      GreenGiven (κ b) (readSigma (κ b) fun h => (codL (cut u n) p q h, h - D h)) D (fun _ => 0) (offH (cut u n) p d q) := by
  classical
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hB := hκ.1
  have hR : AEMeasurable (fun h => cg (beforeGap u p l h)) J := measurable_cg.comp_aemeasurable hB
  have hk := given_self hR
  have g := green_step (E := {h | Erl n q (beforeGap u p l h)}) hR hk R.mc R.mD hO R.green (hB.nullMeasurable (meas_erl n q)) hG
    fun ω ω' a b hω e => by
      have h1 := gap_known hu hv a.1 b.1 a.2.1 b.2.1 e hω
      exact ⟨by show Erl n q _; rw [← h1]; exact hω, by rw [h1]⟩
  have e1 : J.map (fun h => cg (beforeGap u p l h)) = (J.map (beforeGap u p l)).map cg :=
    (AEMeasurable.map_map_of_aemeasurable measurable_cg.aemeasurable hB).symm
  have h2 := given_code hB hκ measurable_cg (measurable_dg l) (hG.mono fun ω h => dg_cg h.2.2) hk
  rw [e1] at g
  have g' := ae_of_ae_map measurable_cg.aemeasurable g
  have h3 : ∀ᵐ b ∂J.map (beforeGap u p l), κ b = condDistrib id (fun h => cg (beforeGap u p l h)) J (cg b) := h2
  have h5 := fib_code hκ (c := fun b => decide (Erl n q b)) (measurable_to_bool (by
    have : (fun b => decide (Erl n q b)) ⁻¹' {true} = {b | Erl n q b} := by ext b; simp
    rw [this]; exact meas_erl n q))
  filter_upwards [g', h3, h5] with b a1 a2 a4 hb
  rw [a2]
  refine a1 ?_
  rw [← a2]
  filter_upwards [a4] with ω c
  exact of_decide_eq_true (c.trans (decide_eq_true hb))

end IGBlueprint.Lib.N40_4Fin
