import IGBlueprint.Lib.N78_MofFib

/-!
# Node 78.1, `OneField` from its measurability

`MeasStep`: the held paths with a gap lens at a given log point form a null measurable set, and `expLines` is a.e. measurable where both
gap lenses exist. `oneField_of_meas`: this gives `OneField`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mlp (twoLaw lintegral_cond)

attribute [-instance] curveTopology

/-- The held paths with a gap lens at the log point `s`. -/
def Hel (s : ℂ) : Set Curve := {q | ∃ l, gapLensProp (heldLift q) s l}

/-- The measurability used in `OneField`. -/
def MeasStep : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ j : Bool,
    (∀ s : ℂ, NullMeasurableSet (Hel s) (P.map fun x => pr x j)) ∧
    ∀ (n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)), MeasurableSet B →
      AEMeasurable (expLines p j n sm sh B) (P.restrict {x | pr x j ∈ Hel sm ∧ pr x j ∈ Hel sh})

theorem measurable_pr (j : Bool) : Measurable fun x : DirectedPair => pr x j := by
  cases j
  · exact measurable_fst
  · exact measurable_snd

theorem measurable_mk (j : Bool) : Measurable (mk j) := by
  cases j
  · exact measurable_id
  · exact measurable_snd.prodMk measurable_fst

/-- **`OneField` from the measurability.** -/
theorem oneField_of_meas (hM : MeasStep) : OneField := by
  intro p P hp hP j n sm sh A hA B hB S
  have := hP.1
  have : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨hs, he⟩ := hM p P hp hP j
  have hF := measurable_pr j
  have hG := measurable_pr (!j)
  have hT : NullMeasurableSet (A ∩ (Hel sm ∩ Hel sh)) (P.map fun x => pr x j) := hA.nullMeasurableSet.inter ((hs sm).inter (hs sh))
  obtain ⟨A', hsub, hA', hae⟩ := hT.exists_measurable_subset_ae_eq
  have hSA : (fun x : DirectedPair => pr x j) ⁻¹' A' =ᵐ[P] S := ae_of_ae_map (p := fun q => A' q = (A ∩ (Hel sm ∩ Hel sh)) q) hF.aemeasurable hae
  have hR : P.restrict S = P.restrict ((fun x : DirectedPair => pr x j) ⁻¹' A') := (Measure.restrict_congr_set hSA).symm
  have hC : Conditional P (fun x => pr x j) (fun x => pr x (!j)) (pairComponents (par p j)) := by
    cases j
    · exact hP.2.2.1
    · exact hP.2.2.2
  have hback : ∀ x : DirectedPair, mk j (pr x j, pr x (!j)) = x := fun x => by cases j <;> rfl
  have hm : AEMeasurable (fun x => expLines p j n sm sh B (mk j (pr x j, pr x (!j)))) (P.restrict ((fun x : DirectedPair => pr x j) ⁻¹' A')) := by
    simp only [hback]
    exact (he n sm sh B hB).mono_measure (Measure.restrict_mono
      (show (fun x : DirectedPair => pr x j) ⁻¹' A' ⊆ {x | pr x j ∈ Hel sm ∧ pr x j ∈ Hel sh} from fun x hx => (hsub hx).2) le_rfl)
  have h := lintegral_cond (P := P) (F := fun x => pr x j) (G := fun x => pr x (!j)) (e := mk j) hF hG (measurable_mk j) hback
    (fun z => (pr_mk j z).1) (fun z => (pr_mk j z).2) hC hA' (o := fun q Y => expLines p j n sm sh B (mk j (q, Y)))
    (ν := fun q => (twoLaw (chordal p.q (movingWord p j)) q sm sh).map (PsiQ p j n sm sh B q))
    (fun q hq M _ hq' => fibre_law hp j n hB (hsub hq).2.1 (hsub hq).2.2 hq') hm (Φ := Prod.snd) measurable_snd
  rw [hR]
  simp only [hback] at h
  refine h.trans (setLIntegral_congr_fun (hF hA') fun x hx => ?_)
  obtain ⟨m, e⟩ := field_eq hp j n hB (hsub hx).2.1 (hsub hx).2.2
  exact (lintegral_map' (f := fun y : ℝ≥0∞ => y) measurable_id.aemeasurable m).trans e

end IGBlueprint.Lib.N78_Mof
