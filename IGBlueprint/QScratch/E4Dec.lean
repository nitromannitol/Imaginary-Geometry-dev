import IGBlueprint.QScratch.E4Data

/-!
`decor_exists` (PiecesData) from one measurability statement about the true marks, sorried here. All sources have the same
joint law of paths and rays, so one source chooses the marking and it serves every other one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The two observed lines of an outcome. -/
def linesOf (e : Exp) (q : DirectedPair × (Ray × Ray)) : Curve × Curve :=
  (line e q.1 q.2 false, line e q.1 q.2 true)

def baseSet (e : Exp) : Set (DirectedPair × (Ray × Ray)) := {q | Base e q.1 q.2}

variable {p P}

/-- The joint law of paths and rays is the same for all sources. -/
theorem source_joint_eq {J : Measure DirectedPair} [IsFiniteMeasure J] {e : Exp} (S T : Source p J e) :
    S.μ.map (fun ω => (S.X ω, S.Γ ω)) = T.μ.map (fun ω => (T.X ω, T.Γ ω)) := by
  have hS : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  have hT : AEMeasurable (fun ω => (T.X ω, T.Γ ω)) T.μ := T.hX.prodMk T.hΓ
  have key : ∀ (B : Set DirectedPair) (C : Set (Ray × Ray)), MeasurableSet B → MeasurableSet C →
      S.μ.map (fun ω => (S.X ω, S.Γ ω)) (B ×ˢ C) = T.μ.map (fun ω => (T.X ω, T.Γ ω)) (B ×ˢ C) := by
    intro B C hB hC
    rw [Measure.map_apply_of_aemeasurable hS (hB.prod hC), Measure.map_apply_of_aemeasurable hT (hB.prod hC)]
    exact (S.auxiliaries B C hB hC).trans (T.auxiliaries B C hB hC).symm
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro s ⟨B, hB, C, hC, rfl⟩
    exact key B C hB hC
  · rw [← univ_prod_univ]
    exact key _ _ MeasurableSet.univ MeasurableSet.univ

/-- **The true marks are measurable.** For the joint law of a source: `Base` is measurable, the two lines are, and
`trueDec` is measurable for the law of the lines on `Base`. -/
theorem trueDec_measurable (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (S : Source p P e) :
    let Q := S.μ.map (fun ω => (S.X ω, S.Γ ω))
    NullMeasurableSet (baseSet e) Q ∧ AEMeasurable (linesOf e) (Q.restrict (baseSet e)) ∧
      AEMeasurable (Datum.trueDec p e) ((Q.restrict (baseSet e)).map (linesOf e)) := by
  sorry

/-- `decor_exists` (E4Data) from `trueDec_measurable`. -/
theorem decor_of_measurable (hp : p.good) (hP : OrderedResampling p P) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ TrueData p P δ := by
  have main : ∀ e : Exp, ∃ d : Curve × Curve → Dec, Measurable d ∧
      ∀ S : Source p P e, ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) →
        d (linesOf e (S.X ω, S.Γ ω)) = Datum.trueDec p e (linesOf e (S.X ω, S.Γ ω)) := by
    intro e
    by_cases hne : Nonempty (Source p P e)
    · obtain ⟨T⟩ := hne
      have : IsFiniteMeasure P := by
        rw [← T.law]
        infer_instance
      obtain ⟨-, -, hd⟩ := trueDec_measurable hp hP e T
      set d : Curve × Curve → Dec := hd.mk _ with hddef
      have h0 := hd.ae_eq_mk
      rw [← hddef] at h0
      have hdm : Measurable d := hd.measurable_mk
      refine ⟨d, hdm, fun S => ?_⟩
      obtain ⟨hB, hl, -⟩ := trueDec_measurable hp hP e S
      clear_value d
      rw [source_joint_eq T S] at h0
      have h1 := ae_of_ae_map hl h0
      rw [ae_restrict_iff'₀ hB] at h1
      have h2 := ae_of_ae_map (S.hX.prodMk S.hΓ) h1
      filter_upwards [h2] with ω hω hb
      exact (hω hb).symm
    · exact ⟨fun _ => default, measurable_const, fun S => (hne ⟨S⟩).elim⟩
  choose d hd hae using main
  refine ⟨⟨d, fun _ => Classical.choice ⟨(0 : PlaneField)⟩⟩, hd, measurable_const, fun J hJ e S => ?_⟩
  subst hJ
  exact hae e S

#print axioms source_joint_eq
#print axioms decor_of_measurable

end IGBlueprint.E3
