import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.CommonGate

/-! A fixed reference experiment supplies good actual completions for
any observation whose law is absolutely continuous with respect to its
reference observation law. The good predicate need not be measurable:
the existing standard-Borel descent lemma handles arbitrary conull tests.
Countable lists can therefore be imposed before any sample-dependent
choice of gate, reference completion, or contact time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N27_5Completion
open N21_2

/-- Exact reference completion under absolute continuity of the whole
observation, including any recorded graph data in the observation. -/
theorem ae_completion_of_ac {Ω A X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace X] [MeasurableEq X]
    {P : Measure Ω} {Q : Measure A} [IsProbabilityMeasure Q]
    {Xobs : Ω→X} {R : A→X} (hX : AEMeasurable Xobs P) (hR : AEMeasurable R Q)
    (hAC : P.map Xobs≪Q.map R) {Good : A→Prop} (hGood : ∀ᵐ a∂Q,Good a) :
    ∀ᵐ ω∂P,∃ a,Good a ∧ R a=Xobs ω := by
  let r := hR.mk R
  have hr : Measurable r := hR.measurable_mk
  let E (x : X) := ∃ a,Good a ∧ R a=x
  have hE : ∀ᵐ a∂Q,E (r a) := by
    filter_upwards [hGood,hR.ae_eq_mk] with a ha he
    exact ⟨a,ha,he⟩
  have hE' := ae_map_pred_standard hr hE
  have heMap : Q.map R=Q.map r := Measure.map_congr hR.ae_eq_mk
  rw [←heMap] at hE'
  exact ae_of_ae_map hX (hAC.ae_le hE')

/-- Two separate coupled experiments may be compared on the event that
their actual reads agree. Neither original pair of samples is assumed
conditionally independent. The conclusions are on the original P. -/
theorem ae_two_completions {Ω A B X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace X] [MeasurableEq X]
    {P : Measure Ω} {Q₁ : Measure A} {Q₂ : Measure B} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {X₁ X₂ : Ω→X} {R₁ : A→X} {R₂ : B→X}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hR₁ : AEMeasurable R₁ Q₁) (hR₂ : AEMeasurable R₂ Q₂)
    (hAC₁ : P.map X₁≪Q₁.map R₁) (hAC₂ : P.map X₂≪Q₂.map R₂)
    {Good₁ : A→Prop} {Good₂ : B→Prop}
    (hGood₁ : ∀ᵐ a∂Q₁,Good₁ a) (hGood₂ : ∀ᵐ b∂Q₂,Good₂ b) :
    ∀ᵐ ω∂P,X₁ ω=X₂ ω→∃ a b,Good₁ a ∧ Good₂ b ∧ R₁ a=X₁ ω ∧ R₂ b=X₂ ω ∧ R₁ a=R₂ b := by
  filter_upwards [ae_completion_of_ac hX₁ hR₁ hAC₁ hGood₁,ae_completion_of_ac hX₂ hR₂ hAC₂ hGood₂] with ω ⟨a,ha,hea⟩ ⟨b,hb,heb⟩ he
  exact ⟨a,b,ha,hb,hea,heb,hea.trans (he.trans heb.symm)⟩

/-- A predetermined countable list of valid gate experiments carries
its per-gate arbitrary typical predicate before restriction to the
observed law. This avoids intersecting uncountably many conull tests. -/
theorem ae_typical_gate_completions {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableEq X]
    {P : Measure Ω} {k : ℝ} {g : ℕ→GatePair} (hg : ∀ n,(g n).valid k)
    (T : GatePair→Set HField) (hT : Typical k T)
    (E : ℕ→Set Ω) (Xobs : ℕ→Ω→X) (R : ℕ→HField→X)
    (hProb : ∀ n,IsProbabilityMeasure (g n).steps.law)
    (hX : ∀ n,AEMeasurable (Xobs n) (P.restrict (E n)))
    (hR : ∀ n,AEMeasurable (R n) (g n).steps.law)
    (hAC : ∀ n,(P.restrict (E n)).map (Xobs n)≪(g n).steps.law.map (R n))
    (hE : ∀ n,MeasurableSet (E n)) :
    ∀ᵐ ω∂P,∀ n,ω∈E n→∃ H',H'∈T (g n) ∧ R n H'=Xobs n ω := by
  apply ae_all_iff.2
  intro n
  letI : IsProbabilityMeasure (g n).steps.law := hProb n
  exact (ae_restrict_iff' (hE n)).1 (ae_completion_of_ac (hX n) (hR n) (hAC n) (hT _ (hg n)))

end IGBlueprint.Lib.N27_5Completion

#print axioms IGBlueprint.Lib.N27_5Completion.ae_completion_of_ac
#print axioms IGBlueprint.Lib.N27_5Completion.ae_two_completions
#print axioms IGBlueprint.Lib.N27_5Completion.ae_typical_gate_completions
