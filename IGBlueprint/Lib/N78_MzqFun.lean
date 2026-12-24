import IGBlueprint.Lib.N77_1FinMixAna

/-!
# Node 78.1, `SeenStep`: an analytic relation with one value for each argument is a Borel function

`Ana.fn`: if `R (y, z)` is a projection of a Borel relation and has at most one `z` for each `y`, then one measurable function on the
whole space has the value `z` whenever `R (y, z)`. No measure is used: two disjoint analytic sets are separated by a Borel set (Souslin).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory TopologicalSpace

namespace IGBlueprint.Lib.N78_Mzq
open N77_1Fin

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

/-- Two analytic predicates which exclude one another are separated by a Borel set. -/
theorem separate [StandardBorelSpace X] {P Q : X → Prop} (hP : Ana P) (hQ : Ana Q) (h : ∀ x, P x → ¬ Q x) :
    ∃ B : Set X, MeasurableSet B ∧ (∀ x, P x → x ∈ B) ∧ ∀ x, Q x → x ∉ B := by
  let _ := upgradeStandardBorel X
  have an : ∀ {P : X → Prop}, Ana P → AnalyticSet {x | P x} := by
    rintro P ⟨Y, i1, i2, B, hB, hP⟩
    have e : {x | P x} = Prod.fst '' {z : X × Y | B z} := by
      ext x
      rw [mem_ofPred_eq, hP]
      exact ⟨fun ⟨y, h⟩ => ⟨(x, y), h, rfl⟩, by rintro ⟨⟨x', y⟩, h, rfl⟩; exact ⟨y, h⟩⟩
    rw [e]
    exact (measurableSet_setOfPred.2 hB).analyticSet_image measurable_fst
  obtain ⟨B, h1, h2, h3⟩ := (an hP).measurablySeparable (an hQ) (disjoint_left.2 fun x hx hx' => h x hx hx')
  exact ⟨B, h3, fun x hx => h1 hx, fun x hx hB => disjoint_left.1 h2 hx hB⟩

/-- **An analytic relation with one value is a measurable function.** -/
theorem fn_of [StandardBorelSpace X] [StandardBorelSpace Z] [Nonempty Z] {R : X × Z → Prop} (h : Ana R)
    (h1 : ∀ x z z', R (x, z) → R (x, z') → z = z') : ∃ V : X → Z, Measurable V ∧ ∀ x z, R (x, z) → V x = z := by
  obtain ⟨f, hf⟩ := MeasureTheory.exists_measurableEmbedding_real Z
  have hq : ∀ q : ℚ, ∃ B : Set X, MeasurableSet B ∧ (∀ x, (∃ z, R (x, z) ∧ (q : ℝ) < f z) → x ∈ B) ∧
      ∀ x, (∃ z, R (x, z) ∧ f z ≤ q) → x ∉ B := fun q =>
    separate (Ana.ex (P := fun w : X × Z => R w ∧ (q : ℝ) < f w.2)
        (h.and (.of_meas (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hf.measurable.comp measurable_snd))))))
      (Ana.ex (P := fun w : X × Z => R w ∧ f w.2 ≤ q)
        (h.and (.of_meas (measurableSet_setOfPred.1 (measurableSet_le (hf.measurable.comp measurable_snd) measurable_const)))))
      fun x ⟨z, hz, l⟩ ⟨z', hz', l'⟩ => absurd (h1 x z z' hz hz' ▸ l) (not_lt.2 l')
  choose B hB hi lo using hq
  classical
  let F : X → EReal := fun x => ⨆ q : ℚ, if x ∈ B q then ((q : ℝ) : EReal) else ⊥
  have hF : Measurable F := .iSup fun q => .ite (hB q) measurable_const measurable_const
  have key : ∀ x z, R (x, z) → F x = (f z : EReal) := by
    intro x z hz
    refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun a ha => ?_)
    · split_ifs with hm
      · refine EReal.coe_le_coe_iff.2 (le_of_not_ge fun l => lo q x ⟨z, hz, l⟩ hm)
      · exact bot_le
    · obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 ha
      refine h1.trans_le (le_iSup_of_le q ?_)
      rw [ite_eq_left (hi q x ⟨z, hz, EReal.coe_lt_coe_iff.1 h2⟩)]
  have he : MeasurableEmbedding fun z => (f z : EReal) := EReal.measurableEmbedding_coe.comp hf
  obtain ⟨g, hg, e⟩ := he.exists_measurable_extend measurable_id fun _ => inferInstance
  exact ⟨g ∘ F, hg.comp hF, fun x z hz => by
    show g (F x) = z
    rw [key x z hz]; exact congrFun e z⟩

end IGBlueprint.Lib.N78_Mzq
end
