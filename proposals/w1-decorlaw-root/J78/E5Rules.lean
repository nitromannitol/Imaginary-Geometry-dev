import IGBlueprint.Lib.N78_1FinHdt
import IGBlueprint.Lib.N78_TrlFin
import J78.E3Words
import IGBlueprint.Lib.N78_1FinRul

/-! Root of E5 (`IGBlueprint.E3.rules`) of node 78.1: three open pieces and, without further gaps, the statement of `rules`.

Over `PiecesE3` f9dd88be669d: the trial's field is sampled by `δ.field` from the source's uniform number, so `Observed`
no longer forces success to have mass 0 (tasks/78.1/MEMBER-Observed.md, paper). No statement here changed in text.
By w1.

* `held_rules` (deep): given the cut and ONE crossing, the other crossing has the law of `crossingKernel`. This is the end
  of the proof of lem:annobserver (IG.tex, "This proves both normalized conditional laws") with sec:twoannular:
  independent chordal flow lines in the chambers, the terminal chamber, the ordering and the first match. 27.1, 27.3-27.5,
  28.3, 4.1, 4.5, 4.6.
* `held_determines` (elementary): each crossing is a measurable function `h` of the cut and its full path (the lift of the
  cut piece which starts at the mark); the FIRST path is in turn a function `g` of the cut and its crossing (stub, crossing,
  tail of the outer line); the cut and the two crossings are a crossing. On success these are `OuterTrial.success`.
* `inner_independent`: the second path is NOT a function of the cut and its crossing: before the mark `O` it has chords
  inside the filled stub `K`. lem:singlestub: given the first path they are independent chords whose law depends only on the
  retained segment; lem:annobserver: "no successful observation enters an enclosed disk of K, so its independent q
  coordinate integrates to one". So holding the whole second path says no more about the first crossing.

The first clause of `rules` (the two rules given the data) is disintegration of `held_rules`: nothing is needed about
uniqueness of `crossingKernel`. The other two clauses are `held_rules` with the condition replaced, by `held_determines`
for the first path and by `inner_independent` for the second.
Statements are for the success law `M`; if success has mass 0 then `M = 0` and the pieces are empty. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P J : Measure DirectedPair)

/-- E5, the deep part. -/
theorem held_rules (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (j : Bool) :
    Conditional (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, pr x.crossing j)) (fun x => pr x.crossing (!j))
      (fun z N => z.1.crossingKernel p z.2 (!j) N) := by
  sorry

/-- E5, the elementary part. -/
theorem held_determines_of_meas (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (e : Exp) (S : Source p J e) (D : ℝ) :
    let M := normalize (onSuccess (S.R δ u D))
    (∀ᵐ z ∂M.map (fun x => (x.data, x.crossing)), z.1.crossing z.2) ∧
    (∀ j : Bool, ∃ h : AnnularCut × Curve → Curve, Measurable h ∧
      (∀ᵐ x ∂M, h (x.data, pr x.full j) = pr x.crossing j) ∧
      ∀ᵐ z ∂M.map (fun x => (x.data, pr x.full j)), logCrossing z.1 j z.2 (h z)) ∧
    ∃ g : AnnularCut × Curve → Curve, Measurable g ∧ ∀ᵐ x ∂M, g (x.data, x.crossing.1) = x.full.1 := by
  have hT := trial_measurable p P J hp hP u hu hJ e S δ hm hf D
  have hac : normalize (onSuccess (S.R δ u D)) ≪ onSuccess (S.R δ u D) := Measure.smul_absolutelyContinuous
  have hmap : ∀ {Z : Type} [MeasurableSpace Z] {a : OuterTrial → Z}, Measurable a →
      (normalize (onSuccess (S.R δ u D))).map a ≪ (onSuccess (S.R δ u D)).map a := fun ha => hac.map ha
  refine ⟨(hmap (measurable_trial_data.prodMk measurable_trial_crossing)).ae_le (crossing_law hp hP hJ S hT), fun j => ?_, ?_⟩
  · obtain ⟨h, h1, h2, h3⟩ := path_reader hp hP hJ S hT j
    exact ⟨h, h1, hac.ae_le h2, (hmap (measurable_trial_data.prodMk ((measurable_pr j).comp measurable_trial_full))).ae_le h3⟩
  · obtain ⟨g, h1, h2⟩ := first_reader hp hP hJ S hT
    exact ⟨g, h1, hac.ae_le h2⟩

/-- `held_determines_of_meas` with `Observed`, as `rules_of_pieces` calls it. -/
theorem held_determines (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) :
    let M := normalize (onSuccess (S.R δ u D))
    (∀ᵐ z ∂M.map (fun x => (x.data, x.crossing)), z.1.crossing z.2) ∧
    (∀ j : Bool, ∃ h : AnnularCut × Curve → Curve, Measurable h ∧
      (∀ᵐ x ∂M, h (x.data, pr x.full j) = pr x.crossing j) ∧
      ∀ᵐ z ∂M.map (fun x => (x.data, pr x.full j)), logCrossing z.1 j z.2 (h z)) ∧
    ∃ g : AnnularCut × Curve → Curve, Measurable g ∧ ∀ᵐ x ∂M, g (x.data, x.crossing.1) = x.full.1 :=
  held_determines_of_meas p P J hp hP u hu hJ δ hδ.measurable hδ.field_measurable e S D

/-- E5, the chords of the second path inside the filled stub. -/
theorem inner_independent (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (h : AnnularCut × Curve → Curve) (hh : Measurable h)
    (hae : ∀ᵐ x ∂normalize (onSuccess (S.R δ u D)), h (x.data, x.full.2) = x.crossing.2)
    (K : AnnularCut × Curve → Measure Curve)
    (hK : Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.crossing.2)) (fun x => x.crossing.1) K) :
    Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z => K (z.1, h z)) := by
  sorry

/-! ### Measure theory (proved) -/

section Glue

variable {Ω Z A B : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]





end Glue

/-! ### The statement of `rules` -/


#print axioms rules_of_pieces

end IGBlueprint.E3
