import IGBlueprint.Lib.N78_MucSuc
import IGBlueprint.Lib.N78_2Words

/-!
# Node 78.1: `pair_success`

The two paths of a success form good pairs. The held side has a marked cut wherever success has positive probability (`held_marked`, from
`seen_success_of` and the identity of masses in `MovingLaw`); there `FlowPart` says that almost surely the two paths are ordered, and two ordered
paths do not meet the pole (`Root782.ordered_no_pole`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxp

open IGBlueprint IGBlueprint.E3

variable {p : PairParameters}

/-- **What holds for the seen part of a success holds on the held side where success has positive probability.** -/
theorem held_of_seen {R : Measure OuterTrial} {j : Bool} {ρ : Measure Seen} {κ : AnnularCut × Curve → Measure Curve} (hML : MovingLaw p R j ρ κ)
    {Q : Seen → Prop} (hQ : ∀ᵐ z ∂(onSuccess R).map (seenOf j), Q z) : ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → Q z := by
  have := hML.1
  have hproj : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  set g : Seen → ℝ≥0∞ := fun z => κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) with hg
  have hgm : AEMeasurable g ρ := by
    have h := (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hML.2.2.1
    refine (h.comp_measurable hproj).congr (Eventually.of_forall fun z => ?_)
    simp [hg, Function.comp]
  have hseen : (onSuccess R).map (seenOf j) = ρ.withDensity g := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply (measurable_seenOf j) hA, withDensity_apply _ hA, onSuccess, Measure.restrict_apply ((measurable_seenOf j) hA)]
    have h := hML.2.2.2.1 A univ hA MeasurableSet.univ
    simp only [mem_univ, and_true, univ_inter] at h
    exact h
  exact ((ae_withDensity_iff' hgm).1 (hseen ▸ hQ)).mono fun z h h0 => h h0.ne'

end IGBlueprint.Lib.N78_Mxp

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_Mxp

variable (p : PairParameters) (P : Measure DirectedPair)

/-- **The two paths of a success form good pairs.** -/
theorem pair_success (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2),
      z.1.marked ∧ z.1.ordered (pairAt j z.2.2 B) ∧ pole ∉ (pairAt j z.2.2 B).1.trace ∧
        pole ∉ (pairAt j z.2.2 B).2.trace := by
  have _ := hu; have _ := hm; have _ := ht
  have hproj : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  filter_upwards [held_of_seen hML (seen_success_of hp hP hJ S hae j), ae_of_ae_map hproj.aemeasurable hML.2.2.2.2] with z h1 h2 h0
  filter_upwards [(h2 h0).2.2.2] with B hB
  have o : z.1.ordered (pairAt j z.2.2 B) := by
    cases j <;> simpa [pairAt] using hB
  exact ⟨(h1 h0).1, o, Root782.ordered_no_pole _ _ o⟩

end IGBlueprint.E3
