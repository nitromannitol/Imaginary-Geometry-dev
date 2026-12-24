import IGBlueprint.Lib.N77_5FinPrdCor
import IGBlueprint.Lib.N77_5FinPrdCln
import IGBlueprint.Lib.N77_5FinPrdFlwEnds

/-!
# 77.5 at real levels: the parts of the product clause

`AtReal` is `N77_5FinPrd.AtData` with real levels `s`, `t`; `CoreReal`, `CleanReal`, `FirstReal`, `SecondReal`, `GoalReal` are `CoreStep`, `CleanStep`, `FirstLaw`,
`SecondLaw`, `Goal` over it, with the same words. Here the first three are proved. The proofs are those of `N77_5FinPrdCor`, `N77_5FinPrdCln`, `N77_5FinPrdFlwAsm`:
nothing in them uses that the levels are rational.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5Rlv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd

/-- `N77_5FinPrd.AtData` at real levels. -/
def AtReal (Φ : PairParameters → Measure DirectedPair → Curve → Curve → ℤ → Prop) : Prop :=
  ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair), OrderedResampling p P → ∀ (s t : ℝ),
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P →
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P →
    ∀ (K : Kernel Data DirectedPair) [IsMarkovKernel K],
      (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
        (P.restrict {x | singleEnds x.1 s t}).map (fun x => (retainedPair x.1 s t, x)) →
      (∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t), ∀ᵐ x ∂K w,
        keepsStubs w.1 (invertedReverse w.2.1) w.2.2 x) →
      ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t),
        Disjoint (innerFill w.1) (outerFill (invertedReverse w.2.1)) →
          Φ p (K w) w.1 (invertedReverse w.2.1) w.2.2

/-- 1. Cores. -/
def CoreReal : Prop :=
  AtReal fun _ μ A D j => ∀ᵐ x ∂μ, ∀ B C, ribbonPair B C A D j →
    (B.confined (mid A D x.1) ↔ mid A D x.1 ∈ core B) ∧
      (C.confined (x.2.outerPart C.entry C.exit) ↔ x.2.outerPart C.entry C.exit ∈ core C)

/-- 3. Clean. -/
def CleanReal : Prop :=
  AtReal fun _ μ A D j => ∀ᵐ x ∂μ, ∀ B C, ribbonPair B C A D j →
    B.confined (mid A D x.1) → C.confined (x.2.outerPart C.entry C.exit) →
      (mid A D x.1).openTrace ⊆ B.outer ∧ Disjoint x.2.trace B.outer

/-- 4. Law given the first path. -/
def FirstReal : Prop :=
  AtReal fun p μ A D _ => ∃ (a b : Sph) (Z : Measure (Curve × Curve)), IsFiniteMeasure Z ∧
    Conditional μ Prod.fst Prod.snd fun X M =>
      FreeMid A D X → ∀ l, BigLens A X l →
        lensMap l (pt 0) = a ∧ lensMap l pole = b ∧
          HasLawOn M (cutUp a b) ((inChart (lensMap l) (chordal p.q p.word)).prod Z)

/-- 6. Law given the second path. -/
def SecondReal : Prop :=
  AtReal fun p μ A D _ => Conditional μ Prod.snd (fun x => mid A D x.1) fun Y M =>
    ∀ G f, TipChart A D Y G f →
      Equivalent (M.restrict {m | m.openTrace ⊆ G}) (inChart f (chordal p.q .bare))

/-- The product clause. -/
def GoalReal : Prop :=
  AtReal fun p μ A D j => ∃ Z : Sph → Sph → Measure (Curve × Curve), (∀ a b, IsFiniteMeasure (Z a b)) ∧
    ∀ B C, ribbonPair B C A D j → Positive μ {x | inStubRibbons B C x} →
      Equivalent ((μ.restrict {x | inStubRibbons B C x}).map fun x =>
          (x.1.between B.entry B.exit, x.2.outerPart C.entry C.exit, x.2.pocketPart C.entry C.exit))
        ((B.reference p.q .bare).prod ((C.reference p.q p.word).prod (Z C.entry C.exit)))

theorem core_real : CoreReal := by
  intro p hp P hP s t hm hn K hKm hK hkeep
  filter_upwards [hkeep] with w hw hd
  filter_upwards [hw] with x hx B C hr
  exact ⟨confined_core hr.1 hr.2.2.1.2.1.2.1 (first_mem _ _) (first_mem _ _) (free_first hd hx),
    confined_core hr.2.1 hr.2.2.2.1.2.1.2.1 (last_mem _ _) (first_mem _ _) (free_second hx (last_mem _ _) (first_mem _ _))⟩

open Cln in
theorem clean_real : CleanReal := by
  intro p hp P hP s t hm hn K hKm hK hkeep
  have hnull := null_event p hp P hP (fun X => retainedPair X s t) {X | singleEnds X s t} hm hn K hK
  filter_upwards [hkeep, hnull] with w hw hw' hd
  by_cases hex : ∃ B C, ribbonPair B C w.1 (invertedReverse w.2.1) w.2.2
  swap
  · exact Eventually.of_forall fun x B C hr => absurd ⟨B, C, hr⟩ hex
  obtain ⟨B₀, C₀, h₀⟩ := hex
  -- for a fixed point the event has probability one
  have good : ∀ c : Sph, ∀ᵐ x ∂K w, orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x →
      Good c (heldLift x.1) (relativeLift (heldLift x.1) x.2) := by
    intro c
    induction c using OnePoint.rec with
    | infty => exact Eventually.of_forall fun x _ z _ h => absurd h (OnePoint.infty_ne_coe _)
    | coe z =>
      by_cases hz : z = 0
      · exact Eventually.of_forall fun x _ z' hz' h => absurd ((OnePoint.coe_injective h).symm.trans hz) hz'
      · filter_upwards [hw' z hz] with x hx ho z' _ h
        obtain rfl : z = z' := OnePoint.coe_injective h
        exact hx ho
  filter_upwards [hw, good C₀.entry, good C₀.exit] with x hx g0 g1 B C hr hBc hCc
  obtain ⟨u0, u1⟩ := ends_unique hd h₀ hr
  have ho := hx.2.2.2.2.2.2.2
  exact clean_of hd hx hr hBc hCc (u0 ▸ g0 ho) (u1 ▸ g1 ho)

open Flw in
theorem first_real : FirstReal := by
  intro p hp P hP s t hm hn K hKm hK hkeep
  have : IsProbabilityMeasure P := hP.1
  have h1 := cond_data P hP.2.2.1 (fun X => retainedPair X s t) {X | singleEnds X s t} hm hn K hK
  filter_upwards [h1, hkeep] with w hw hk hd
  generalize invertedReverse w.2.1 = D at *
  generalize w.1 = A at *
  generalize w.2.2 = j at *
  generalize hμ : K w = μ at *
  have : IsProbabilityMeasure μ := by rw [← hμ]; infer_instance
  obtain ⟨κ, hκ, hκc⟩ := hw
  have hF : ∀ᵐ X ∂μ.map Prod.fst, Fib p A D X (κ X) := by
    filter_upwards [hκc, hκ.2.2.2.1, ae_given hκ (Q := fun X Y => keepsStubs A D j (X, Y)) hk] with X a1 a2 a3
    exact ⟨a2, a1, j, a3.exists⟩
  by_cases hex : ∃ X l, Fib p A D X (κ X) ∧ FreeMid A D X ∧ BigLens A X l
  · obtain ⟨X₀, l₀, f0, m0, b0⟩ := hex
    have := f0.prob
    refine ⟨lensMap l₀ (pt 0), lensMap l₀ pole, (κ X₀).map fun Y => Y.pocketPart (lensMap l₀ (pt 0)) (lensMap l₀ pole), ?_, κ, hκ, ?_⟩
    · infer_instance
    · filter_upwards [hF] with X f1 m1 l b1
      have := f1.prob
      exact law_of endStep restStep moveStep cutStep glueStep hp hd ⟨m1, f1.keep⟩ ⟨m0, f0.keep⟩ f1.comp f0.comp b1 b0 rfl rfl
  · refine ⟨pt 0, pole, 0, inferInstance, κ, hκ, ?_⟩
    filter_upwards [hF] with X f1 m1 l b1
    exact absurd ⟨X, l, f1, m1, b1⟩ hex

end IGBlueprint.Lib.N77_5Rlv
