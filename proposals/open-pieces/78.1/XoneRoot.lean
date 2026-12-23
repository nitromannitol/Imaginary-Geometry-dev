import IGBlueprint.Lib.N77_2FinSec
import IGBlueprint.Lib.N77_2FinPrc
import IGBlueprint.Lib.N78_TipSingle
import IGBlueprint.Lib.N38_6FinOccB
import IGBlueprint.Lib.N77_1FinHeld
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N77_1FinPairMea
import IGBlueprint.Lib.N77_1FinMixAsm

/-!
# The later visits of the tip of the first curve (IG.tex, single tips): root

`time_change` and `once` are proved: the lift `b` of the first curve between the lifts of the second is
injective, so a later visit of a tip is a visit a nonzero number of turns away. `xoneFibre` follows from
the one remaining statement, `step`: for almost every time such a visit is pinched.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N78_Xone
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin
open ProbabilityTheory

/-- The statement of the node, in the words of the tips file. -/
def XoneFibre (B : Curve) (M : Measure Curve) : Prop :=
  ∀ᵐ A ∂M, ∃ c : ℝ ≃o ℝ,
    (∀ t, (coordinateRay' A).η t = Complex.exp ((relativeLift (heldLift' B) A).pos (c t))) ∧
    ∀ᵐ s ∂(volume : Measure ℝ), ∀ u, s < u → (coordinateRay' A).η u = (coordinateRay' A).η s →
      (relativeLift (heldLift' B) A).pos (c u) ∈ range (heldLift' B).pos ∧
        (relativeLift (heldLift' B) A).pos (c u) - 2 * π * Complex.I ∈ range (heldLift' B).pos

/-- The held lift and its translate both pass through `z`. -/
def Pinched (B : Curve) (z : ℂ) : Prop :=
  z ∈ range (heldLift' B).pos ∧ z - 2 * π * Complex.I ∈ range (heldLift' B).pos

/-- The ray time of the first curve is a change of clock of its lift. -/
theorem time_change (p : PairParameters) (B : Curve) (M : Measure Curve) [IsProbabilityMeasure M]
    (h : pairComponents' p B M) : ∀ᵐ A ∂M, ∃ c : ℝ ≃o ℝ,
      ∀ t, (coordinateRay' A).η t = Complex.exp ((relativeLift (heldLift' B) A).pos (c t)) := by
  have h4 := h.2.2.2
  filter_upwards [h4] with A hA
  have hb := (cuts_of_ordered hA.1).2
  have hl := hA.1.2.1
  obtain ⟨e, cc, he, -, hη, hpe⟩ := stub_of_lift hb hl
  obtain ⟨hEg, hEt, hEp, -⟩ := he.chosen hpe
  have hηe : (coordinateRay' A).η = e.η := eta_unique hEg he.gen hEt he.top (hEp.trans hpe.symm)
  exact ⟨cc, fun t => by rw [hηe, hη]⟩

/-- **Once.** The lift of the first curve between the lifts of the second passes no point twice. -/
theorem once (p : PairParameters) (B : Curve) (M : Measure Curve) [IsProbabilityMeasure M]
    (h : pairComponents' p B M) : ∀ᵐ A ∂M, Function.Injective (relativeLift (heldLift' B) A).pos := by
  filter_upwards [h.2.2.2] with A hA
  exact (core_of_ordered hA.1).lg.inj

/-- **Walls.** Two points of a line between `a` and its translate which differ by `k ≥ 1` turns lie on the
two walls: the lower one on `a`, the upper one on the translate. -/
theorem walls_of_turns {a b : ℝ → ℂ} (h : Core a b) {t t' : ℝ} {k : ℤ} (hk : 1 ≤ k)
    (he : b t' = b t + k * (2 * π * Complex.I)) :
    b t ∈ range a ∧ b t' ∈ range (deck 1 ∘ a) := by
  have ha := h.lf
  have hc := N29_2.properLine_deck ha 1
  have hab : N29_5Fin.Below a (deck 1 ∘ a) := h.lo.trans h.hi
  have hdk : deck k (b t) = b t' := by
    rw [he]
    simp only [deck, fullTurn]
    push_cast
    ring
  have s1 := N29_5Fin.side_deck ha 0 k (b t)
  have s2 := N29_5Fin.side_deck ha (1 - k) k (b t)
  rw [zero_add, N29_5Fin.deck_zero_comp, hdk] at s1
  rw [show (1 : ℤ) - k + k = 1 by ring, hdk] at s2
  have hlow : b t ∉ N29_1.upSet a := fun hz =>
    h.hi.down h.lg t' ((N29_5Fin.below_deck ha hab hk).2 (s1.1.2 hz))
  have hhigh : b t' ∉ N29_1.downSet (deck 1 ∘ a) := fun hz => by
    have h1 := (N29_5Fin.below_deck ha hab (show 1 - k ≤ 0 by omega)).1 (s2.2.1 hz)
    rw [N29_5Fin.deck_zero_comp] at h1
    exact h.lo.up h.lg t h1
  exact ⟨N29_5Fin.mem_range_of_notMem ha hlow (h.lo.up h.lg t),
    N29_5Fin.mem_range_of_notMem hc (h.hi.down h.lg t') hhigh⟩

/-- **Step.** For almost every ray time, a later pass a nonzero number of turns away is pinched. -/
theorem step (p : PairParameters) (hp : p.good) (B : Curve) (M : Measure Curve) [IsProbabilityMeasure M]
    (h : pairComponents' p B M) : ∀ᵐ A ∂M, ∀ c : ℝ ≃o ℝ,
      (∀ t, (coordinateRay' A).η t = Complex.exp ((relativeLift (heldLift' B) A).pos (c t))) →
      ∀ᵐ s ∂(volume : Measure ℝ), ∀ u, s < u → ∀ k : ℤ, k ≠ 0 →
        (relativeLift (heldLift' B) A).pos (c u)
          = (relativeLift (heldLift' B) A).pos (c s) + k * (2 * π * Complex.I) →
        Pinched B ((relativeLift (heldLift' B) A).pos (c u)) := by
  sorry

theorem xoneFibre : ∀ q : PairParameters, q.good → ∀ B M, IsProbabilityMeasure M →
    pairComponents' q.swap B M → XoneFibre B M := by
  intro q hq B M hM h
  have hq' : q.swap.good := by
    obtain ⟨h1, h2⟩ := hq
    refine ⟨h1, ?_⟩
    constructor
    · show 0 < q.r - q.d
      linarith [h2.2]
    · show q.r - q.d < q.r
      linarith [h2.1]
  filter_upwards [time_change q.swap B M h, once q.swap B M h, step q.swap hq' B M h]
    with A ⟨c, hc⟩ h1 h3
  refine ⟨c, hc, ?_⟩
  filter_upwards [h3 c hc] with s hs u hsu he
  rw [hc, hc, Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨k, hk⟩ := he
  change Pinched B _
  by_cases h0 : k = 0
  · rw [h0, Int.cast_zero, zero_mul, add_zero] at hk
    exact absurd (h1 hk) (c.strictMono hsu).ne'
  exact hs u hsu k h0 hk

#print axioms once
#print axioms walls_of_turns
#print axioms xoneFibre

end IGBlueprint.Lib.N78_Xone
