import IGBlueprint.Lib.N14_1FinTrcRomDefs
import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.S2_N11_4Repaired

/-!
# Node 11.3 with the repaired clause for the room after a rear segment: the texts

`BoxData.openRouteU` is `BoxData.openRoute` with `beyondU` in place of `Tube.beyond`; `departuresWU` and `N11_3WU` are `departuresW`
(`N11_4GateDefs`) and `N11_3WR` (`S2_WallChangeB`) with it. This file lies below `S2_N11_4Frames` and `S2_N11_4TransitionW`, so that
they can import it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

open Lib.N14_1FinTrcRom (beyondU)

/-- `BoxData.openRoute` for the stages which occur. -/
def BoxData.openRouteU (F : BoxData) (A : Comparison 1) (r : Side → ℝ) (δ : ℝ) (c : Curve) : Prop :=
  ∀ u, F.rear u → F.segment u = c → beyondU F.outer A.alt.d.reverse (r ∘ Side.opp) δ u

namespace Lib.N11_3Rmu

open IGBlueprint.Lib.N11_4

/-- `departuresW` with the repaired clause. -/
def departuresWU (F : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H p M : ℝ) :=
  IsFiniteMeasure (F.base k) ∧
  ∃ (E : ChordData → Curve → Measure OutsideAux)
    (g : Comparison 1 → BoxRecord → ℝ) (ok : Comparison 1 → Set BoxRecord),
    (∀ A, departureW F A r N B δ H →
      Measurable (E A.alt.d) ∧ Measurable (g A) ∧
      (∀ᵐ c ∂F.base k, E A.alt.d c univ ≤ 1 ∧
        (F.openRouteU A r δ c → p ≤ (E A.alt.d c).real univ)) ∧
      (∀ᵐ x ∂F.ambient k A E, x ∈ ok A ∧ F.admitted x) ∧
      (∀ x ∈ ok A, |g A x| ≤ M) ∧
      F.restores k A (weight (F.ambient k A E) (Real.exp ∘ g A))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, departureW F A r N B δ H → departureW F D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R → ∀ x ∈ ok A ∩ ok D, |g A x - g D x| < ε

/-- `N11_3WR` with `departuresWU` in place of `departuresW`. -/
def N11_3WU : Prop :=
  ∀ (k δ B H : ℝ), ordinary k → 0 < δ → 0 < B → 0 < H →
    ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) → ∀ (F : BoxData), N11_4R.boxValid F N H →
    F.fixed.launch ∉ F.box.w →
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      arrivalsW F k r N B δ H p M ∧ departuresWU F k r N B δ H p M

theorem beyondU_of_beyond (T : Tube) (d : ChordData) (r : Side → ℝ) (δ : ℝ) (c : Curve) (h : T.beyond d r δ c) :
    beyondU T d r δ c := fun a t _ h1 h2 => h a t h1 h2

theorem openRouteU_of {F : BoxData} {A : Comparison 1} {r : Side → ℝ} {δ : ℝ} {c : Curve} (h : F.openRoute A r δ c) :
    F.openRouteU A r δ c := fun u h1 h2 => beyondU_of_beyond _ _ _ _ _ (h u h1 h2)

/-- The repaired departures contain the ones of `N11_4GateDefs`. -/
theorem departuresW_of_U {F : BoxData} {k : ℝ} {r : Side → ℝ} {N : ℕ} {B δ H p M : ℝ} (h : departuresWU F k r N B δ H p M) :
    departuresW F k r N B δ H p M := by
  obtain ⟨h0, E, g, ok, h1, h2⟩ := h
  refine ⟨h0, E, g, ok, fun A hA => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := h1 A hA
  exact ⟨a1, a2, a3.mono fun c hc => ⟨hc.1, fun ho => hc.2 (openRouteU_of ho)⟩, a4⟩

end Lib.N11_3Rmu
end IGBlueprint
