import IGBlueprint.Lib.Stm54_3
import IGBlueprint.S54SourceData
import IGBlueprint.Lib.N54_2Fin
import IGBlueprint.Lib.N40_3FinWall

/-!
# Node 54.3: the steps, and the statement from them

The lower wall is the ray of angle `π/2`, the upper wall that of angle `3π/2`. Write `M` for the number `sourceMax`.

`Extreme`: the ray meets its translate by `M - 1` turns and does not meet the translate by `M` turns.
`Hits`: with positive probability the upper wall meets the translate of the lower wall by `M` turns.
`ZeroOne`: such a contact of two rays over one field exists almost surely or almost never.
`WallSmp`: the walls of the statement are samples over one field.
`n54_3_from`: the statement from these steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N54_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N54_2Fin (Meet Folds)

/-- The parameters of the statement. -/
structure Fits (p : Seed) : Prop where
  good : p.good
  lt : p.q < 4
  low : π * p.σ < p.r
  high : p.r < 2 * lp p.q
  next : sourceMax p.q p.r * p.r - π * p.σ < 2 * lp p.q

/-- **Step 1.** -/
def Extreme (p : Seed) : Prop := ∀ m : ℕ, sourceMax p.q p.r = m + 1 →
  1 ≤ m ∧ (∀ᵐ e ∂p.rayLaw, Folds e m) ∧ ∀ᵐ e ∂p.rayLaw, ¬ Folds e (m + 1)

/-- **Step 2.** -/
def Hits (p : Seed) : Prop := ∀ (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray), N54_2Fin.Frame p Φ S →
  ¬ ∀ᵐ h ∂plaw p, ¬ Meet (lf p S h (3*π/2) 0) (lf p S h (π/2) (sourceMax p.q p.r))

/-- **Step 3.** -/
def ZeroOne (p : Seed) : Prop := ∀ (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray), N54_2Fin.Frame p Φ S →
  ∀ (α β : ℝ) (m : ℤ), ¬ (∀ᵐ h ∂plaw p, ¬ Meet (lf p S h β 0) (lf p S h α m)) →
    ∀ᵐ h ∂plaw p, Meet (lf p S h β 0) (lf p S h α m)

/-- **Step 4.** -/
def WallSmp (p : Seed) : Prop := ∃ (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray), N54_2Fin.Frame p Φ S ∧
  ∀ᵐ h ∂wpField p.r, S (π/2) h.rep = (lowerWall p h.rep).sequence ∧ S (3*π/2) h.rep = (upperWall p h.rep).sequence

/-- **54.3 from the steps.** -/
theorem n54_3_from (h2 : ∀ p : Seed, Fits p → Hits p) (h3 : ∀ p : Seed, p.good → p.q < 4 → ZeroOne p)
    (h4 : ∀ p : Seed, p.good → p.q < 4 → WallSmp p) : IGBlueprint.Lib.Stm.n54_3 := by
  intro p hk hp hr hm
  have hP : period p.q / 2 = π * p.σ := by show 2 * π * chi p.q / 2 = π * chi p.q; ring
  rw [hP] at hr hm
  obtain ⟨Φ, S, F, hW⟩ := h4 p hp hk.2
  filter_upwards [N40_3Fin.of_plaw hp (h3 p hp hk.2 Φ S F (π/2) (3*π/2) _ (h2 p ⟨hp, hk.2, hr.1, hr.2, hm⟩ Φ S F)), hW]
    with h ⟨s, t, hst⟩ hS
  have e1 : (wallLines p (sectorWalls p h.rep)).2.pos = lf p S h.rep (3*π/2) 0 := by unfold lf; rw [hS.2]; rfl
  have e2 : ∀ u, lf p S h.rep (π/2) (sourceMax p.q p.r) u =
      deck (sourceMax p.q p.r) ((wallLines p (sectorWalls p h.rep)).1.pos u) := fun u => by
    have h5 : (wallLines p (sectorWalls p h.rep)).1.pos = lf p S h.rep (π/2) 0 := by unfold lf; rw [hS.1]; rfl
    rw [h5, ← lf_deck, zero_add]
  exact ⟨lf p S h.rep (3*π/2) 0 s, ⟨s, congrFun e1 s⟩, _, ⟨t, rfl⟩, by rw [hst, e2]⟩

end IGBlueprint.Lib.N54_3Fin
