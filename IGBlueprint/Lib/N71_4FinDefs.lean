import IGBlueprint.S71SummaryData
import IGBlueprint.Lib.N40_4FinOrd

/-!
# Node 71.4, "Incorrect conical angles at eight": the statement and its steps

The steps, each of which stands alone: * `SeedStep`: the seed is a sector at eight and its angular period is `4 * π`. * `OrderStep`: for a
sector, the origin line of an angle `θ` strictly between `3π/2` and `π/2` plus one period is above the upper wall and below the next sheet
of the lower wall, and it has no arc in common with either of them (29.2 and 29.1). * `EnterStep` (deterministic): such a line enters the
open region between the two others arbitrarily far to the left.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N71_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N40_3Fin (wl)

/-- The statement of node 71.4. -/
def Statement : Prop :=
    let p := doublePeriodSeed
    ∀ᵐ x ∂wpField p.r,
      let d := sectorWalls p x.rep
      let b := wallLines p d
      let L := sheets p (π/2) d.1 1
      let V := b.2.gapRegion L
      ∀ θ ∈ ({7*π/2,4*π} : Set ℝ), ∀ s : ℝ, ∃ z ∈ V,
        z.re < s ∧ z ∈ range (sheets p θ (originRay p θ x.rep).sequence 0).pos

/-- No arc of `x` lies on `f`. -/
def NoArc (x f : ℝ → ℂ) : Prop := ∀ u v, u < v → ¬ x '' Icc u v ⊆ range f

/-- The line `x` is between the lines `f` and `g` and has no arc on them. -/
structure Mid (f x g : ℝ → ℂ) : Prop where
  lo : ProperLine f
  mid : ProperLine x
  up : ProperLine g
  above : Below f x
  below : Below x g
  offLo : NoArc x f
  offUp : NoArc x g

/-- **Step 1. The seed.** -/
def SeedStep : Prop := doublePeriodSeed.sector 8 ∧ doublePeriodSeed.r / doublePeriodSeed.σ = 4 * π

/-- **Step 2. The order in the complementary sector.** -/
def OrderStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → ∀ θ : ℝ, 3*π/2 < θ → θ < π/2 + p.r / p.σ →
  ∀ᵐ x ∂wpField p.r, Mid (wl p (3*π/2) x.rep) (wl p θ x.rep) (sheets p (π/2) (sectorWalls p x.rep).1 1).pos

/-- **Step 3. A line between two others enters the open region far to the left.** -/
def EnterStep : Prop := ∀ f x g : ℝ → ℂ, Mid f x g → ∀ s : ℝ, ∃ t, x t ∈ upSet f ∩ downSet g ∧ (x t).re < s

/-- **The assembly.** -/
theorem of_steps (h1 : SeedStep) (h2 : OrderStep) (h3 : EnterStep) : Statement := by
  obtain ⟨hp, hT⟩ := h1
  have hπ := Real.pi_pos
  have key : ∀ θ : ℝ, 3*π/2 < θ → θ < 9*π/2 → ∀ᵐ x ∂wpField doublePeriodSeed.r,
      Mid (wl doublePeriodSeed (3*π/2) x.rep) (wl doublePeriodSeed θ x.rep)
        (sheets doublePeriodSeed (π/2) (sectorWalls doublePeriodSeed x.rep).1 1).pos :=
    fun θ a b => h2 8 _ hp θ a (by rw [hT]; linarith)
  show ∀ᵐ x ∂wpField doublePeriodSeed.r, _
  filter_upwards [key (7*π/2) (by linarith) (by linarith), key (4*π) (by linarith) (by linarith)] with x a1 a2
  intro θ hθ s
  have h : Mid (wl doublePeriodSeed (3*π/2) x.rep) (wl doublePeriodSeed θ x.rep)
      (sheets doublePeriodSeed (π/2) (sectorWalls doublePeriodSeed x.rep).1 1).pos := by
    rcases hθ with rfl | rfl
    · exact a1
    · exact a2
  obtain ⟨t, ht, hs⟩ := h3 _ _ _ h s
  exact ⟨_, ht, hs, t, rfl⟩

end IGBlueprint.Lib.N71_4Fin
