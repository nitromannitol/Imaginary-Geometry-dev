import IGBlueprint.Lib.N78_MuaAsm
import IGBlueprint.Lib.N78_MuaHrm

/-!
# Node 78.1, `heldValue_unique` and `held_harmonic`: the end

`SideLowerStep` and `SideSameStep` are `side_lower` and `side_same` of `HeldRoot.lean` (commit 43f34445) of the other group. `turnStep_of`: they give
`TurnStep`; the proof is taken over from there. `heldValue_unique_of`, `held_harmonic_of_clean`: the two statements for one held path whose pockets are clean on
the bank (`CleanBank`, the clause which the words of `Pocket` lack).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd
open IGBlueprint.E3 (HeldPath HeldValueAt HeldTurn SecantTurn ChartTurn SideChart SideReached HeldCross heldDomain heldValue)

/-- `side_lower`: only the lower lift can carry an arc of the positive side. -/
def SideLowerStep : Prop := ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → ∀ D ∈ I.disks A second,
  ∀ E : Curve, (E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) → ∀ x : ℝ, 0 < x → (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) →
    E = (I.pieces A second).1

/-- `side_same`: the direction `α ∘ Φ⁻¹` is one function on the chamber. -/
def SideSameStep : Prop := ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → ∀ D ∈ I.disks A second,
  ∀ (Φ Φ' : ℂ → ℂ) (α α' : ℂ → ℝ), SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ α →
    SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ' α' →
      ∀ ζ ∈ QuantumZipper.H, α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)) = α' (invFunOn Φ' QuantumZipper.H (localCoord D.chart ζ))

/-- The turn read from the secants of the lower lift is unique (`N78_MytSec.secantStep`). -/
def SecantStep : Prop := ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → ∀ D ∈ I.disks A second,
  ∀ τ τ' : ℂ → ℝ, SecantTurn I (I.pieces A second).1 D τ → SecantTurn I (I.pieces A second).1 D τ' → EqOn τ τ' QuantumZipper.H

theorem real_neBot (x : ℝ) : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [this]
  simp

/-- `ChartTurn.sideReached` of `HeldMean.lean` (commit 43f34445). -/
theorem chartTurn_reached {I : AnnularCut} {B C : Curve} {D : Chamber} {τ : ℂ → ℝ} (h : ChartTurn I B C D τ) : SideReached I B C D := by
  obtain ⟨-, E, hE, harc, Φ, α, ⟨hconf, -, -, ⟨ξ, y, hy, hlim⟩, -⟩, -⟩ := h
  refine ⟨E, hE, harc, y, hy, ?_⟩
  have := real_neBot ξ
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ζ hζ => ?_)
  exact hconf.image_eq ▸ mem_image_of_mem Φ hζ

/-- `turn_unique` and `heldTurn_unique` of `HeldRoot.lean` (commit 43f34445). -/
theorem turnStep_of (hl : SideLowerStep) (hs : SideSameStep) (hu : SecantStep) : TurnStep := by
  intro I hI A second hA D hD τ τ' h h'
  rcases h with h | ⟨hn, h⟩ | ⟨hn, hm, h⟩ <;> rcases h' with h' | ⟨hn', h'⟩ | ⟨hn', hm', h'⟩
  · obtain ⟨hτ, E, hE, ⟨x, hx, harc⟩, Φ, α, hS, hall⟩ := h
    obtain ⟨hτ', E', hE', ⟨x', hx', harc'⟩, Φ', α', hS', hall'⟩ := h'
    obtain rfl := hl I hI A second hA D hD E hE x hx harc
    obtain rfl := hl I hI A second hA D hD E' hE' x' hx' harc'
    obtain ⟨k, hk⟩ := lift_sub_const hτ hτ'
    have h1 := hall x hx harc
    have h1' := hall' x hx harc
    have h2 : ∀ᶠ ζ in 𝓝[QuantumZipper.H] (x : ℂ),
        τ' ζ - α' (invFunOn Φ' QuantumZipper.H (localCoord D.chart ζ)) -
          (τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ))) = k * (2 * π) := by
      refine eventually_nhdsWithin_of_forall fun ζ hζ => ?_
      rw [hk ζ hζ, hs I hI A second hA D hD Φ Φ' α α' hS hS' ζ hζ]
      ring
    have := real_neBot x
    have h3 := (h1'.sub h1).congr' h2
    have h4 : (k : ℝ) * (2 * π) = 0 - 0 := tendsto_nhds_unique tendsto_const_nhds h3
    intro ζ hζ
    rw [hk ζ hζ, h4]
    ring
  · exact (hn' (chartTurn_reached h)).elim
  · exact (hn' (chartTurn_reached h)).elim
  · exact (hn (chartTurn_reached h')).elim
  · exact pocketTurn_unique I D τ τ' h h'
  · exact (hm' h.2.1).elim
  · exact (hn (chartTurn_reached h')).elim
  · exact (hm h'.2.1).elim
  · exact hu I hI A second hA D hD τ τ' h h'

/-- **`heldValue_unique`** (43f34445, l. 106) for a held path with clean pockets. -/
theorem heldValue_unique_of (hl : SideLowerStep) (hs : SideSameStep) (hu : SecantStep) (hL : LastStep) (p : PairParameters) (hp : p.good) (I : AnnularCut)
    (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second) (hc : second = false → CleanBank I A) (x : ℂ) (y y' : ℝ)
    (h : HeldValueAt p I A second x y) (h' : HeldValueAt p I A second x y') : y = y' :=
  valueUnique_of (turnStep_of hl hs hu) hL hp hI hA hc x y y' h h'

/-- **`held_harmonic`** (43f34445, l. 2262) for a held path with clean pockets. -/
theorem held_harmonic_of_clean (hl : SideLowerStep) (hs : SideSameStep) (hu : SecantStep) (hL : LastStep) (p : PairParameters) (hp : p.good) (I : AnnularCut)
    (hI : I.marked) (j : Bool) (F A : Curve) (hA : HeldCross I j F A) (hc : (!j) = false → CleanBank I A) (o : OuterObservation) :
    Harmonic (heldDomain (o, I, F)) (heldValue p I A (!j)) :=
  held_harmonic_of hI j F (valueUnique_of (turnStep_of hl hs hu) hL hp hI hA.1 hc) hA o

end IGBlueprint.Lib.N78_Mua
