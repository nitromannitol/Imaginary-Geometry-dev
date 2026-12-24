import IGBlueprint.Lib.N11_4SdmPar

/-! # Node 11.4, the middle of a walk: `SeenPart` with one more clause in `Over` (text change)

`MatchedW`, `SeenPartW` are `Matched`, `SeenPart` with `(way u m).Simple` as a hypothesis. `Over` has this clause since the text change, so they are the
old statements: `seenPart_of`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open Strand (Based)

variable {A : Scheme}

/-- Where the readings of a state are known. -/
def zone (Φ : Strand A) (z : Pt) : Set Sph := if z.μ = .idle then Φ.a.near (Φ.D / 2) ∪ Φ.b.near (Φ.D / 2) else univ

/-- `Matched` for paths which are simple. -/
def MatchedW (Φ : Strand A) (N₀ : ℕ) (B₀ H R r : ℝ) : Prop :=
  ∀ z z' m m', Ready Φ N₀ B₀ z → Ready Φ N₀ B₀ z' → Over Φ z.y z.u m → Over Φ z'.y z'.u m' →
    (way z.u m).Simple → (way z'.u m').Simple → z.m.Prefix m → z'.m.Prefix m' → z.u = z'.u →
    (Φ.view z.x z.y).2 = (Φ.view z'.x z'.y).2 → Φ.Match R (Φ.view z.x z.y).1 (Φ.view z'.x z'.y).1 (z.u.1.join m) (z.u.1.join m') →
    key Φ z = key Φ z' ∧
    (FirstOf Φ z → FirstOf Φ z' → ∀ j, Act j z → Act j z' → ∀ g, Seat Φ H z j g → Seat Φ H z' j g →
      Twn Φ.k (g rCenter) r z.d (Curve.const z.d.launch) z'.d (Curve.const z'.d.launch)) ∧
    (z.μ = .fresh → z'.μ = .fresh → ∀ σ σ', Stroke Φ z σ → Stroke Φ z' σ' → (z.m.join σ).Prefix m → (z'.m.join σ').Prefix m' →
      ∀ g, Seat Φ H z 0 g → Seat Φ H z' 0 g → Twn Φ.k (g rCenter) r z.d σ z'.d σ') ∧
    ∀ σ σ', LastOf Φ z σ m → LastOf Φ z' σ' m' → ∀ j : Fin 3, j ≠ 0 → ∀ g, Seat Φ H z j g → Seat Φ H z' j g → Twn Φ.k (g rCenter) r z.d σ z'.d σ'

/-- **`SeenPart` for paths which are simple.** -/
def SeenPartW (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ H : ℝ), ∃ Dm : ℝ,
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → Carried Φ N₀ B₀ H) ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → MatchedW Φ N₀ B₀ H R r

/-- `Over` has the clause since the text change, so this is the old statement. -/
theorem seenPart_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (h : SeenPartW Adm i k p) : SeenPart Adm i k p := by
  filter_upwards [h] with L hL A hA J₀ J₁ h₀ h₁ s N₀ B₀ H
  obtain ⟨Dm, h2, h3⟩ := hL A hA J₀ J₁ h₀ h₁ s N₀ B₀ H
  refine ⟨Dm, h2, fun r hr => ?_⟩
  filter_upwards [h3 r hr] with R hR C D D₀ D₁ Φ hΦ hc z z' m m' a a' b1 b2
  first | exact hR C D D₀ D₁ hΦ hc z z' m m' a a' b1 b2 b1.1 b2.1 | exact fun _ _ => hR C D D₀ D₁ hΦ hc z z' m m' a a' b1 b2 b1.1 b2.1

end IGBlueprint.Lib.N11_4Ssn
