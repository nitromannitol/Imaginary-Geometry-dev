import IGBlueprint.Lib.N11_4SscAsm

/-! # Node 11.4, `PocketStep`: the cut of `PinStep`

`Pin` (what is seen from the gate `0` after the first stroke touches the whole path only in the path so far and in the stroke) follows from two parts:
* `SepStep`, plane topology for one stroke: the path so far and a stroke which stops at the flank cut the lane; no connected set off them joins the closure of the
  seen part to the goal side (the far end of the lane, or the flank beyond the end of the stroke);
* `RestStep`, the bookkeeping of the whole path: a stroke which stops at the gate of the other end is the end of the arc, and every later point of the path is
  joined to the goal side off the path so far and the stroke. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open Strand (Based)

variable {A : Scheme}

/-- The set `S` reaches the goal side: the far end of the lane is in its closure, or it contains a point of the flank after the end of the stroke, on the clock of the flank. -/
def Far (Φ : Strand A) (z : Pt) (σ : Curve) (S : Set Sph) : Prop :=
  Φ.a.turn pole ∈ closure S ∨ ∃ t₀ ∈ unitInterval, ∃ t₁ ∈ unitInterval, (Φ.a.outward (flk Φ z.x z.y Φ.s)).run t₀ = σ.finish ∧ t₀ < t₁ ∧
    (Φ.a.outward (flk Φ z.x z.y Φ.s)).run t₁ ∈ S

/-- **Separation by the first stroke** (plane topology). -/
def SepStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ H : ℝ), ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ z, Ready Φ N₀ B₀ z → z.μ = .fresh → ∀ σ, Stroke Φ z σ → σ.finish ∉ Φ.V Φ.b → ∀ g, Seat Φ H z 0 g → ∀ r : ℝ, 0 < r →
        ∀ φ V, N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V → z.d.region ⊆ V →
        ∀ S : Set Sph, IsPreconnected S → S ⊆ closure V → Disjoint S (z.P.trace ∪ σ.trace) →
          (S ∩ closure (seenOf (z.d.region \ σ.trace) (g rCenter) r)).Nonempty → ¬Far Φ z σ S

/-- **The rest of the path is on the goal side** (bookkeeping of the whole path). -/
def RestStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ z m, Ready Φ N₀ B₀ z → Over Φ z.y z.u m → Ended Φ N₀ B₀ z m → z.μ = .fresh →
        ∀ σ, Stroke Φ z σ → (z.m.join σ).Prefix m → ∀ y ∈ (way z.u m).trace, y ∉ z.P.trace ∪ σ.trace →
          σ.finish ∉ Φ.V Φ.b ∧ ∀ φ V, N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V → z.d.region ⊆ V →
            ∃ S : Set Sph, IsPreconnected S ∧ y ∈ S ∧ S ⊆ closure V ∧ Disjoint S (z.P.trace ∪ σ.trace) ∧ Far Φ z σ S

/-- **The cut of `PinStep`.** -/
theorem pinStep_of {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (hS : SepStep Adm i k p) (hR : RestStep Adm i k p) :
    PinStep Adm i k p := by
  filter_upwards [hS, hR] with L hL hL' A hA J₀ J₁ h₀ h₁ s N₀ B₀ H
  obtain ⟨D1, q1⟩ := hL A hA J₀ J₁ h₀ h₁ s N₀ B₀ H
  obtain ⟨D2, q2⟩ := hL' A hA J₀ J₁ h₀ h₁ s N₀ B₀
  refine ⟨max D1 D2, fun C D D₀ D₁ hΦ z m h o en f σ hs hp g S r hr y hy => ?_⟩
  by_contra hn
  obtain ⟨b, a1⟩ := q2 C D D₀ D₁ (ok_mono hΦ (le_max_right _ _)) z m h o en f σ hs hp y hy.2 hn
  obtain ⟨φ, V, hL2, -, hV⟩ := h.lane
  obtain ⟨S', a1, a2, a3, a4, a5⟩ := a1 φ V (by simpa only [wal_eq] using hL2) hV
  exact q1 C D D₀ D₁ (ok_mono hΦ (le_max_left _ _)) z h f σ hs b g S r hr φ V (by simpa only [wal_eq] using hL2) hV S' a1 a3 a4 ⟨y, a2, hy.1⟩ a5

/-- **`SepStep` and `RestStep` give `PocketStepW`.** -/
theorem pocketStepW_of_cut {Adm : Profile → ℝ → Scheme → Prop} (hv : ∀ p L A, Adm p L A → ∀ e, (A e).valid p e L) {i : Bool} {k : ℝ} {p : Profile}
    (hS : SepStep Adm i k p) (hR : RestStep Adm i k p) : PocketStepW Adm i k p :=
  pocketStepW_of hv (pinStep_of hS hR)

/-- The same for the schemes of the theorem. -/
theorem pocketStepW_used {i : Bool} {k : ℝ} {p : Profile} (hS : SepStep N11_4Gek.AdmUsedK i k p) (hR : RestStep N11_4Gek.AdmUsedK i k p) :
    PocketStepW N11_4Gek.AdmUsedK i k p :=
  pocketStepW_of_cut (fun _ _ _ h => h.used.1.redraw.1) hS hR

end IGBlueprint.Lib.N11_4Ssn
