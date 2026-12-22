import IGBlueprint.Lib.Stm63_2
import IGBlueprint.Lib.N63_2FinRec
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N36_2FinAsmA

/-!
# Node 63.2: the steps

`Shore a e f L x c r ω`: near the real point `x` the boundary of the chart `f` runs along the passage `a` with the clock `ω`, and the
secant lift of `a` is the lift `L` of the chart plus `c`.

* `RayStep`: the rays of the list are regular, almost surely.
* `WallStep`: the wall of a clean pocket is a shore for every chart lift which reads the native field; the native field fixes the branch.
* `SideStep`: a grounded record at a shore is a signed contact, and the signed height is the native gap.
* `RuleStep`: a signed contact of height zero is matched, almost surely for all pairs of rays at once.

`n63_2_of_steps` is the frozen statement from these steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_2Fin
open IGBlueprint IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N28_2Fin (IsPath)

/-- The boundary of the chart `f` near `x` runs along the passage `a`. -/
structure Shore (a : Passage) (e : Side) (f : SphereMap) (L : ℂ → ℂ → ℝ) (x c r : ℝ) (ω : ℝ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn (fun z : ℂ => localCoord f (x + z)) (base r)
  fin : ∀ z ∈ base r, f (pt (x + z)) = pt (localCoord f (x + z))
  arc : a.localArc (ω 0)
  time : ContinuousOn ω (Ioo (-r) r)
  mono : StrictMonoOn (fun y => e.opp.sign * ω y) (Ioo (-r) r)
  mem : ∀ y ∈ Ioo (-r) r, localCoord f ((x : ℂ) + (y : ℝ)) = a.pos (ω y)
  arg : ∀ y ∈ Ioo (-r) r, ∀ y' ∈ Ioo (-r) r, y < y' →
    a.arg (min (ω y) (ω y')) (max (ω y) (ω y')) = L ((x : ℂ) + (y : ℝ)) ((x : ℂ) + (y' : ℝ)) + c

/-- The turn between the secants of the wall on the side `e` and the chart which reads the native field of the arm `s`. -/
def wallTurn (s e : Side) : ℝ := e.select (2 * π) π - s.select 0 (2 * π)

/-- The rays of the host are sequences of regular plane rays. -/
def Regular (d : Host) : Prop :=
  ∀ l s, ∃ (E : PlaneRay) (n : ℤ), N28_4Fin.Nice E ∧ d.b.ray l s = (E.addIndex n).sequence

/-- The native height of a genuine record. -/
def recordGap (k : ℝ) (s e : Side) : ℝ :=
  e.select ((s.θ + π - π / 2) * chi k - period k / 2) (-((s.θ + π - π / 2) * chi k))

def RayStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ) (B : Ω → PlaneList), narrow K → PlaneList.law (dual K) P B →
    ∀ᵐ x ∂P, ∀ i j, Regular (Host.mk K (B x) i j)

def WallStep : Prop :=
  ∀ d : Host, narrow d.K → Regular d → d.clean → ∀ (s : Side) (L : ℂ → ℂ → ℝ) (α : ℂ → ℝ),
    PairLift (closure H) (localCoord d.outC) L → Lift H (localCoord d.outC) α →
    (∀ z ∈ H, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) →
    d.native s = coordField hWin (localCoord d.outC) α (chi d.k) (shift (d.b.actual d.k d.i) (s.opp.θ * chi d.k)) →
    ∀ (e : Side) (x : ℝ), x ∈ e.ray →
      ∃ r ω, Shore (d.passage d.i e) e d.outC L x (wallTurn s e) r ω

def SideStep : Prop :=
  ∀ (k : ℝ), flowing k → ∀ (a Y b : Passage) (s e : Side) (f : SphereMap) (L : ℂ → ℂ → ℝ) (x r₀ t v r : ℝ) (ω : ℝ → ℝ),
    PairLift (closure H) (localCoord f) L → Shore a e f L x (wallTurn s e) r ω →
    IsPath Y → a.offset = -e.opp.θ * chi k → Y.offset = -s.opp.θ * chi k →
    b.directedRecord r₀ t x e → b.groundedAt k r₀ t e 0 →
    Y.localArc v → pt (Y.pos v) = f (pt (b.pos t)) →
    (∀ᶠ u in 𝓝[<] t, ∃ p ∈ Y.I, p < v ∧ (b.piece u t).map f = Y.piece p v ∧
      b.offset + chi k * (b.arg u t + L (b.pos u) (b.pos t)) = Y.offset + s.opp.θ * chi k + chi k * Y.arg p v) →
    a.signed Y k (ω 0) v e (e.sign * recordGap k s e)

def RuleStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ) (B : Ω → PlaneList), narrow K → PlaneList.law (dual K) P B →
    ∀ᵐ x ∂P, ∀ i j, let d := Host.mk K (B x) i j
      ∀ (s e : Side) (l : ℕ) (w v : ℝ), (d.passage d.i e).signed (d.passage l s) d.k w v e 0 →
        (d.passage d.i e).matchedOut (d.passage l s) d.k w v

theorem passage_offset (d : Host) (l : ℕ) (s : Side) : (d.passage l s).offset = -s.opp.θ * chi d.k := by
  show -s.opp.θ * chi d.k - ((0 : ℤ) : ℝ) * (Seed.flow d.k 0 0).r = _
  push_cast; ring

theorem passage_path {d : Host} (h : Regular d) (l : ℕ) (s : Side) : IsPath (d.passage l s) := by
  obtain ⟨E, n, hE, he⟩ := h l s
  have h1 : (d.b.ray d.i .right).companion (d.b.ray l s) = (E.addIndex (n + (d.b.ray d.i .right).groundIndex)).sequence := by
    show Ray.addIndex _ _ = _
    rw [he, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  show IsPath (Passage.ray ⊤ _ ((d.b.ray d.i .right).companion (d.b.ray l s)) _ _)
  rw [h1]
  exact hE.isPath

/-- **The assembly.** -/
theorem n63_2_of_steps (h1 : RayStep) (h2 : WallStep) (h3 : SideStep) (h4 : RuleStep) : IGBlueprint.Lib.Stm.n63_2 := by
  intro Ω _ P K B hK hB
  refine ⟨recordRead_holds _, ?_⟩
  filter_upwards [h1 P K B hK hB, h4 P K B hK hB] with x hR hM
  intro i j
  have hR := hR i j
  have hM := hM i j
  dsimp only at hR hM ⊢
  set d := Host.mk K (B x) i j with hd
  intro hc s e l b r t v y hy hrec hg hrep
  have hk : flowing d.k := N36_2Fin.flw hK.1
  obtain ⟨hv, hpt, L, α, hL, hα, hdg, hnat, hev⟩ := hrep
  obtain ⟨ρ, ω, hS⟩ := h2 d hK hR hc s L α hL hα hdg hnat e y hy
  have hsg := h3 d.k hk (d.passage d.i e) (d.passage l s) b s e d.outC L y r t v ρ ω hL hS (passage_path hR l s) (passage_offset d d.i e)
    (passage_offset d l s) hrec hg hv hpt hev
  refine ⟨ω 0, hsg.1, fun u hu => ?_⟩
  have e1 : b.nativeGap d.k (s.θ + π) u t e = recordGap d.k s e := nativeGap_eq hrec hg hu _
  refine ⟨by rw [e1]; exact hsg, fun h0 => hM s e l (ω 0) v ?_⟩
  rw [e1] at h0
  rwa [h0, mul_zero] at hsg

end IGBlueprint.Lib.N63_2Fin
