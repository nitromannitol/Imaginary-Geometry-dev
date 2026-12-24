import IGBlueprint.Lib.N78_MueFrm
import IGBlueprint.Lib.N78_MueTrn
import IGBlueprint.Lib.N78_MueAsm
import IGBlueprint.Lib.N78_MuaLst
import IGBlueprint.Lib.N78_MytSec

/-!
# Node 78.1, `pair_agree_boundary`: the shared parts of the second level

`N78_MueFrm.frame` gives the mean near a point as ONE formula in the chart of a chamber or a pocket. For its boundary values two more facts are needed.
`PocketFitStep`: the turn of a pocket fits the secants of its path side. `FlowWallStep`: on the real line off the curve `flowMean` has the heights of the word.
`Shared` holds everything which more than one of `HeldSideStep`, `MoveSideStep`, `BankStep`, `EdgeStep`, `GrowStep` uses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N79_1Rul
open IGBlueprint.Lib.N79_1Rul.Rai (look)

/-- **The turn of a pocket fits**: `-π/2` on the bank side gives the argument of the secants on the path side (left ray and `A` for a pocket on the right,
right ray and the shift by `-1` for a pocket on the left). -/
def PocketFitStep : Prop := ∀ I : AnnularCut, I.marked → ∀ A : Curve, HeldPath I A false → NoBank A → N78_Mua.CleanBank I A → ∀ (r : Bool) (D : Chamber),
  E3.Pocket I A r D → ∀ τ : ℂ → ℝ, PocketTurn I D τ → ∃ T : ℂ → ℂ → ℝ, Fits I A false D T τ

/-- **The heights of the word stay on the real line off the curve.** True also where `flowMean` is `Word.mean` (no run). -/
def FlowWallStep : Prop := ∀ q : ℝ, q ∈ Ioo (0 : ℝ) 4 → ∀ v : Word, v.ordered → ∀ c : Curve, c.Simple → ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∉ c.finiteTrace → x ∉ v.breaks →
  Tendsto (flowMean q v c) (𝓝[H] (x : ℂ)) (𝓝 (v.heights q x))

/-- The shared parts. -/
structure Shared : Prop where
  low : N78_Mua.SideLowerStep
  clean : CleanStep
  record : RecStep
  cover : CoverStep
  chart : ChartFitStep
  pocket : PocketFitStep
  wall : FlowWallStep

theorem Shared.uniq (h : Shared) : UniqStep := uniqStep_of (N78_Mua.turnStep_low h.low) (N78_Mua.lastStep_of h.low) h.clean

theorem Shared.harm (h : Shared) : HarmStep := harmStep_of h.uniq

theorem Shared.fits (h : Shared) : TurnFit := turnFit_of h.chart

variable {p : PairParameters} {I : AnnularCut} {X : DirectedPair}

/-- **The mean on a connected part of the room**, from the shared parts. -/
theorem Shared.frame (h : Shared) (hp : p.good) (hI : I.marked) (o : I.ordered X) (hb : Bare X) (j : Bool) {N : Set ℂ} (hN : IsPreconnected N)
    (hs : N ⊆ room I X) {w₀ : ℂ} (hw₀ : w₀ ∈ N) : ∃ D v c τ, N78_Mhd.Reads p I (pr X j) (!j) D v c τ ∧ ∃ k : ℤ, ∀ w ∈ N, pt (deck k w) ∈ D.U ∧
      plain p I (pairValue p I j X) w = inner p I (pr X j) (!j) (pr X (!j)) D v (N79_1PosSta.inv D.chart (deck k w)) +
        chi p.q * τ (N79_1PosSta.inv D.chart (deck k w)) - c + p.r * k := by
  have hA := held_pr o j
  have o' : I.ordered (if (!j) then (pr X j, pr X (!j)) else (pr X (!j), pr X j)) := by cases j <;> exact o
  have hb' : NoBank (pr X j) := by have := bare_iff.1 hb; cases j; exacts [this.1, this.2]
  refine N78_Mue.frame (h.uniq p hp I hI X o hb j) hI o' (h.record p hp I hI (pr X j) (!j) hA hb') hN (fun w hw => (hs hw).1) (fun w hw hw' => ?_) hw₀ ?_
  · have h1 := (hs hw).2.2
    refine h1 ?_
    have h2 : pt (look I w) = I.logPoint w := N78_Mub.read_E hI (hs hw).1 |>.symm
    show pt (look I w) ∈ _
    rw [h2]
    cases j; exacts [Or.inl hw', Or.inr hw']
  · obtain ⟨k, hk⟩ := h.cover I hI X o hb j w₀ (hs hw₀)
    refine ⟨k, hk.imp id fun h1 => ⟨by rw [h1.1]; rfl, h1.2⟩⟩

/-- The five parts of the first level, each from the shared ones. -/
def FromShared (T : Prop) : Prop := Shared → T

/-- **`pair_agree_boundary`** from the shared parts, the law part, and the five boundary readings. -/
theorem agree_of_shared (h : Shared) (h0 : HeldBareStep) (h0' : RunStep) (h2 : FromShared HeldSideStep) (h3 : FromShared MoveSideStep)
    (h4 : FromShared BankStep) (h5 : FromShared EdgeStep) (h6 : FromShared GrowStep) : N78_Mhd.AgreeBoundary :=
  agree_of_parts (bareStep_of h0 h0') h.harm (h2 h) (h3 h) (h4 h) (h5 h) (h6 h)

end IGBlueprint.Lib.N78_Mue
