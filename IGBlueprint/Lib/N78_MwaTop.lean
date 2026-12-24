import IGBlueprint.Lib.N78_MwaOrd
import IGBlueprint.Lib.N78_MufPst

/-!
# Node 78.1: `GlueStep`

Clause 1: `Glued.partner` and the clock of the glued curve. Clause 2: `Partner.visit`. Clause 3: `N78_Muf.past_same`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwa
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mok
open IGBlueprint.Lib.N79_1RulMov (first_eq)
open IGBlueprint.Lib.N79_1RulHld (dev)
open IGBlueprint.Lib.N60_4Fin (run_cont)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A X B : Curve} {s : Bool}

/-- **The glued curve** with its pieces and its rest. -/
theorem exists_glued (hI : I.marked) (hs : I.separated) (o : I.ordered (if s then (A, X) else (X, A))) {D₀ : Chamber} (hD₀ : D₀ ∈ I.disks A s)
    (hE : (closure D₀.U ∩ I.oneEdge).Nonempty) (c : full I A s → Curve) (hc : ∀ D, GoodPiece I s D.1 (c D)) (r : Curve) (hr : GoodRest I A s D₀ r) :
    ∃ B : Curve, I.ordered (if s then (A, B) else (B, A)) ∧ (∀ D, D.1.piece B = c D) ∧ B.after (B.through {D₀.enter}) = r := by
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := stage_of hI hs o
  have hσ := S.two.pos
  obtain ⟨β, β1, β2, β3, β4, β5, β6⟩ := exists_path S hD₀ hE c hc r hr
  have Q : Glued I A s (dev f s₀ H) (dev g s₀' H) σ c r β := ⟨β3, β4, β5, β6⟩
  obtain ⟨B, τ, R⟩ := exists_curve (by linarith : 0 < σ + 1) β1 β2
  have time : ∀ t ∈ Icc 0 (σ + 1), B.firstTime {β t} = τ t := fun t ht => by
    rw [← R.run t ht]; exact first_eq R.simple (R.maps ht)
  refine ⟨B, ordered_of hI o (Q.partner hI hs o S hD₀ hE hc hr R) (Q.basics hI o S hD₀ hE hc hr R).2.2.2.2.1, fun D => ?_, ?_⟩
  · obtain ⟨a, b, h, hβ⟩ := β4 D
    have hd : b - a ≠ 0 := by linarith [h.lt]
    show B.part (B.firstTime {D.1.enter}) (B.firstTime {D.1.leave}) = _
    rw [h.enter, h.leave, ← β3 a ⟨h.pos, h.lt.le.trans h.le⟩ h.fst, ← β3 b ⟨h.pos.trans h.lt.le, h.le⟩ h.snd,
      time a ⟨h.pos, by linarith [h.lt, h.le]⟩, time b ⟨h.pos.trans h.lt.le, by linarith [h.le]⟩, R.part a b h.pos h.lt.le (by linarith [h.le])]
    refine (N62_7Fin.ofFun_congr (run_cont (c D)).continuousOn fun x hx => ?_).trans (N62_7Fin.ofFun_run (c D))
    rw [hβ _ ⟨by nlinarith [hx.1, h.lt], by nlinarith [hx.2, h.lt]⟩, add_sub_cancel_left, mul_div_cancel_left₀ _ hd]
  · obtain ⟨U, -, -, -, hent, -⟩ := last_region S hD₀ hE
    rw [N14_1.after_through_simple R.simple, hent, ← β3 σ ⟨hσ, le_rfl⟩ S.two.meet, time σ ⟨hσ, by linarith⟩]
    conv_lhs => rw [← R.top]
    rw [R.part σ (σ + 1) hσ (by linarith) le_rfl]
    refine (N62_7Fin.ofFun_congr (run_cont r).continuousOn fun x hx => ?_).trans (N62_7Fin.ofFun_run r)
    have h1 : σ + (σ + 1 - σ) * x = σ + x := by ring
    rw [h1, β5 _ ⟨by linarith [hx.1], by linarith [hx.2]⟩, add_sub_cancel_left]

/-- **`GlueStep`.** -/
theorem glueStep : GlueStep := by
  intro I hI hs A X s hX D₀ hD₀ hE
  have o : I.ordered (if s then (A, X) else (X, A)) := hX.1
  refine ⟨fun c hc r hr => exists_glued hI hs o hD₀ hE c hc r hr, fun B hB D hD C hC hne => ?_, fun B B' hB hB' same =>
    N78_Muf.past_same I hI hs A s B B' hB hB' D₀ hD₀ hE same⟩
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := stage_of hI hs hB
  exact ((partner_of hI hB).visit hI.2.2.2.1 (held_arm hI hB).2.2.2.2.2.proper (moving_pole hB) S).2.2 D hD C hC hne

end IGBlueprint.Lib.N78_Mwa
