import IGBlueprint.Lib.N72_8FinHeldDefs
import IGBlueprint.Lib.N72_8FinHelMirRid
import IGBlueprint.Lib.N72_8FinGorHelRed
import IGBlueprint.Lib.N72_8FinRidAsm
import IGBlueprint.Lib.N72_8FinMir

/-!
# Node 72.8: `MirStep'`

`rig_both`: the samples of a rigid carrier whose mirror images are in it, are a rigid carrier. `rid_mir`: a curve which rides in the reflected pair rides in the pair.
`mirStep'`: **`MirStep'`**, with `C' = bothOf C`; the clause on `SeenP` is `mirStep`, since for tame walks `SeenP` is `Seen` (`seenP_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (sigma_H)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N69_2Fin (bothOf both_carrier)
open IGBlueprint.Lib.N72_3Fin (Fit reflected reverseDriver)
open IGBlueprint.Lib.N72_5Fin (Reflects)
open IGBlueprint.Lib.N72_6Fin (tameWalk)
open IGBlueprint.Lib.N72_6Fin.Mir (star2)
open Mi (rd rd2_rd Rd2 rides_mir plane_mir proj_mir ball_mir mir_eq opp_angle)

variable {C : Set Sample} {p : ConeProfile} {S : WalkTests} {x : DiskPair} {g : DiskField} {s : Side} {X : Curve} {t : ℝ}

theorem rig_both {k : ℝ} (hk : 0 < k) (h : Rig k C) : Rig k (bothOf C) where
  carrier := both_carrier hk h.carrier
  rigid := fun w₁ w₂ c₁ c₂ g₁ g₂ h1 h2 => h.rigid w₁ w₂ c₁ c₂ g₁ g₂ h1.1 h2.1
  reads q hq := h.reads q hq.1

/-- **A curve which rides in the reflected pair rides in the pair.** -/
theorem rid_mir (hg : Reflects p x g) (h : Rid (bothOf C) (reflected p) (reverseDriver p x.1, g) s.opp (X.map mirror) t) : Rid C p x s X t := by
  intro P hP e
  obtain ⟨δ, hδ, b1, b2, b3⟩ := h (-star P) (sigma_H hP) (by rw [mir_eq, N9_4Fin.mir_run, e, N1_1.mirror_pt])
  have hB : ∀ {z}, z ∈ ball P δ → -star z ∈ ball (-star P) δ := fun {z} hz => ball_mir.2 (by rwa [star2])
  have hH : ball P δ ⊆ H := fun z hz => by have := sigma_H (b1 (hB hz)); rwa [star2] at this
  have hi : InjOn (localCoord coneProjection) (ball P δ) := fun z hz w hw e => by
    rw [proj_mir z, proj_mir w] at e
    exact star_injective (neg_injective (b2 (hB hz) (hB hw) (star_injective e)))
  refine ⟨δ, hδ, hH, hi, fun W hW hPW => ?_⟩
  have hr : points (rd W) ⊆ ball (-star P) δ := fun z hz => ball_mir.2 (hW hz)
  have hV : Rd2 (rd W) W := fun z => by
    show _ ↔ -star (-star z) ∈ points W
    rw [star2]
  have h1 := b3 (rd W) hr (show -star (-star P) ∈ points W by rwa [star2])
  rw [mir_eq] at h1
  have h2 := rides_mir hV (g' := Goi.plane p x W) (fun φ => plane_mir hg hV (hr.trans b1) (hW.trans hH) (b2.mono hr) (hi.mono hW) φ) h1
  rwa [opp_angle, neg_neg] at h2

theorem mvs_tame {k : ℝ} : Mvs k (tameWalk k) := fun _ _ _ hG _ _ _ _ => ⟨hG.2.2, hG.1.1⟩

/-- **`MirStep'`**: a curve which rides, or is seen, in the reflected pair, does so in the pair. -/
theorem mirStep' : MirStep' := by
  intro p hp hf C hC
  have hk := N47_2Fin.dual_flowing hp.1.1
  refine ⟨bothOf C, rig_both hk.1 hC, fun S hS => ?_⟩
  obtain ⟨S₁, hS₁, h1⟩ := mirStep p hp hf S hS
  refine ⟨fun b u => S₁ b u ∩ tameWalk (dual p.K) b u, fun b u hb hu hq => (hS₁ b u hb hu hq).and (N72_6Fin.tame_full N72_6Fin.walkStep hp.1.1 b u hb hu hq),
    fun x g hg s X hX hXh t ht => ⟨rid_mir hg, fun h => ?_⟩⟩
  have hXm : (X.map mirror).Simple := fun a ha b hb e => hX ha hb (by
    rw [mir_eq, N9_4Fin.mir_run, N9_4Fin.mir_run] at e
    exact Mi.mirror_inj e)
  obtain ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, q⟩ :=
    (seenP_iff (p := reflected p) hXm fun b u G hG => mvs_tame b u G hG.2).1 h
  exact SeenP.of_seen ⟨l, hl, r, hr, (h1 x g hg s X hX hXh l ⟨hl.1, hl.2.trans ht.2⟩ r ⟨hl.2.trans hr.1, hr.2⟩).1
    ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13.1, q⟩⟩

end IGBlueprint.Lib.N72_8Fin
