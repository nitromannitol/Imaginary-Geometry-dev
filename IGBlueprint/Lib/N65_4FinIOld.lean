import IGBlueprint.Lib.N65_4FinIStp
import IGBlueprint.Lib.N65_4FinMe4

/-!
# Node 65.4, `RideStep`: the old part and the clocks

`trk_germ`: a clock gives a common arc at an inner time. `oldStep_of`: `OldStep`. The old part of the bank behind a time is the end of the front of a comparison
(`old_word`), and a front runs along the listed rays (`N59_1Fin.walk_rides`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N65_3Fin (rest rest_ends rest_old end_end old_word col fits)

/-- A clock gives a common arc at each inner time. -/
theorem trk_germ {F : SphereMap} {c X : Curve} {a b a' b' : ℝ} {ψ : ℝ → ℝ} (h : Trk F c a b X a' b' ψ) {v : ℝ} (hv : v ∈ Ioo a b) :
    Germ (fun r => value (F (c.run r))) (fun r => value (X.run r)) v (ψ v) := by
  have h1 : Icc (v - min (v - a) (b - v)) (v + min (v - a) (b - v)) ⊆ Icc a b :=
    Icc_subset_Icc (by linarith [min_le_left (v - a) (b - v)]) (by linarith [min_le_right (v - a) (b - v)])
  exact ⟨_, lt_min (by linarith [hv.1]) (by linarith [hv.2]), ψ, rfl, h.cont.mono h1, h.mono.mono h1, fun r hr => congrArg value (h.run r (h1 hr))⟩

/-- **The old part runs along the front of a comparison.** -/
theorem old_front {d : Fusion} (h : Facts d) (hs : ∀ c ∈ radialComparisons d.K d.w d.u, c.available d.K d.w d.g → ∀ s, (c.front d.K d.w d.g s).Simple)
    (e : Side) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : ∃ c ∈ radialComparisons d.K d.w d.u, before d c ∧ c.available d.K d.w d.g ∧
      ∃ x ∈ Ioo 0 v, ∃ p ∈ Icc (0 : ℝ) 1, ∃ χ, Trk (coverOut d.u) (rest d e) x 1 (c.front d.K d.w d.g (col d e)) p 1 χ := by
  have hf := fits h.pos h.glue h.rooted e
  have h0 := (rest_ends h.glue e).2
  have hx : v / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.1, hv.2]⟩
  obtain ⟨τ, hτ, e1⟩ := rest_old h.glue e
  obtain ⟨x, hx', e2⟩ := end_end (oldBanks d (col d e)) hτ hx (by
    rw [← e1]; exact fun e' => hx.2.ne (hf.simple ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ e'))
  obtain ⟨c, hc, hb, hF⟩ := old_word h.pos h.glue (col d e) hx'
  have hav : c.available d.K d.w d.g := by obtain ⟨T, hT, hrep⟩ := id hb; exact hrep.1
  have hW := hs c hc hav (col d e)
  obtain ⟨p, hp, e3⟩ := hF hW
  rw [← e2, ← e1] at e3
  have hc' : ContinuousOn (coverOut d.u) (rest d e).trace := fun x hx =>
    (N59_2Fin.continuousAt_coverOut h.pos fun e' => h0 (e' ▸ hx)).continuousWithinAt
  obtain ⟨χ, hχ⟩ := cover_trk h.pos hf.simple (fun r hr hz => h0 ⟨r, ⟨hr.1.le, hr.2⟩, hz⟩) hc' hW hx.1.le hx.2 le_rfl hp.1 hp.2 le_rfl e3
  exact ⟨c, hc, hb, hav, v / 2, ⟨hx.1, by linarith [hv.1]⟩, p, hp, χ, hχ⟩

/-- **`OldStep`.** -/
theorem oldStep_of (hi : N66_3Fin.Inp) : OldStep := by
  intro K w u hK hw hu z hz
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae hi.h47 hK hw hu
  filter_upwards [facts_ae hi hK hw hu, (ae_ball_iff hfam.1).2 fun c hc => N59_1Fin.walk_rides hK.1 hw hz (hfam.2.1 c hc)] with g ⟨h, _⟩ hr
  intro d s p q χ κ ψ hS T hT hin
  obtain ⟨v, hv, rfl⟩ := hS.old.surjO hT
  obtain ⟨c, hc, -, hav, x, hx, p', hp', ξ, hξ⟩ := old_front h (fun c hc hav s => (hr c hc hav s).1) ((Fusion.side d).orient s) hv
  rw [show col d ((Fusion.side d).orient s) = s from N65_3Fin.orient_orient _ _] at hξ
  have hv' : v ∈ Ioo x 1 := ⟨hx.2, hv.2⟩
  have h1 := hξ.mapsO hv'
  have h2 : (c.front K w g s).run (ξ v) = (parentArm d s).run (ψ v) :=
    (hξ.run v (Ioo_subset_Icc_self hv')).trans (hS.old.run v (Ioo_subset_Icc_self hv)).symm
  obtain ⟨i, τ, hτ, hg⟩ := (hr c hc hav s).2 (ξ v) ⟨hp'.1.trans_lt h1.1, h1.2⟩ (h2 ▸ hin)
  exact ⟨i, τ, hτ, ((germ_symm (trk_germ hS.old hv)).trans (trk_germ hξ hv')).trans hg⟩

end IGBlueprint.Lib.N65_4Fin
