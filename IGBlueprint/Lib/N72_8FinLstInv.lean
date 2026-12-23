import IGBlueprint.Lib.N72_8FinLstRot
import IGBlueprint.Lib.N72_4FinMrgDefs
import IGBlueprint.Lib.N72_6FinGenVal
import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N72_5FinFeq

/-!
# Node 72.8, `LandStage`: the probes after the collision

`Prs`: the conclusion of `Merge` for the driver at the time `0` and the field of a pair. It does not see a turn (`prs_turn`), so it holds almost surely after the collision
(`merge_cur`), with probes from the rational points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0 T used72 markedLaw markedWord)
open IGBlueprint.Lib.N72_4Fin (gap one fut Fut Full Probe Joins Merge dfl hb rad TestFamily dfl_rot)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The field of the probes. -/
def pfl (p : ConeProfile) (w : ℝ) (g : DiskField) (s : Side) (q : ℝ) : Fld (hb q (rad q)) := shift (dfl p w g s (hb q (rad q))) (period (dual p.K))

/-- **The probes from the rational points near a contact join the wall.** -/
def Prs (p : ConeProfile) (𝒯 : Side → ℕ → TestFamily) (w : ℝ) (g : DiskField) (d : IGBlueprint.ConeCollision) : Prop :=
  ∀ s j t, 1 ≤ j → 0 < gap p s j → t ∈ d.trueVisits s j → ∀ ε > 0, ∃ δ > 0, ∀ q : ℚ, (q : ℝ) ∈ Ioo (d.reading s t) (d.reading s t + δ) →
    realPt q ∉ (d.walls s).trace → ∃ C G, Probe (dual p.K) (gap p s j / lam (dual p.K) - 2) (𝒯 s j) q (rad q) (pfl p w g s q) C G ∧
      Joins (C.map (translate ((q : ℝ) : ℂ))) (d.walls s) (d.reading s t) ε t

theorem rad_lt (q : ℝ) : rad q < 1/2 := by
  unfold rad
  have h1 := Int.fract_lt_one q
  have h2 := min_le_left (Int.fract q) (1 - Int.fract q)
  linarith

theorem cst_eq {p : ConeProfile} (hp : Fit p) : cst p = chi (dual p.K) + p.circular.strength p.K := by
  have h := Real.sqrt_pos.2 (hK0 hp)
  rw [IGBlueprint.Lib.N72_6Fin.Gen.str_eq, N72_5Fin.chi_dual' (hK0 hp)]; unfold cst
  field_simp; ring

theorem pfl_turn {p : ConeProfile} (hp : Fit p) (w θ : ℝ) (g : DiskField) (s : Side) (q : ℝ) : pfl p (w + θ) (rot (-θ) (-(cst p * θ)) g) s q = pfl p w g s q := by
  unfold pfl
  rw [dfl_rot p w θ _ g s (rad_lt q), cst_eq hp]
  rw [show -(chi (dual p.K) + p.circular.strength p.K) * θ - -((chi (dual p.K) + p.circular.strength p.K) * θ) = 0 by ring, N25_2Pin.shift_zero]

/-- The driver as a radial record without marks. -/
def bar (W : ℝ≥0 → ℝ) : Radial := ⟨W, 0, ⊤⟩

/-- The property of the driver and the field. -/
def Prq (p : ConeProfile) (𝒯 : Side → ℕ → TestFamily) (W : ℝ≥0 → ℝ) (g : DiskField) : Prop :=
  AllGen W → Tendsto (bar W).tip atTop (𝓝 0) → ∀ d, Fut p (bar W, g) d → Prs p 𝒯 (W 0) g d

theorem prs_turn {p : ConeProfile} (hp : Fit p) {𝒯 : Side → ℕ → TestFamily} (θ : ℝ) (W : ℝ≥0 → ℝ) (g : DiskField) (h : Prq p 𝒯 W g) :
    Prq p 𝒯 (fun t => W t + θ) (rot (-θ) (-(cst p * θ)) g) := by
  intro hA hl d hd
  have e0 : (fun t => -θ + (W t + θ)) = W := funext fun t => by ring
  have hA' : AllGen W := by have := N68_3Fin.allGen_turn hA (-θ); rwa [e0] at this
  have hw := N68_3Fin.rot_whole (N72_3Fin.Roo.whole_of (r := bar fun t => W t + θ) hA hl rfl) hA (-θ)
  have hl' : Tendsto (bar W).tip atTop (𝓝 0) := by
    have h1 := hw.lim
    unfold Radial.tip at h1 ⊢
    rwa [show (N68_3Fin.rot (-θ) (bar fun t => W t + θ)).W = (bar W).W from e0] at h1
  have hR := N72_3Fin.Roo.root_turn (r := bar W) (s := d.restart) (b := θ) hA' hl' (by rw [hd.W]; exact funext fun t => add_comm _ _) hd.root
  set d' : IGBlueprint.ConeCollision := { d with restart := bar W, field := g } with hd'
  have hF : Fut p (bar W, g) d' := ⟨hd.recs, rfl, rfl, hd.start, hd.finish, hd.sub, hR.path, hR⟩
  intro s j t hj hg ht ε hε
  obtain ⟨δ, hδ, h1⟩ := h hA' hl' d' hF s j t hj hg ht ε hε
  refine ⟨δ, hδ, fun q hq ho => ?_⟩
  obtain ⟨C, G, h2, h3⟩ := h1 q hq ho
  refine ⟨C, G, ?_, h3⟩
  rw [pfl_turn hp]; exact h2

/-- **`Merge` after the collision.** -/
theorem merge_cur (hM : Merge) {p : ConeProfile} (hp : Fit p) {𝒯 : Side → ℕ → TestFamily} (hT : ∀ s j, Full (dual p.K) (𝒯 s j)) :
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d, d.record p x → N72_3Fin.Rec4.Rt p d → Prs p 𝒯 (x.1.W (T p x.1)) (fut p x).2 d := by
  have : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have h1 : ∀ᵐ u ∂one p 0, Prq p 𝒯 u.1.W u.2 := by
    filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 fun j => hM p hp 0 (fun n => (e n : ℝ)) (𝒯 s j) (hT s j)] with u hu _ _ d hd
    have hF : Fut p u d := ⟨hd.recs, hd.W, hd.field, hd.start, hd.finish, hd.sub, hd.path, hd.root⟩
    intro s j t hj hg ht ε hε
    obtain ⟨δ, hδ, h2⟩ := hu s j d hF s j t hj hg ht ε hε
    refine ⟨δ, hδ, fun q hq ho => ?_⟩
    obtain ⟨n, rfl⟩ := he q
    exact h2 n hq ho
  filter_upwards [cur_of_inv hp (prs_turn hp) h1, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)] with x h2 h3 hf d hd hR
  have hg := h3 hf
  have hw := N61_2Fin.whole_rest ⟨hg.sound.life, hg.sound.valid, hg.sound.zero, hg.sound.cont⟩ hg.sound.gen (T p x.1)
  have hF := N72_4Fin.fut_of_record hd hR (u := fut p x) rfl rfl rfl
  have h4 := h2 hf (N28_1Fin.allGen_shift hg.sound.gen (T p x.1)) hw.lim d ⟨hF.recs, hF.W, hF.field, hF.start, hF.finish, hF.sub, hF.path, hF.root⟩
  have e1 : (fut p x).1.W 0 = x.1.W (T p x.1) := by
    show x.1.W (_ + 0) = _
    rw [add_zero]; rfl
  rwa [e1] at h4

end IGBlueprint.Lib.N72_8Fin.Lst
