import IGBlueprint.Lib.N72_7FinAbkRpt
import IGBlueprint.Lib.N72_7FinAbkEqn
import IGBlueprint.Lib.N72_7FinAbkTwo
import IGBlueprint.Lib.N72_3FinMet
import IGBlueprint.Lib.N72_4FinAsm

/-!
# Node 72.7, `AbkNew` from its parts

`abkNew_of`: the four parts of `N72_7FinAbkPrt` give `AbkNew`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_3Fin.Lap (em_bij em_nonneg)

namespace Abk

theorem RP.mono {r : Radial} {A : Curve} {ρ ρ' η : ℝ} {σ : ℝ≥0} {l c : ℝ} (h : RP r A ρ η σ l c) (hρ : ρ ≤ ρ') : RP r A ρ' η σ l c :=
  { h with near := fun u hu => (h.near u hu).trans_le hρ }

/-- The rest of the rest. -/
theorem rest_all (r : Radial) {v t : ℝ≥0} (h : v ≤ t) : (r.rest v).rest (t - v) = r.rest t := by
  have e : ∀ u, v + (t - v + u) = t + u := fun u => by rw [← add_assoc, add_tsub_cancel_of_le h]
  have h1 : r.life - v - (t - v : ℝ≥0) = r.life - t := by
    rw [tsub_tsub, ← ENNReal.coe_add, add_tsub_cancel_of_le h]
  show (⟨fun u => r.W (v + (t - v + u)), fun i u => r.V i (v + (t - v + u)), r.life - v - (t - v : ℝ≥0)⟩ : Radial) = ⟨fun u => r.W (t + u), fun i u => r.V i (t + u), r.life - t⟩
  simp only [e, h1]

/-- A place of a point which the path does not meet is free. -/
theorem free_of {r : Radial} {τ : ℝ≥0} {α g : ℝ} (h : Fr r.W τ α g) {η y : ℝ} (e : N72_3Fin.Lap.em r.W τ η = y) (hy : ∀ u, r.tip u ≠ cis y) (t : ℝ≥0) : cv (r.rest τ) t ≠ (η : ℂ) := fun h1 => by
  refine hy (τ + t) ?_
  rw [tip_em h.gen, h1, e, mul_comm]; rfl

end Abk

open Abk

/-- **The left wall near the collision point**, from the four parts. -/
theorem abkNew_of (h1 : AbkNul) (h2 : AbkSid) (h3 : AbkDom) (h4 : AbkBnk) : AbkNew := by
  intro p hp hc S hS
  filter_upwards [h1 p hp hc, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hN hG hf hs d hd t ht hts
  have hG := hG hf
  have hN := hN hf
  obtain ⟨t', ht', e1, h0⟩ := start_time hG hp hs hd
  obtain rfl : t = t' := (hs.2.2.1.1.1 .left).1 ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ (hts.trans e1.symm)
  have hw : Whole x.1 := ⟨hG.sound.life, hG.sound.valid, hG.sound.zero, hG.sound.cont⟩
  have he : ¬ p.r = p.a₀ := by rw [← N72_3Fin.crit_iff hp]; exact hc.ne'
  have hR := N72_4Fin.root_u (N72_4Fin.fut_of_record hd.rcd hd.root (u := N72_4Fin.fut p x) rfl rfl rfl)
  obtain ⟨v₁, hv₁, hfr⟩ := fr_of hG
  refine ⟨v₁, hv₁, fun v α hv hA => ?_⟩
  obtain ⟨g, hF⟩ := hfr v α _ hv hA
  have hvT : (v : ℝ≥0) < T p x.1 := hA.lt
  have hW0 : (x.1.rest v).W 0 = x.1.W v := by show x.1.W (v + 0) = _; rw [add_zero]
  set r := x.1.rest v with hr
  set τ := T p x.1 - v with hτ
  have hrr : r.rest τ = x.1.rest (T p x.1) := rest_all x.1 hvT.le
  have hwr : Whole r := N61_2Fin.whole_rest hw hG.sound.gen v
  have hwr' : Whole (r.rest τ) := N61_2Fin.whole_rest hwr hF.gen τ
  have hn := hN.near
  rw [← hrr] at hn
  have hR : N72_3Fin.Root p.K (p.r = p.a₀) (r.rest τ) d.future d.walls d.foot d.lastDisk := by rw [hrr]; exact hR
  obtain ⟨ε₀, hε₀, z₀, hz₀, hD⟩ := h3 r τ α g hwr hF hn
  rw [hW0] at hz₀
  refine ⟨ε₀, hε₀, z₀, hz₀, fun ε hε => ?_⟩
  obtain ⟨ρ₁, hρ₁, hD⟩ := hD ε hε
  obtain ⟨ρ₂, hρ₂, hB⟩ := h4 r τ α g hwr hF hn ε hε
  obtain ⟨δ, hδ, -, hreal⟩ := hF.real
  obtain ⟨κ, hκ, hP⟩ := rpt he hwr' hn hR (lt_min hρ₁ hρ₂)
  obtain ⟨y₁, hy₁, hsm⟩ := hF.small (lt_min hκ (lt_min (lt_min hρ₁ hρ₂) hδ))
  refine ⟨y₁, hy₁, fun y hy hy' => ?_⟩
  obtain ⟨hyI, η, hη, hηe⟩ := hsm y ⟨hy, hy'⟩
  have hηκ := hη.2.trans_le (min_le_left _ _)
  have hηρ := hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηδ := hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- rational points of the free arc are not met
  have hmiss : ∀ q : ℚ, (q : ℝ) ∈ Ioc α g → ∀ u, r.tip u ≠ cis q := fun q hq => hN.miss v q hvT (hF.clear q hq)
  obtain ⟨σ, l, c, hRP⟩ := hP η ⟨hη.1, hηκ⟩ (free_of hF hηe (hmiss y hyI))
  have hRP2 := hRP.mono (min_le_right ρ₁ ρ₂)
  obtain ⟨M, hM⟩ := hD η y σ ⟨hη.1, hηρ.trans_le (min_le_left _ _)⟩ hyI hηe hRP.pos (fun u hu => (hRP.near u hu).trans_le (min_le_left _ _)) hRP.first hRP.last
  have hsd : Sd (r.rest τ) (d.walls .left) ρ₂ l c := h2 p.K _ _ _ _ _ _ he hwr' hn hR l hRP.time c hRP.place.1 hRP.run ρ₂ hρ₂ fun u hu => by
    obtain ⟨s, hs, e⟩ := hRP.seen u hu
    exact ⟨_, e, hRP2.near s hs.le⟩
  have hdn : ∀ a b : ℝ, 0 < a → a < b → b < η → ∃ ξ ∈ Ioo a b, ∀ t, cv (r.rest τ) t ≠ (ξ : ℂ) := fun a b ha hab hb => by
    obtain ⟨a', ha', ea⟩ := hreal a ⟨ha, (hab.trans (hb.trans hηδ)).le⟩
    obtain ⟨b', hb', eb⟩ := hreal b ⟨ha.trans hab, (hb.trans hηδ).le⟩
    have hlt : a' < b' := by
      rcases lt_trichotomy a' b' with h | h | h
      · exact h
      · have := hF.uniq ha' (z := a) (w := b) (by simp) (by simp) ea (by rw [eb, h])
        exact absurd (Complex.ofReal_injective this) hab.ne
      · exact absurd (hF.order eb ea h) hab.not_gt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq : (q : ℝ) ∈ Ioc α g := ⟨ha'.1.trans hq1, hq2.le.trans hb'.2⟩
    obtain ⟨ξ, -, eξ⟩ := hF.acc hq
    exact ⟨ξ, ⟨hF.order ea eξ hq1, hF.order eξ eb hq2⟩, free_of hF eξ (hmiss q hq)⟩
  have hBk := hB η y σ (d.walls .left) l c M ⟨hη.1, hηρ.trans_le (min_le_right _ _)⟩ hyI hηe (hR.walls .left).2.1 hR.endL hRP2 hsd hdn hM.mp
  obtain ⟨l', hl', hbank⟩ := bank_pc hG hd ht h0 hvT hRP.time
  refine ⟨τ + σ, l', pc r τ (d.walls .left) l, Gg r τ '' M, ⟨le_self_add, hM.before_cut, hM.free, hl', hBk.simple, hBk.sub, hBk.finish, hbank, hM.off, hM.full, ?_, hBk.back, hBk.fresh, ?_,
    hBk.dense, hM.pocket, hM.late, hM.stay⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (em_bij hF.gen).mapsTo (hM.mp.up z hz).1, rfl⟩
  · have := hBk.left
    rwa [hW0] at this

end IGBlueprint.Lib.N72_7Fin
