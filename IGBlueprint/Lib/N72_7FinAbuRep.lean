import IGBlueprint.Lib.N72_7FinAbkNew

/-!
# Node 72.7, `AbkNew`: the repair of `AbkNul`

`AbkNul` is false for `8 ≤ K`: on the side without a mark the path fills the line, so it can meet a rational point of the circle after the collision, coming from the left (at the level
`η - 1`). `GnR.miss` speaks only of the lifted level `η` itself, for `η` near `0`. This is all that the assembly uses: `abkNew_of_rep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr cv)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_3Fin.Lap (em_bij em_nonneg)

namespace Abk

/-- What is used of chance, repaired: the place `η` near the root (on the right) of a rational point which is not met up to the collision is not met by the lifted path. -/
structure GnR (p : ConeProfile) (x : DiskPair) : Prop where
  near : Nr (x.1.rest (T p x.1))
  miss : ∃ κ > (0 : ℝ), ∀ (v : ℚ≥0) (y : ℚ), (v : ℝ≥0) < T p x.1 → (∀ u ≤ T p x.1 - v, (x.1.rest v).tip u ≠ cis y) →
    ∀ η : ℝ, η ∈ Ioo 0 κ → N72_3Fin.Lap.em (x.1.rest v).W (T p x.1 - v) η = ((y : ℝ) : ℂ) → ∀ t, cv (x.1.rest (T p x.1)) t ≠ (η : ℂ)

end Abk

open Abk

/-- **Chance**, repaired. -/
def AbkNulR : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → GnR p x

/-- **The left wall near the collision point**, from the four parts, with the repaired `AbkNulR`. -/
theorem abkNew_of_rep (h1 : AbkNulR) (h2 : AbkSid) (h3 : AbkDom) (h4 : AbkBnk) : AbkNew := by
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
  obtain ⟨κ₀, hκ₀, hmiss⟩ := hN.miss
  obtain ⟨κ, hκ, hP⟩ := rpt he hwr' hn hR (lt_min hρ₁ hρ₂)
  obtain ⟨y₁, hy₁, hsm⟩ := hF.small (lt_min (lt_min hκ hκ₀) (lt_min (lt_min hρ₁ hρ₂) hδ))
  refine ⟨y₁, hy₁, fun y hy hy' => ?_⟩
  obtain ⟨hyI, η, hη, hηe⟩ := hsm y ⟨hy, hy'⟩
  have hηκ := hη.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hηκ₀ := hη.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hηρ := hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηδ := hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the places of rational points of the free arc are not met
  have hfree : ∀ q : ℚ, (q : ℝ) ∈ Ioc α g → ∀ ξ : ℝ, ξ ∈ Ioo 0 κ₀ → N72_3Fin.Lap.em r.W τ ξ = ((q : ℝ) : ℂ) → ∀ t, cv (r.rest τ) t ≠ (ξ : ℂ) := fun q hq ξ hξ e => by
    rw [hrr]; exact hmiss v q hvT (hF.clear q hq) ξ hξ e
  obtain ⟨σ, l, c, hRP⟩ := hP η ⟨hη.1, hηκ⟩ (hfree y hyI η ⟨hη.1, hηκ₀⟩ hηe)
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
    have k1 := hF.order ea eξ hq1
    have k2 := hF.order eξ eb hq2
    exact ⟨ξ, ⟨k1, k2⟩, hfree q hq ξ ⟨ha.trans k1, k2.trans (hb.trans hηκ₀)⟩ eξ⟩
  have hBk := hB η y σ (d.walls .left) l c M ⟨hη.1, hηρ.trans_le (min_le_right _ _)⟩ hyI hηe (hR.walls .left).2.1 hR.endL hRP2 hsd hdn hM.mp
  obtain ⟨l', hl', hbank⟩ := bank_pc hG hd ht h0 hvT hRP.time
  refine ⟨τ + σ, l', pc r τ (d.walls .left) l, Gg r τ '' M, ⟨le_self_add, hM.before_cut, hM.free, hl', hBk.simple, hBk.sub, hBk.finish, hbank, hM.off, hM.full, ?_, hBk.back, hBk.fresh, ?_,
    hBk.dense, hM.pocket, hM.late, hM.stay⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (em_bij hF.gen).mapsTo (hM.mp.up z hz).1, rfl⟩
  · have := hBk.left
    rwa [hW0] at this

end IGBlueprint.Lib.N72_7Fin
