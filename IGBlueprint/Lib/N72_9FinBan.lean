import IGBlueprint.Lib.N72_9FinCut
import IGBlueprint.Lib.N72_9FinSid

/-!
# Node 72.9: a bank and the line with which it begins

`Ban Y ℓ L M M1`: the bank `Y` begins with the line `ℓ`; `L` is its extension. To the left of `M` the lines `ℓ` and `L` have the same points and
the same sides, and if a point of `Y` is to the left of `M1`, all earlier points are to the left of `M`. `exists_ban`: this holds for all `M`
which are small enough, and all `M1` small enough after `M`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

structure Ban (Y : Curve) (ℓ L : ℝ → ℂ) (M M1 : ℝ) : Prop where
  line : ProperLine ℓ
  ext : ProperLine L
  up : ∀ z : ℂ, z.re < M → (z ∈ upSet ℓ ↔ z ∈ upSet L)
  down : ∀ z : ℂ, z.re < M → (z ∈ downSet ℓ ↔ z ∈ downSet L)
  run : ∀ a ∈ Ioc (0 : ℝ) 1, kv (Y.run a) ∈ range L
  pts : ∀ t, (∃ a ∈ Ioc (0 : ℝ) 1, L t = kv (Y.run a)) ∨ ∃ a : ℝ, 0 ≤ a ∧ L t = a
  far : ∀ t, (L t).re < M → L t ∈ range ℓ
  near : ∀ m : ℝ, ∃ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) a, (kv (Y.run b)).re < m
  early : ∀ a ∈ Ioc (0 : ℝ) 1, (kv (Y.run a)).re < M1 → ∀ b ∈ Ioc (0 : ℝ) a, (kv (Y.run b)).re < M

variable {Y : Curve} {ℓ : ℝ → ℂ} {S : ℝ}

/-- The bank is far to the left near its start. -/
theorem near_of (hY : Y.Simple) (hs : Y.start = pt 0) (hf : Y.finish = pole) (h : ProperLine ℓ)
    (hR : ∀ t ≤ S, kp (ℓ t) ∈ Y.trace) (m : ℝ) : ∃ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) a, (kv (Y.run b)).re < m := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 (h.lo.eventually (eventually_lt_atBot (min m 0)))
  obtain ⟨v, hv, -, hc⟩ := cut hY hs hf h (T := min T S)
    (fun t ht => (hT t (ht.trans (min_le_left _ _))).trans_le (min_le_right _ _)) fun t ht => hR t (ht.trans (min_le_right _ _))
  refine ⟨v, hv, fun b hb => ?_⟩
  obtain ⟨t, ht, e⟩ := hc.subset ⟨b, hb, rfl⟩
  rw [← e, kv_kp]
  exact (hT t ((mem_Iic.1 ht).trans (min_le_left _ _))).trans_le (min_le_left _ _)

theorem exists_ban (hY : Y.Simple) (hs : Y.start = pt 0) (hf : Y.finish = pole) (hc : Y.trace ⊆ closure half) (h : ProperLine ℓ)
    (hR : ∀ t ≤ S, kp (ℓ t) ∈ Y.trace) :
    ∃ L M0, ∀ M ≤ M0, ∃ M1 ≤ M, ∀ M2 ≤ M1, Ban Y ℓ L M M2 := by
  obtain ⟨T0, hT⟩ := eventually_atBot.1 (h.lo.eventually (eventually_lt_atBot 0))
  set T := min T0 S
  obtain ⟨v, hv, ev, hcut⟩ := cut hY hs hf h (T := T)
    (fun t ht => hT t (ht.trans (min_le_left _ _))) fun t ht => hR t (ht.trans (min_le_right _ _))
  obtain ⟨L, hL, he, hr, hp⟩ := exists_ext hY hs hf hc h hv ev hcut
  obtain ⟨A, hA⟩ := re_low h T
  obtain ⟨B, hB⟩ := re_low hL T
  refine ⟨L, min A B, fun M hM => ?_⟩
  have h1 : ∀ z : ℂ, z.re < M → ∀ t ≥ T, z.re < (ℓ t).re := fun z hz t ht =>
    hz.trans_le ((hM.trans (min_le_left _ _)).trans (hA t ht))
  have h2 : ∀ z : ℂ, z.re < M → ∀ t ≥ T, z.re < (L t).re := fun z hz t ht =>
    hz.trans_le ((hM.trans (min_le_right _ _)).trans (hB t ht))
  obtain ⟨a₀, ha₀, hn⟩ := near_of hY hs hf h hR M
  have hY0 : ∀ t ∈ Ioc (0 : ℝ) 1, Y.run t ≠ pt 0 := fun t ht e =>
    ht.1.ne' (hY ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans hs.symm))
  have hc' : ContinuousOn (fun t => (kv (Y.run t)).re) (Icc a₀ 1) := fun t ht =>
    (Complex.continuous_re.continuousAt.comp ((kv_cont (hY0 t ⟨ha₀.1.trans_le ht.1, ht.2⟩)).comp
      (f := fun t => Y.run t) (N17_2Window.continuous_run Y).continuousAt)).continuousWithinAt
  obtain ⟨m, hm⟩ := isCompact_Icc.bddBelow_image hc'
  refine ⟨min m M, min_le_right _ _, fun M2 hM2 => ⟨h, hL, fun z hz => ?_, fun z hz => ?_, hr, hp, fun t ht => ?_,
    near_of hY hs hf h hR, fun a ha hlt b hb => ?_⟩⟩
  · exact ⟨(Sid.side_same h hL (fun t ht => (he t ht).symm) (h1 z hz) (h2 z hz)).1, (Sid.side_same hL h he (h2 z hz) (h1 z hz)).1⟩
  · exact ⟨(Sid.side_same h hL (fun t ht => (he t ht).symm) (h1 z hz) (h2 z hz)).2, (Sid.side_same hL h he (h2 z hz) (h1 z hz)).2⟩
  · rcases le_total t T with h3 | h3
    · exact ⟨t, (he t h3).symm⟩
    · exact absurd (h2 _ ht t h3) (lt_irrefl _)
  · have h3 : a < a₀ := by
      by_contra h4
      have := hm ⟨a, ⟨not_lt.1 h4, ha.2⟩, rfl⟩
      exact absurd (hlt.trans_le (hM2.trans (min_le_left _ _))) (not_lt.2 this)
    exact hn b ⟨hb.1, hb.2.trans h3.le⟩

end IGBlueprint.Lib.N72_9Fin.Cut
