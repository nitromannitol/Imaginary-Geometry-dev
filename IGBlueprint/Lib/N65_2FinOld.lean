import IGBlueprint.Lib.N65_2FinShe
import IGBlueprint.Lib.N60_4Fin

/-!
# Node 65.2: the banks of the old path (first clause)

A tail of a bank of the old path is a tail of the lifted walk of a late comparison (60.4), and this walk lies on the path before the fusion, where
`NativeStep` applies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N65_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp wp_ne)
open IGBlueprint.Lib.N60_4Fin (Lifted part_tr i1)
open IGBlueprint.Lib.N47_2Fin (exists_seen pre_of_ordered rim_trace walk_closed)

theorem suffix_sub {X Y : Curve} (h : X.suffixOf Y) : X.trace ⊆ Y.trace := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [part_tr Y hp.1 hp.2 le_rfl]
  exact image_mono (Icc_subset_Icc_left hp.1)

theorem suffix_on {X Y : Curve} {f : SphereMap} (hf : ContinuousOn f Y.trace) (hi : InjOn f Y.trace) (h : X.suffixOf Y) :
    (X.map f).suffixOf (Y.map f) := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨τ, hτ⟩ := exists_seen (c := Y) (Φ := f) hf hi
  refine ⟨τ p, hτ.mem hp, ?_⟩
  have := hτ.part hp i1 hp.2
  rwa [hτ.one] at this

/-- **The banks of the old path.** -/
theorem old_sheets {d : Fusion} (h : Good d) (hG : N60_4Fin.Good d) (hZ : N60_4Fin.oldShape d (oldBanks d))
    (hden : ∀ a < Fusion.time d, ∃ r ∈ Ioo a (Fusion.time d), ∃ c ∈ radialComparisons d.K d.w d.u, represents c d.K d.w d.u d.g r ∧ N60_3Fin.Late d c r) :
    oldNativeSheets d ∧ ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, InjOn (coverDisk d.u) ((oldBanks d s).part t 1).trace := by
  have hu := h.pos
  have key : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ c ∈ radialComparisons d.K d.w d.u, before d c ∧ ∃ r W, N60_3Fin.Late d c r ∧ Lifted d c r W ∧
      ((oldBanks d s).part t 1).suffixOf (W s) := fun s t ht => by
    obtain ⟨t₀, h0, h1⟩ := N60_4Fin.late_band hG hZ s ht
    obtain ⟨r, hr, c, hc, hrep, hL⟩ := hden t₀ h0
    obtain ⟨W, hW⟩ := N60_4Fin.lifted hG.fused hL
    exact ⟨c, hc, ⟨r, hr.2, hrep⟩, r, W, hL, hW, (h1 r hr c W hrep hW).1⟩
  have hsub : ∀ {c r W}, Lifted d c r W → ∀ s, (W s).trace ⊆ (coverTrace d.u ((Fusion.r d).arc r)).trace := fun hW s =>
    (show (_ : Curve).trace ⊆ BankPair.rim _ by cases s; exacts [subset_union_left, subset_union_right]).trans (rim_trace (pre_of_ordered hW.enc.1))
  constructor
  · intro s t ht
    obtain ⟨c, hc, hb, r, W, hL, hW, hs⟩ := key s t ht
    have hne : ∀ x ∈ (W s).trace, x ≠ pt 0 := fun x hx => by
      obtain ⟨τ, -, e⟩ := arc_spots h hG.fused hL.lt.le (hsub hW s hx)
      rw [e, spot_wp]; exact wp_ne _
    have hcont : ContinuousOn (coverOut d.u) (W s).trace := fun x hx => (N59_2Fin.continuousAt_coverOut hu (hne x hx)).continuousWithinAt
    have hinj : InjOn (coverOut d.u) (W s).trace := fun x hx y hy e => by
      refine hW.inj (walk_closed s hx) (walk_closed s hy) ?_
      rw [N59_2Fin.coverDisk_ex d.u (hne x hx), N59_2Fin.coverDisk_ex d.u (hne y hy), (N59_2Fin.coverOut_eq_iff hu (hne x hx) (hne y hy)).1 e]
    have hfront : c.front d.K d.w d.g s = (W s).map (coverOut d.u) := by
      have h1 := hW.arm s
      have hin : ContinuousOn (coverIn d.u) (W s).trace := (N17_2Rev.continuous_exchange.comp_continuousOn hcont).congr fun x _ => by
        show coverIn d.u x = exchange (exchange (coverIn d.u x)); rw [N3_2.exchange_exchange]
      have h2 := congrArg (fun C : Curve => C.map exchange) h1
      rw [N60_4Fin.map_comp hin N17_2Rev.continuous_exchange.continuousOn] at h2
      refine Eq.trans ?_ h2
      show _ = ((c.front d.K d.w d.g s).map exchange).map exchange
      rw [N60_4Fin.map_comp N17_2Rev.continuous_exchange.continuousOn N17_2Rev.continuous_exchange.continuousOn]
      exact (N60_4Fin.map_self fun x _ => N3_2.exchange_exchange x).symm
    refine ⟨c, hc, hb, ?_, fun x hx hreal => nativeStep d c r h hG.fused hL x (hsub hW s (suffix_sub hs hx)) hreal⟩
    rw [hfront]
    exact suffix_on hcont hinj hs
  · intro s t ht
    obtain ⟨c, -, -, r, W, -, hW, hs⟩ := key s t ht
    exact hW.inj.mono ((suffix_sub hs).trans (walk_closed s))

end IGBlueprint.Lib.N65_2Fin
