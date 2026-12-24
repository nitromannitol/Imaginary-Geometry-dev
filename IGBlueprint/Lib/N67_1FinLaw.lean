import IGBlueprint.Lib.N67_1FinStp

/-!
# Node 67.1: the stopping law and the exchange of the stopped arms

`stop_of_first`: if the bank has a first visit of the stop set, the matching access is this visit, and the stopped arm is the image of the bank up to it.
`Two.arms`: the stopped arms of the two sheets are exchanged. `both_of_two`: the two claims of 67.1 for one field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Loaded arc_simple)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N56_9Fin (stopSet Ban img img_run img_part map_img exists_cand part_mid)
open IGBlueprint.Lib.StrongMarkov (phr phr_mem monotone_phr)

export IGBlueprint.Lib.N56_9Fin (geometricBanks stoppedBank stopCandidates matchingAccess stoppedArm stoppingLaw stopsExchange)

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ} {g : HField} {s : Side}

/-- **The matching access is the first visit of the stop set.** -/
theorem stop_of_first (hu : u ∈ H) (h : Ban u (geometricBanks K w u g s)) (hs : (geometricBanks K w u g s).Simple) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1)
    (hS : (geometricBanks K w u g s).run T ∈ stopSet w s.opp (s.select 0 (-1)) u)
    (hl : ∀ t ∈ Ioo (0 : ℝ) 1, (geometricBanks K w u g s).run t ∈ stopSet w s.opp (s.select 0 (-1)) u → T ≤ t) :
    (matchingAccess K w u g s ∈ stopCandidates K w u g s (stoppedBank K w u g s) ∧
      IsLeast (StopAccess.time '' stopCandidates K w u g s (stoppedBank K w u g s)) (matchingAccess K w u g s).time ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, ((geometricBanks K w u g s).part 0 t).Simple ∧ ((geometricBanks K w u g s).part 0 t).map (coverIn u) = stoppedArm K w u g s) ∧
    stoppedArm K w u g s = ((geometricBanks K w u g s).part 0 T).map (coverIn u) := by
  set c := geometricBanks K w u g s with hc
  set p := img _ c h.cont with hp
  have hL := h.clock_pos hu
  have hX : stoppedBank K w u g s = Curve.ofRaw p := map_img h.cont
  have hXL : 0 < N1_1.Lc (stoppedBank K w u g s) := by rw [hX]; exact StrongMarkov.Lc_ofRaw_pos hL
  -- the time of a candidate
  have hcand : ∀ b ∈ stopCandidates K w u g s (stoppedBank K w u g s), phr p T ≤ b.time := fun b hb => by
    obtain ⟨hm, hsh, t, ht, hv, hlap, hpart⟩ := hb
    have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    have htS : c.run t ∈ stopSet w s.opp (s.select 0 (-1)) u := by
      refine ⟨?_, ?_⟩
      · rw [← hv, hm.2.2.2.1]; exact ⟨_, ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩, rfl⟩
      · rw [← hsh]; exact hlap
    have e : (stoppedBank K w u g s).part 0 b.time = (stoppedBank K w u g s).part 0 (phr p t) := hpart.trans (img_part h.cont hL htI).symm
    have hbI : b.time ∈ unitInterval := ⟨hm.2.1.1.le, hm.2.1.2.le⟩
    have e1 : phr p t = b.time := by
      rcases le_total b.time (phr p t) with h1 | h1
      · exact part_mid hbI (phr_mem p t) h1 le_rfl hXL e
      · exact (part_mid (phr_mem p t) hbI h1 le_rfl hXL e.symm).symm
    exact e1 ▸ monotone_phr p (hl t ht htS)
  obtain ⟨a₀, ha₀, e₀⟩ := exists_cand hu h hT hS
  have hle : IsLeast (StopAccess.time '' stopCandidates K w u g s (stoppedBank K w u g s)) a₀.time :=
    ⟨mem_image_of_mem _ ha₀, by rintro _ ⟨b, hb, rfl⟩; exact e₀.trans_le (hcand b hb)⟩
  obtain ⟨h1, h2⟩ : matchingAccess K w u g s ∈ stopCandidates K w u g s (stoppedBank K w u g s) ∧
      IsLeast (StopAccess.time '' stopCandidates K w u g s (stoppedBank K w u g s)) (matchingAccess K w u g s).time :=
    Classical.epsilon_spec (p := fun a : StopAccess => a ∈ stopCandidates K w u g s (stoppedBank K w u g s) ∧
      IsLeast (StopAccess.time '' stopCandidates K w u g s (stoppedBank K w u g s)) a.time) ⟨a₀, ha₀, hle⟩
  have h3 : (matchingAccess K w u g s).time = phr p T := (h2.unique hle).trans e₀
  have h4 : stoppedArm K w u g s = (c.part 0 T).map (coverIn u) := by
    show (stoppedBank K w u g s).part 0 (matchingAccess K w u g s).time = _
    rw [h3]; exact img_part h.cont hL ⟨hT.1.le, hT.2.le⟩
  exact ⟨⟨h1, h2, T, hT, arc_simple hs le_rfl hT.1 hT.2.le, h4.symm⟩, h4⟩

/-- The inward image of the translated curve. -/
theorem map_gap_in {c : Curve} (hu : u ∈ H) (n : ℤ) (k : ContinuousOn (coverOut u) c.trace) :
    (c.map (tr (gap u n))).map (coverIn (-u⁻¹)) = (c.map (coverIn u)).map exchange := by
  have e1 : ∀ v : ℂ, coverIn v = exchange ∘ coverOut v := fun v => funext fun x => (N3_2.exchange_exchange (coverIn v x)).symm
  have k' : ContinuousOn (coverIn u) c.trace := by rw [e1]; exact ex_cont.comp_continuousOn k
  have k1 := cont_tr hu n k
  have k2 : (c.map (tr (gap u n))).map (coverIn (-u⁻¹)) = ((c.map (tr (gap u n))).map (coverOut (-u⁻¹))).map exchange := by
    rw [e1, map_map' k1 ex_cont.continuousOn]
  have k3 : (c.map (coverIn u)).map exchange = c.map (coverOut u) := map_map' k' ex_cont.continuousOn
  rw [k2, map_gap hu n k, ex_ex', k3]

/-- **The two claims of 67.1 for one field.** -/
theorem both_of_two {G Q E} (hC : Loaded (dual K) C G Q E) (hb : ∀ s, Ban u (geometricBanks K w u g s))
    (hb' : ∀ s, Ban (-u⁻¹) (geometricBanks K (w.complement K) (-u⁻¹) (exchangeSigned K g) s))
    (h : ∀ s : Side, Two C K w z u g s (geometricBanks K w u g s) (geometricBanks K (w.complement K) (-u⁻¹) (exchangeSigned K g) s.opp)) :
    stoppingLaw K w u g ∧ stopsExchange K w u g := by
  have hu := (h .left).one.up
  refine ⟨fun s => ?_, fun s => ?_⟩
  · obtain ⟨T, hT, -, -, h1, h2, -⟩ := (h s).first_stop hC
    exact (stop_of_first hu (hb s) (h s).one.simple hT h1 h2).1
  · obtain ⟨T, hT, T', hT', h1, h2, h3, h4, h5⟩ := (h s).first_stop hC
    have e : localCoord exchange u = -u⁻¹ := by
      show value (exchange (pt u)) = _
      rw [N33_1Fin.exchange_pt (h_ne hu)]; rfl
    show stoppedArm K (w.complement K) (localCoord exchange u) (exchangeSigned K g) s.opp = _
    rw [e, (stop_of_first (h s).two.up (hb' s.opp) (h s).two.simple hT' h3 h4).2, (stop_of_first hu (hb s) (h s).one.simple hT h1 h2).2, h5]
    exact map_gap_in hu _ ((h s).one.cont.mono (part_sub le_rfl hT.1.le hT.2.le))

end IGBlueprint.Lib.N67_1Fin
