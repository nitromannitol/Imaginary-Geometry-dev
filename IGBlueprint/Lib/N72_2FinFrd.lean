import IGBlueprint.Lib.N72_2FinFrh

/-!
# Node 72.2, `FreshStep`: the limit band in the closed disc

`disc_limit`: `limit` for a path in the closed disc from `-1` which may touch the circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N60_4Fin
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen Emb pre_of_ordered fill_of disk_closed run_mem mem0 mem1 compl_fill mem_cdisc fill_mono first_run)

local notation "I" => unitInterval

variable {Y : Curve} {Z : BankPair} {K : ℝ} {C : Chamber}

/-- The affine map keeps bands in the disc. -/
theorem small_band (hZ : Z.bandLaw K Y) :
    (Z.projected small).bandLaw K (Y.map small) ∧ (Z.projected small).disks = (fun C => C.image small) '' Z.disks :=
  band_map small hZ.1 (emb_aff _ fun _ hC => disks_off hZ.2.2.1 hC) (by rintro _ ⟨x, hx, rfl⟩; exact small_cdisc (hZ.2.2.1 hx)) hZ.2.2.2

/-- And back, if the path is in the disc. -/
theorem small_back (hY : Y.trace ⊆ closure disc) (hZ : Z.bandLaw K (Y.map small)) :
    (Z.projected small.symm).bandLaw K Y ∧ (Z.projected small.symm).disks = (fun C => C.image small.symm) '' Z.disks := by
  have h := band_map (K := K) small.symm hZ.1 (emb_aff_symm _ fun _ hC => disks_off hZ.2.2.1 hC) ?_ hZ.2.2.2
  · rwa [map_symm] at h
  · rw [hZ.2.1, traceH, fillH small small_pole, ← image_comp, show (small.symm : Sph → Sph) ∘ small = id from funext small.symm_apply_apply, image_id,
      disk_one, ← fill_disk 0 zero_le_one, ← disk_one]
    exact fill_mono hY

/-- **The limit band in the closed disc.** -/
theorem disc_limit (h0 : Y.start = pt (-1)) (hs : Y.trace ⊆ closure disc) (h1 : Y.times Y.finish = {1}) (P : ℝ → BankPair → Prop)
    (hP : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ σ ∈ Ioo a b, ∃ W : BankPair, W.bandLaw K (Y.part 0 σ) ∧ P σ W) :
    ∃ Z : BankPair, Z.bandLaw K Y ∧
      (∀ C ∈ Z.disks, Y.finish ∉ closure C.U → ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ V : BankPair, V.bandLaw K (Y.part 0 ρ) ∧ P ρ V ∧ C ∈ V.disks ∧
        C.piece (Y.part 0 ρ) = C.piece Y ∧ ∀ s, TailAt (Z s) (V s) C.leave) ∧
      ∀ B : Set Sph, Y.finish ∈ interior B → ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ V, P ρ V ∧ Y.run ρ ∈ B ∧ Y.trace \ B = (Y.part 0 ρ).trace \ B ∧
        planarFill Y.trace \ B = planarFill (Y.part 0 ρ).trace \ B := by
  obtain ⟨α, hα⟩ := seenH small Y
  set Y' := Y.map small with hY'
  have hpart : ∀ {τ}, τ ∈ I → Y'.part 0 (α τ) = (Y.part 0 τ).map small := fun {τ} hτ => by
    have := hα.part mem0 hτ hτ.1
    rwa [hα.zero] at this
  have hfin : Y'.finish = small Y.finish := hα.finish
  have hdense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ ρ ∈ Ioo a b, ∃ V : BankPair, V.bandLaw K (Y'.part 0 ρ) ∧
      ∃ τ ∈ Ioo (0 : ℝ) 1, ρ = α τ ∧ ∃ A : BankPair, P τ A ∧ A.bandLaw K (Y.part 0 τ) ∧ V = A.projected small := by
    intro a b ha hab hb
    obtain ⟨a, ha', rfl⟩ := hα.surj ⟨ha, hab.le.trans hb⟩
    obtain ⟨b, hb', rfl⟩ := hα.surj ⟨ha.trans hab.le, hb⟩
    obtain ⟨τ, hτ, A, hA, hPA⟩ := hP a b ha'.1 ((hα.mono.lt_iff_lt ha' hb').1 hab) hb'.2
    have hτ' : τ ∈ Ioo (0 : ℝ) 1 := ⟨ha'.1.trans_lt hτ.1, hτ.2.trans_le hb'.2⟩
    have hτI := Ioo_subset_Icc_self hτ'
    refine ⟨α τ, ⟨hα.mono ha' hτI hτ.1, hα.mono hτI hb' hτ.2⟩, A.projected small, ?_, τ, hτ', rfl, A, hPA, hA, rfl⟩
    rw [hpart hτI]
    exact (small_band hA).1
  have hF : Fresh K Y' := by
    have hst : Y'.start = pt (-1) := by rw [hα.start, h0, small_start]
    refine ⟨hst ▸ start_disc, hst ▸ (by rw [mem_cdisc]; simp), ?_, ?_, fun a b ha hab hb => ?_⟩
    · rw [hst, hα.trace]
      rintro _ ⟨x, hx, rfl⟩
      exact small_disc (hs hx)
    · rw [hfin, hα.times (z := Y.finish) (run_mem Y mem1), h1, image_singleton, hα.one]
    · obtain ⟨ρ, hρ, V, hV, -⟩ := hdense a b ha hab hb
      exact ⟨ρ, hρ, V, hV⟩
  obtain ⟨Z', hZ', hd, hl⟩ := limit hF _ hdense
  obtain ⟨hZ, hZd⟩ := small_back hs hZ'
  refine ⟨Z'.projected small.symm, hZ, fun C hC hf => ?_, fun B hB => ?_⟩
  · rw [hZd] at hC
    obtain ⟨C', hC', rfl⟩ := hC
    obtain ⟨ρ, -, V, hV, ⟨τ, hτ, rfl, A, hPA, hA, rfl⟩, hCV, hpc, htl⟩ := hd C' hC' fun h => hf (by
      show _ ∈ closure (small.symm '' C'.U)
      rw [← small.symm.image_closure]
      exact ⟨_, h, by rw [hfin, small.symm_apply_apply]⟩)
    have hτI := Ioo_subset_Icc_self hτ
    have hdA := (small_band hA).2
    rw [hdA] at hCV
    obtain ⟨D, hD, rfl⟩ := hCV
    have e : (D.image small).image small.symm = D := image_symm small D
    refine ⟨τ, hτ, A, hA, hPA, by show (D.image small).image small.symm ∈ _; rwa [e], ?_, fun s => ?_⟩
    · show Chamber.piece ((D.image small).image small.symm) _ = Chamber.piece ((D.image small).image small.symm) _
      have hc' := hZ.1.2.2.2.2.2.1.1 D (hZd ▸ ⟨D.image small, hC', e⟩)
      have hc := hA.1.2.2.2.2.2.1.1 D hD
      have p1 : (Y.part 0 τ).precedes D.enter D.leave := ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1.le⟩
      have p2 : Y.precedes D.enter D.leave := ⟨hc'.2.1, hc'.2.2.1, hc'.2.2.2.1.le⟩
      rw [e, ← map_symm small (D.piece (Y.part 0 τ)), ← map_symm small (D.piece Y), ← piece_mapH small p1, ← piece_mapH small p2]
      rw [← hpart hτI, hpc]
    · have h3 := (htl s).map (F := small.symm) (hZ'.1.1 s).1 (hV.1.1 s).1 small.symm.continuous.continuousOn small.symm.injective.injOn
        small.symm.continuous.continuousOn small.symm.injective.injOn
      have h4 : ((A.projected small) s).map small.symm = A s := map_symm small (A s)
      rwa [h4] at h3
  · obtain ⟨-, V, ⟨τ, hτ, rfl, A, hPA, hA, rfl⟩, hL⟩ := hl (small '' B) (by
      rw [hfin, ← small.image_interior]; exact mem_image_of_mem _ hB)
    have hτI := Ioo_subset_Icc_self hτ
    have hmem : ∀ {t}, t ∈ Icc τ 1 → Y.run t ∈ B := fun {t} ht => by
      have htI : t ∈ I := ⟨hτ.1.le.trans ht.1, ht.2⟩
      have := hL.near ⟨α t, ⟨hα.mono.monotoneOn hτI htI ht.1, (hα.mem htI).2⟩, rfl⟩
      rw [hα.run t htI] at this
      exact small.injective.mem_set_image.1 this
    refine ⟨τ, hτ, A, hPA, hmem ⟨le_rfl, hτ.2.le⟩, ?_, ?_⟩
    · rw [cut_trace Y hτI]
      ext z
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hz⟩
        exact ⟨⟨t, ⟨ht.1, le_of_not_ge fun h => hz (hmem ⟨h, ht.2⟩)⟩, rfl⟩, hz⟩
      · rintro ⟨⟨t, ht, rfl⟩, hz⟩
        exact ⟨⟨t, ⟨ht.1, ht.2.trans hτ.2.le⟩, rfl⟩, hz⟩
    · have h := hL.fill 1 ⟨hL.lt.le, le_rfl⟩
      rw [StrongMarkov.part_zero_one', hpart hτI, hY', traceH, traceH, fillH _ small_pole, fillH _ small_pole,
        ← image_sdiff small.injective, ← image_sdiff small.injective] at h
      exact small.injective.image_injective h

end IGBlueprint.Lib.N72_2Fin
