import IGBlueprint.Lib.N69_3FinJwo
import IGBlueprint.Lib.N42_1FinMWord

/-!
# Node 69.3, `JunctStep`: strands which must end

**`die`**: a strand whose total is at most `-2` on one side, and above `-2` on the other side, does not live for ever. **`held_die`**: the same for a held stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N8_2Fin (total_site)

attribute [-instance] curveTopology

variable {k : ℝ} {w : Word}

/-- The last site on a side with a small total. -/
theorem last_site (hw : w.ready) (ht : w.total .right ≤ -2) :
    ∃ x : ℝ, 0 < x ∧ IsGreatest (w.sites .right) x ∧ ∀ r, x ≤ r → w.cum .right r = w.total .right := by
  have h0 := (N42_1Fin.ready_iff.1 hw).2 .right
  have hfin : (w.sites .right).Finite := by
    refine (List.finite_toSet ((w.atSide .right).map Prod.fst)).subset fun x hx => ?_
    obtain ⟨b, hb⟩ := hx
    exact List.mem_map.2 ⟨_, hb, rfl⟩
  have hne : (w.sites .right).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : w.atSide .right = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm =>
      (h ▸ (⟨m.2, hm⟩ : m.1 ∈ w.sites .right) : m.1 ∈ (∅ : Set ℝ))
    rw [N8_3Fin.total_eq_sum, h1] at ht
    norm_num at ht
  obtain ⟨x, hx, hmax⟩ := hfin.isCompact.exists_isGreatest hne
  have hc : ∀ r, x ≤ r → w.cum .right r = w.total .right := fun r hr => by
    rw [N14_1.cum_list', N8_3Fin.total_eq_sum]
    congr 1
    refine List.map_congr_left fun m hm => ite_eq_left ?_
    have h1 : 0 ≤ m.1 := N14_1.right_nonneg hw.1 (m := m) hm
    rw [abs_of_nonneg h1]
    exact (hmax ⟨m.2, hm⟩).trans hr
  refine ⟨x, ?_, ⟨hx, hmax⟩, hc⟩
  obtain ⟨b, hb⟩ := hx
  refine lt_of_le_of_ne (N14_1.right_nonneg hw.1 (m := (x, b)) hb) fun e => ?_
  rw [hc 0 (by rw [← e])] at h0
  linarith

/-- As `N8_2Fin.die_right`, with the boundary value `-2`. -/
theorem die_right (hk : ordinary k) (hw : w.ready) (ht : w.total .right ≤ -2) (hl : -2 < w.total .left) :
    ∀ᵐ a ∂stageLaw k w, a.life ≠ ⊤ := by
  obtain ⟨x, hx0, hx, hc⟩ := last_site hw ht
  have hr : w.total .right < avoid k := by unfold avoid; linarith [hk.1]
  have h26 := IGBlueprint.n2_6 k w hk.1 hw hr hl x hx
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, -⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have hR : Runs k w e.law X := ⟨hXm, ⟨F, B, hSC.1, hSC.2.1.1⟩, hfg⟩
  have hlaw : e.law.map X = stageLaw k w :=
    (N2_3.isStageLaw_unique hk.1 hw.1 (N2_6.isStageLaw_stageLaw hk.1 hw.1)
      ⟨e, X, hR, hXm.aemeasurable, rfl⟩).symm
  have h28 := IGBlueprint.n2_8 k w hk hw
  rw [← hlaw] at h28 h26
  rw [← hlaw]
  have hm : MeasurableSet {a : Stage | a.life ≠ ⊤} :=
    (N2_5.measurable_stage_obs.2.2 (measurableSet_singleton ⊤)).compl
  rw [ae_map_iff hXm.aemeasurable hm]
  filter_upwards [ae_of_ae_map hXm.aemeasurable h28, ae_of_ae_map hXm.aemeasurable h26,
    hSC.2.1.1.2.2.2.2, hfg] with ω h1 h2 hp hg
  rcases h2 with h2 | ⟨t, ht'⟩ | h2
  · exact absurd h2 hx0.ne'
  · intro hl
    have h4 := h1.2.2 .right x (by simpa [Side.ray, Side.sign] using hx0) t ht'
    have h5 := N5_2Fin.legal_record hw.1 hg.2 hp (by rw [hl]; exact ENNReal.coe_lt_top) h4.1
    rw [abs_of_pos hx0] at h4
    rw [hc _ h4.2] at h5
    linarith
  · exact h2.1.ne

theorem total_swap (w : Word) (s : Side) : w.swap.total s = w.total s.opp := by
  obtain ⟨r, h1, h2⟩ := ((N8_4Fin.cum_total w.swap s).and (N8_4Fin.cum_total w s.opp)).exists
  rw [← h1, ← h2]
  exact N5_4.cum_swap w s r

/-- **A strand with a killing total on one side ends.** -/
theorem die (hk : ordinary k) {s : Side} (hw : w.ready) (ht : w.total s ≤ -2) (hl : -2 < w.total s.opp) : ∀ᵐ a ∂stageLaw k w, a.life ≠ ⊤ := by
  cases s
  · have h1 := die_right hk (N5_4.swap_ready w hw) (by rw [total_swap]; exact ht) (by rw [total_swap]; exact hl)
    rw [N9_4Fin.stageLaw_swap hk.1 hw.1] at h1
    exact ae_of_ae_map N1_1.measurable_reflStage.aemeasurable h1
  · exact die_right hk hw ht hl

theorem meas_total (s : Side) : Measurable fun w : Word => w.total s := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (w : Word) => w.cum s n) (fun n => N42_1Fin.measurable_cum measurable_id s measurable_const) ?_
  refine tendsto_pi_nhds.2 fun w => ?_
  exact tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually (N8_4Fin.cum_total w s)).mono fun n hn => hn.symm)

/-- **A held stage with a killing total ends.** -/
theorem held_die (hk : flowing k) {T : Type} [MeasurableSpace T] {P : Measure T} {A : T → HeldStage} (h : heldLaw k P A) :
    ∀ᵐ x ∂P, ∀ s, (A x).w.total s ≤ -2 → -2 < (A x).w.total s.opp → (A x).X.life ≠ ⊤ := by
  obtain ⟨κ, h1, h2⟩ := h
  refine ae_all_iff.2 fun s => ?_
  let U : Set (Word × (ℕ → ℝ)) := {b | b.1.total s ≤ -2 ∧ -2 < b.1.total s.opp}
  have hU : MeasurableSet U := (measurableSet_le ((meas_total s).comp measurable_fst) measurable_const).inter
    (measurableSet_lt measurable_const ((meas_total s.opp).comp measurable_fst))
  have hL : MeasurableSet {p : Stage × HField | p.1.life = ⊤} := measurable_fst (N2_5.measurable_stage_obs.2.2 (measurableSet_singleton ⊤))
  have h3 := h1.2.2.2.2 U _ hU hL
  have h4 : ∀ᵐ x ∂P, x ∈ (fun x => ((A x).w, (A x).probes)) ⁻¹' U → κ ((A x).w, (A x).probes) {p : Stage × HField | p.1.life = ⊤} = 0 := by
    filter_upwards [ae_of_ae_map h1.1 h2] with x hx hU
    refine hx.2 ?_
    have h5 := die ⟨hk.1, hk.2.le⟩ hx.1 hU.1 hU.2
    rw [← N15_6.coupled_fst hk.1 hx.1.1] at h5
    exact ae_iff.1 ((ae_of_ae_map measurable_fst.aemeasurable h5).mono fun p hp => hp) |> fun h => by simpa using h
  rw [lintegral_congr_ae ((ae_restrict_iff'₀ (h1.1.nullMeasurableSet_preimage hU)).2 h4), lintegral_zero] at h3
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with x hx a1 a2 a3
  exact hx ⟨⟨a1, a2⟩, a3⟩

end IGBlueprint.Lib.N69_3Fin
