import IGBlueprint.Lib.N8_3FinFini

/-!
# Node 8.3: a final change at a remote point

The exact frozen statement of `IGBlueprint.n8_3`, without hypotheses. The chords of `w` and of
`v n` with a last left change at `-L n` are coupled so that the second has, up to the exit from a
ball of radius tending to infinity, the same part as the first one moved by the rescaling of
node 8.1 (`pair_coupling`). If the first stage dies, its trace is bounded, and the second one is
the first one rescaled. If it survives, `survive` gives the common part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin

/-- **Node 8.3.** -/
theorem n8_3 (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hw : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w (fun n => (v n).lastLeft (L n)) J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => p.1.life < ⊤ → Align (ε n) p.1 p.2) ∧
      ∀ B, Beyond w B → HighProb J (fun n p => p.1.life = ⊤ → CommonCut B (L n) p.1 p.2) := by
  obtain ⟨ρ, J, hρ, hJ, hcut⟩ := pair_coupling hk hw hd hL hb
  have hr : ∀ n, ((v n).lastLeft (L n)).ready ∧ (lw (v n) (L n)).ready := fun n =>
    ready_lw (hw.2.1 n) (beyond_pos (hb n)) fun m hm => hb n _ (mem_marks_left hm)
  obtain ⟨ε, hε, hεb⟩ := fac_bound hw
  obtain ⟨H, hH, hH1, hH2⟩ := reader hk hw.1
  choose Hn hHn hHn1 hHn2 using fun n => reader hk (hr n).1
  obtain ⟨G, hG⟩ : ∃ G, Reads k (N6_3.seeded w) G := reader hk (ready_more hw.1)
  choose Gn hGn using fun n => (reader hk (hr n).2 : ∃ G, Reads k (lw (v n) (L n)) G)
  have hΨ : ∀ n, Measurable fun p : Curve × Curve => (H p.1, Hn n p.2) := fun n =>
    (hH.comp measurable_fst).prodMk ((hHn n).comp measurable_snd)
  have hf1 : ∀ n, ∀ᵐ p ∂J n, (H p.1).path = p.1 ∧ N7_3Fin.Facts w (H p.1) := fun n => by
    have := hH2
    rw [← (hJ n).1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have hf2 : ∀ n, ∀ᵐ p ∂J n, (Hn n p.2).path = p.2 ∧
      N7_3Fin.Facts ((v n).lastLeft (L n)) (Hn n p.2) := fun n => by
    have := hHn2 n
    rw [← (hJ n).2] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  refine ⟨fun n => (J n).map fun p => (H p.1, Hn n p.2), ε, fun n => ⟨?_, ?_⟩, hε, ?_, fun B hB => ?_⟩
  · rw [Measure.map_map measurable_fst (hΨ n), ← hH1, ← (hJ n).1,
      Measure.map_map hH measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd (hΨ n), ← hHn1 n, ← (hJ n).2,
      Measure.map_map (hHn n) measurable_snd]
    rfl
  · -- the first stage dies
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
    have hPμ : IsProbabilityMeasure (stageLaw k w) :=
      StageLaw.isProbabilityMeasure_stageLaw hk.1 hw.1.1
    obtain ⟨N, hN⟩ := exists_wide (μ := stageLaw k w) ((N7_2Fin.ae_facts hk hw.1).mono fun a h =>
      ⟨N2_5.continuous_eta_of_generated h.2.1, h.2.1⟩) hδ2
    filter_upwards [hcut.eventually (ge_mem_nhds hδ2), hε.eventually (gt_mem_nhds one_pos),
      hρ.eventually_gt_atTop (2 * (N : ℝ))] with n hn hε1 hρN
    have hpos : ∀ p, 0 < fac w (v n) p := fac_pos hw.1.1 (hw.2.1 n).1 (hw.2.2.2.1 n)
    let D : Sph → ℝ≥0 := fun p => ⟨fac w (v n) p, (hpos p).le⟩
    set T : Set (Stage × Stage) := {x | x.1.life = ⊤} ∪ ⋃ d ∈ range D, ScaledQ d with hT
    have hTm : MeasurableSet T :=
      ((PathMeasurable.measurable_life.comp measurable_fst) (measurableSet_singleton _)).union
      (MeasurableSet.biUnion ((range_fac_finite w (v n)).preimage NNReal.coe_injective.injOn |>.subset
        (by rintro _ ⟨p, rfl⟩; exact ⟨p, rfl⟩)).countable fun d _ => measurableSet_scaledQ d)
    have hTA : T ⊆ {x | x.1.life < ⊤ → Align (ε n) x.1 x.2} := by
      rintro x (hx | hx) hl
      · exact absurd hx hl.ne
      · obtain ⟨_, ⟨p, rfl⟩, h⟩ := mem_iUnion₂.1 hx
        exact (scaled_of_scaledQ h).align (hpos p) (hεb n p)
    refine (measure_mono (compl_subset_compl.2 hTA)).trans ?_
    rw [Measure.map_apply (hΨ n) hTm.compl]
    have hW : J n {p | H p.1 ∈ Wide N} ≤ δ / 2 := by
      refine le_trans (le_of_eq ?_) hN
      rw [← hH1, Measure.map_apply hH (measurableSet_wide _), ← (hJ n).1,
        Measure.map_apply measurable_fst (hH (measurableSet_wide _))]
      rfl
    have hsub : ((fun p : Curve × Curve => (H p.1, Hn n p.2)) ⁻¹' Tᶜ : Set (Curve × Curve)) ≤ᵐ[J n]
        ({p | cut (ρ n) (shiftC w (v n) p.1) ≠ cut (ρ n) p.2} ∪ {p | H p.1 ∈ Wide N} :
          Set (Curve × Curve)) := by
      filter_upwards [hf1 n, hf2 n] with p hp1 hp2 hp
      by_contra hno
      have hno1 : cut (ρ n) (shiftC w (v n) p.1) = cut (ρ n) p.2 := by
        by_contra h
        exact hno (.inl h)
      have hno2 : H p.1 ∉ Wide N := fun h => hno (.inr h)
      have hl : (H p.1).life ≠ ⊤ := fun h => hp (.inl h)
      have hd1 : fac w (v n) p.1.finish * N < ρ n := by
        have h1 := (abs_le.1 (hεb n p.1.finish)).2
        have h2 : fac w (v n) p.1.finish ≤ 2 := by linarith
        exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg N)).trans_lt hρN
      have hmiss := dilated_miss hp1.2.gen hl (hpos p.1.finish)
        (not_wide (cont_of hp1.2) hl hno2) hd1
      rw [hp1.1] at hmiss
      have he : p.2 = shiftC w (v n) p.1 := eq_of_cut hmiss hno1
      refine hp (.inr (mem_iUnion₂.2 ⟨_, ⟨p.1.finish, rfl⟩, ?_⟩))
      exact scaledQ_of hp1.2 hp2.2 (scaled_of_path hp1.2 hp2.2 (hpos p.1.finish)
        (by rw [hp1.1, hp2.1, he]; rfl))
    calc _ ≤ J n ({p | cut (ρ n) (shiftC w (v n) p.1) ≠ cut (ρ n) p.2} ∪ {p | H p.1 ∈ Wide N}) :=
          measure_mono_ae hsub
      _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hn hW)
      _ = δ := ENNReal.add_halves δ
  · -- the first stage survives
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨t, ht0, hev⟩ := survive hk hw ht hL hρ hJ hcut hG (Eventually.of_forall hGn) hB hδ
    filter_upwards [hev] with n hn
    have hTA : Ok t (B + 1) (L n) ⊆ {x | x.1.life = ⊤ → CommonCut B (L n) x.1 x.2} :=
      fun x hx hl => commonCut_of_ok ht0 (lt_add_one B) hx hl
    refine (measure_mono (compl_subset_compl.2 hTA)).trans ?_
    rw [Measure.map_apply (hΨ n) (measurableSet_ok _ _ _).compl]
    refine le_trans (measure_mono_ae ?_) hn
    have hg1 : ∀ᵐ p ∂J n, (G p.1).path = p.1 ∧ N7_3Fin.Facts (N6_3.seeded w) (G p.1) := by
      have := hG.2.2
      rw [N6_3.chordal_more hk.1 hw.1.1, ← (hJ n).1] at this
      exact ae_of_ae_map measurable_fst.aemeasurable this
    have hg2 : ∀ᵐ p ∂J n, (Gn n p.2).path = p.2 ∧
        N7_3Fin.Facts (lw (v n) (L n)) (Gn n p.2) := by
      have := (hGn n).2.2
      rw [lw, N6_3.chordal_more hk.1 (hr n).1.1, ← (hJ n).2] at this
      exact ae_of_ae_map measurable_snd.aemeasurable this
    filter_upwards [hf1 n, hf2 n, hg1, hg2] with p h1 h2 h3 h4 hp hok
    exact hp (ok_congr (same_of_path h1.2 h3.2 (h1.1.trans h3.1.symm))
      (same_of_path h2.2 h4.2 (h2.1.trans h4.1.symm)) (cont_of h1.2) (cont_of h2.2) hok)

end IGBlueprint.Lib.N8_3Fin
