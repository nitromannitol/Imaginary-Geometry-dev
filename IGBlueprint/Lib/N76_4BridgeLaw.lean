import IGBlueprint.Lib.N76_4Defs

/-! Node 76.4: the bridge law fixes the law of the whole configuration, and all its beads are
good. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

/-- The laws of two random measures agree if all their finite families of evaluations do. -/
theorem measure_law_ext {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {R R' : Measure Ω} [IsFiniteMeasure R] [IsFiniteMeasure R'] {X : Ω → Measure α}
    (hX : Measurable X)
    (h : ∀ I : Finset {s : Set α // MeasurableSet s},
      R.map (fun ω => fun s : I => X ω s.1.1) = R'.map (fun ω => fun s : I => X ω s.1.1)) :
    R.map X = R'.map X := by
  set Φ : Measure α → {s : Set α // MeasurableSet s} → ℝ≥0∞ := fun μ s => μ s.1 with hΦ
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun s => Measure.measurable_coe s.2
  have hcomap : (Measure.instMeasurableSpace : MeasurableSpace (Measure α)) =
      MeasurableSpace.comap Φ MeasurableSpace.pi := by
    refine le_antisymm (iSup₂_le fun s hs => ?_) hΦm.comap_le
    have e : (fun μ : Measure α => μ s) = (fun v => v ⟨s, hs⟩) ∘ Φ := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  have key : R.map (Φ ∘ X) = R'.map (Φ ∘ X) := by
    have hm : Measurable (Φ ∘ X) := hΦm.comp hX
    refine IsProjectiveLimit.unique
      (P := fun I => R.map (fun ω => fun s : I => X ω s.1.1)) (fun I => ?_) (fun I => ?_)
    · rw [Measure.map_map (Finset.measurable_restrict I) hm]
      rfl
    · rw [Measure.map_map (Finset.measurable_restrict I) hm]
      exact (h I).symm
  refine Measure.ext fun A hA => ?_
  rw [hcomap] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have h1 := congrArg (fun μ => μ B) key
  simp only [Measure.map_apply (hΦm.comp hX) hB] at h1
  have hAm : MeasurableSet (Φ ⁻¹' B) := hΦm hB
  rw [Measure.map_apply hX hAm, Measure.map_apply hX hAm]
  exact h1

theorem configuration_tendsto {t : ℕ → ℝ} {T : ℝ} (hmono : Monotone t) (hlt : ∀ m, t m < T)
    (hlim : Tendsto t atTop (𝓝 T)) (D : BeadSequence) {s : Set (ℝ × Fld quantumStrip)}
    (hs : MeasurableSet s) :
    Tendsto (fun m => bridgeConfiguration (t m) D s) atTop (𝓝 (bridgeConfiguration T D s)) := by
  set f : ℕ → ℕ → ℝ≥0∞ := fun m n => if (D n).1 ∈ Ioo 0 (t m) then
    s.indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞) ((D n).1, (D n).2.field) else 0 with hf
  have hfm : Monotone f := by
    intro a b hab n
    simp only [hf]
    split
    · rename_i h
      rw [if_pos (show (D n).1 ∈ Ioo 0 (t b) from ⟨h.1, h.2.trans_le (hmono hab)⟩)]
    · exact zero_le
  have hsup : ∀ n, (⨆ m, f m n) = if (D n).1 ∈ Ioo 0 T then
      s.indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞) ((D n).1, (D n).2.field) else 0 := by
    intro n
    split
    · rename_i h
      refine le_antisymm (iSup_le fun m => ?_) ?_
      · simp only [hf]
        split
        · exact le_rfl
        · exact zero_le
      · obtain ⟨m, hm⟩ := (hlim.eventually_const_lt h.2).exists
        refine le_iSup_of_le m (le_of_eq ?_)
        simp only [hf]
        rw [if_pos (show (D n).1 ∈ Ioo 0 (t m) from ⟨h.1, hm⟩)]
    · rename_i h
      refine le_antisymm (iSup_le fun m => ?_) (zero_le)
      simp only [hf]
      rw [if_neg fun h' => h ⟨h'.1, h'.2.trans (hlt m)⟩]
  have e : ∀ m, bridgeConfiguration (t m) D s = ∫⁻ n, f m n ∂Measure.count := fun m => by
    rw [lintegral_count, configuration_apply _ _ hs]
  have eT : bridgeConfiguration T D s = ⨆ m, bridgeConfiguration (t m) D s := by
    simp only [e]
    rw [← lintegral_iSup (fun m => measurable_of_countable _) hfm, lintegral_count,
      configuration_apply _ _ hs]
    exact tsum_congr fun n => (hsup n).symm
  rw [eT]
  refine tendsto_atTop_iSup fun a b hab => ?_
  rw [e, e]
  exact lintegral_mono (hfm hab)

/-- The bridge law fixes the law of the whole configuration before `T`. -/
theorem bridge_config (γ T ℓ : ℝ) (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (R R' : Measure BeadSequence) (hR : bridgeBeads γ T ℓ P q R)
    (hR' : bridgeBeads γ T ℓ P q R') :
    R.map (bridgeConfiguration T) = R'.map (bridgeConfiguration T) := by
  haveI := hR.1
  haveI := hR'.1
  rcases le_or_gt T 0 with hT | hT
  · have e : bridgeConfiguration T = fun _ => (0 : Measure (ℝ × Fld quantumStrip)) := by
      funext D
      rw [bridgeConfiguration]
      have h0 : ∀ n, (D n).1 ∉ Ioo 0 T := fun n h => (h.1.trans h.2).not_ge hT
      simp only [h0, if_false, Measure.sum_zero]
    rw [e, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  set t : ℕ → ℝ := fun m => T - T / (m + 2) with ht
  have hpos : ∀ m : ℕ, (0 : ℝ) < m + 2 := fun m => by positivity
  have htm : ∀ m, t m ∈ Ioo 0 T := by
    intro m
    have h1 : T / (m + 2) < T :=
      div_lt_self hT (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)
    have h2 : 0 < T / (m + 2) := div_pos hT (hpos m)
    exact ⟨by simp only [ht]; linarith, by simp only [ht]; linarith⟩
  have hmono : Monotone t := by
    intro a b hab
    have : T / ((b : ℝ) + 2) ≤ T / ((a : ℝ) + 2) :=
      div_le_div_of_nonneg_left hT.le (hpos a) (by exact_mod_cast Nat.add_le_add_right hab 2)
    simp only [ht]
    linarith
  have hlim : Tendsto t atTop (𝓝 T) := by
    have h1 : Tendsto (fun m : ℕ => T / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [ht, sub_zero] using h1.const_sub T
  refine measure_law_ext (config_measurable T) fun I => ?_
  set V : ℝ → BeadSequence → (I → ℝ≥0∞) := fun u D s => bridgeConfiguration u D s.1.1 with hV
  have hVm : ∀ u, Measurable (V u) := fun u => measurable_pi_iff.2 fun s =>
    (Measure.measurable_coe s.1.2).comp (config_measurable u)
  have hfin : ∀ m, R.map (V (t m)) = R'.map (V (t m)) := by
    intro m
    set E : Measure (ℝ × Fld quantumStrip) → (I → ℝ≥0∞) := fun μ s => μ s.1.1 with hE
    have hEm : Measurable E := measurable_pi_iff.2 fun s => Measure.measurable_coe s.1.2
    have e : V (t m) = E ∘ bridgeConfiguration (t m) := rfl
    rw [e, ← Measure.map_map hEm (config_measurable _),
      ← Measure.map_map hEm (config_measurable _), hR.2.2 _ (htm m), hR'.2.2 _ (htm m)]
  have hptw : ∀ D, Tendsto (fun m => V (t m) D) atTop (𝓝 (V T D)) := fun D =>
    tendsto_pi_nhds.2 fun s =>
      configuration_tendsto hmono (fun m => (htm m).2) hlim D s.1.2
  change R.map (V T) = R'.map (V T)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hint : ∀ (Q : Measure BeadSequence) [IsFiniteMeasure Q],
      Tendsto (fun m => ∫ v, g v ∂Q.map (V (t m))) atTop (𝓝 (∫ v, g v ∂Q.map (V T))) := by
    intro Q _
    have e : ∀ u, ∫ v, g v ∂Q.map (V u) = ∫ D, g (V u D) ∂Q := fun u =>
      integral_map (hVm u).aemeasurable g.continuous.aestronglyMeasurable
    simp only [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun m => (g.continuous.measurable.comp (hVm _)).aestronglyMeasurable)
      (integrable_const _) (fun m => ae_of_all _ fun D => g.norm_coe_le_norm _)
      (ae_of_all _ fun D => (g.continuous.tendsto _).comp (hptw D))
  refine tendsto_nhds_unique (hint R) ?_
  simp only [hfin]
  exact hint R'

/-- All beads of a bridge before `T` are good. -/
theorem marks_good (γ W T ℓ : ℝ) (hdisk : DiskReadings γ W)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) (hP : quantumWedge γ W P)
    (R : Measure BeadSequence) (hR : bridgeBeads γ T ℓ P q R) :
    ∀ᵐ D ∂R, ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ := by
  obtain ⟨-, N, hN, hpos, hpoisson⟩ := hP
  obtain ⟨hsf, hgood⟩ := hdisk.2.2.2 N hN
  haveI := hsf
  set bad : Set (Fld quantumStrip) := {k | ¬(centeredStrip γ k ∧ StripReadings γ k)} with hbad
  set B := toMeasurable N bad with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBN : N B = 0 := by
    rw [hB, measure_toMeasurable]
    exact ae_iff.1 hgood
  set A : Set (ℝ × Fld quantumStrip) := univ ×ˢ B with hA
  have hAm : MeasurableSet A := MeasurableSet.univ.prod hBm
  have hI : (volume.restrict (Ioi (0 : ℝ))).prod N A = 0 := by
    rw [hA, Measure.prod_prod, hBN, mul_zero]
  have h1 := hpoisson 1 (fun _ => A) (fun _ => hAm) (fun i k h => (h (Subsingleton.elim i k)).elim)
    (fun _ => by rw [hI]; exact ENNReal.zero_lt_top)
  obtain ⟨hfin, -, hlaw⟩ := h1
  have hP0 : ∀ᵐ D ∂P, bridgeConfiguration T D A = 0 ∧ ∀ u, bridgeConfiguration u D A = 0 := by
    have hc := hlaw 0
    rw [hI] at hc
    have hz : ∀ᵐ D ∂P, ({n | ((D n).1, (D n).2.field) ∈ A}).encard.toNat = 0 := by
      have h2 : ∀ᵐ k ∂poissonMeasure (0 : ℝ≥0∞).toNNReal, k = 0 := by
        refine (ae_iff_prob_eq_one (measurableSet_singleton (0 : ℕ)).mem).2 ?_
        change poissonMeasure (0 : ℝ≥0∞).toNNReal {0} = 1
        rw [poissonMeasure_singleton]
        simp
      rw [← hc.2] at h2
      exact ae_of_ae_map hc.1 h2
    filter_upwards [hz, hfin] with D hD hDf
    have hemp : {n | ((D n).1, (D n).2.field) ∈ A} = ∅ := by
      have h0 := hD
      rw [← Set.ncard_def, Set.ncard_eq_zero (hDf 0)] at h0
      exact h0
    have h : ∀ u, bridgeConfiguration u D A = 0 := by
      intro u
      rw [configuration_apply u D hAm, ENNReal.tsum_eq_zero]
      intro n
      have hn : ((D n).1, (D n).2.field) ∉ A := fun h => by
        have : n ∈ (∅ : Set ℕ) := hemp ▸ h
        exact this
      rw [indicator_of_notMem hn, ite_self]
    exact ⟨h T, h⟩
  have hR0 : ∀ u ∈ Ioo 0 T, ∀ᵐ D ∂R, bridgeConfiguration u D A = 0 := by
    intro u hu
    have hS : MeasurableSet {μ : Measure (ℝ × Fld quantumStrip) | μ A = 0} :=
      (Measure.measurable_coe hAm) (measurableSet_singleton 0)
    have h2 : ∀ᵐ μ ∂R.map (bridgeConfiguration u), μ A = 0 := by
      rw [hR.2.2 u hu]
      refine (ae_map_iff (config_measurable u).aemeasurable hS).2 ?_
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [hP0] with D hD using hD.2 u
    exact ae_of_ae_map (config_measurable u).aemeasurable h2
  have hall : ∀ᵐ D ∂R, ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 T → bridgeConfiguration r D A = 0 := by
    rw [ae_all_iff]
    intro r
    by_cases hr : (r : ℝ) ∈ Ioo 0 T
    · filter_upwards [hR0 r hr] with D hD _ using hD
    · exact ae_of_all _ fun D h => (hr h).elim
  filter_upwards [hall] with D hD n hn
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hn.2
  have h0 := hD r ⟨hn.1.trans hr1, hr2⟩
  rw [configuration_apply _ D hAm, ENNReal.tsum_eq_zero] at h0
  have h3 := h0 n
  rw [if_pos (show (D n).1 ∈ Ioo 0 (r : ℝ) from ⟨hn.1, hr1⟩)] at h3
  by_contra hcon
  have hmem : ((D n).1, (D n).2.field) ∈ A :=
    ⟨mem_univ _, subset_toMeasurable N bad hcon⟩
  rw [indicator_of_mem hmem] at h3
  exact one_ne_zero h3

end IGBlueprint.Lib.N76_4
