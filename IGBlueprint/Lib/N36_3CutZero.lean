import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N36_3Chart

/-!
# Node 36.3: the branch of the first probe after the cut

The part of `cut_restart` which concerns the branch to `u₀` only: after the cut it is the image of
the bare branch to `exp(ib/2)` of a bare field independent of the record at the cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N21_1Pair

theorem cut_zero {K b : ℝ} (hK : 4 < K) (hb0 : 0 < b) (hbπ : b < π) {u0 : ℂ} (hu0 : u0 ∈ H) :
    ∃ T : HField → HField,
      let E := fun h => cutRecord ((cleWord K).circular K u0) 2 b
        (radialTarget K (cleWord K) u0 h, diskTargetField K u0 h)
      AEMeasurable E ((cleWord K).field K) ∧ AEMeasurable T ((cleWord K).field K) ∧
      ((cleWord K).field K).map (fun h => (E h, T h)) =
        (((cleWord K).field K).map E).prod (Word.bare.field K) ∧
      ∀ᵐ h ∂(cleWord K).field K,
        let r := radialTarget K (cleWord K) u0 h
        let τ := hitTime 2 b r
        let rb := radialTarget K .bare (cis (b / 2)) (T h)
        let Φ := cutMap b u0 (E h)
        ContinuousOn Φ (closure half) ∧ MapsTo Φ (closure half) (closure half) ∧ InjOn Φ half ∧
          (∀ x ∈ closure half \ half, Φ x ∉ Φ '' half) ∧ gapAt r 2 τ = b ∧
          (r.life = ⊤ ∧ r.valid) ∧ (rb.life = ⊤ ∧ rb.valid) ∧
          (∀ t, diskToHalf u0 (pt (r.tip (τ + t))) =
            Φ (diskToHalf (cis (b / 2)) (pt (rb.tip t)))) ∧
          (∀ t, gapAt r 2 (τ + t) = gapAt rb 1 t) ∧
          diskTargetField K (cis (b / 2)) (T h) = rotField b (-(b * (K - 4) / (2 * Real.sqrt K)))
            (rotField (-(r.W τ)) (Word.bare.diskConstant K (cis (b / 2))
                - (cleWord K).diskConstant K u0 + r.W τ * (K - 4) / (2 * Real.sqrt K))
              (r.rechart (((cleWord K).circular K u0).strength K) (chi K) 0 τ
                (diskTargetField K u0 h))) := by
  have hK0 : 0 < K := by linarith
  have hu' : cis (b / 2) ∈ H := cis_half_mem hb0 (by linarith [Real.pi_pos])
  obtain ⟨T, hEm, hTm, hmap, hae⟩ := cut_read hK hb0 hbπ hu0
  refine ⟨T, ?_⟩
  intro E
  change AEMeasurable E ((cleWord K).field K) at hEm
  change ((cleWord K).field K).map (fun h => (E h, T h)) =
    (((cleWord K).field K).map E).prod (Word.bare.field K) at hmap
  refine ⟨hEm, hTm, hmap, ?_⟩
  set μc := (cleWord K).field K with hμc
  set μb := Word.bare.field K with hμb
  set a0 := (cleWord K).circular K u0 with ha0def
  obtain ⟨ha0, -, -, -, hlaw0, hae0⟩ :=
    N35_3.interiorGraph_of_branching hK (cle_branching K hK) hu0
  obtain ⟨-, -, -, -, -, haeb⟩ :=
    N35_3.interiorGraph_of_branching hK (bare_branching K hK) hu'
  set X := fun h => (radialTarget K (cleWord K) u0 h, diskTargetField K u0 h) with hXdef
  have hXm : AEMeasurable X μc := hlaw0.1
  have hP : μc.map X = diskK K 0 ((cleWord K).diskConstant K u0) a0 := hlaw0.2
  have hfinc : IsProbabilityMeasure μc := by
    have hL : DiskKernels K 0 ((cleWord K).diskConstant K u0)
        (diskK K 0 ((cleWord K).diskConstant K u0)) :=
      Classical.epsilon_spec (exists_diskKernels_all K 0 _ hK0)
    have h1 : IsProbabilityMeasure (μc.map X) := hP ▸ hL.1.2 a0 ha0.1
    exact Measure.isProbabilityMeasure_of_map hXm
  -- the field after the cut has the bare law
  haveI := hfinc
  have hfinE : IsProbabilityMeasure (μc.map E) := (Measure.isProbabilityMeasure_map_iff hEm).2 inferInstance
  have hTlaw : μc.map T = μb := by
    have h1 := AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hEm.prodMk hTm)
    have e : μc.map T = (μc.map (fun h => (E h, T h))).map Prod.snd := h1.symm
    have hfinb : IsProbabilityMeasure μb := by
      haveI := N4_1.isProbabilityMeasure_paired hK0 (w := .bare) (bare_branching K hK).1.1
      rw [hμb, ← N4_1.paired_snd' hK0 (bare_branching K hK).1.1]
      exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    rw [e, hmap, Measure.map_snd_prod, measure_univ, one_smul]
  have hvb : ∀ᵐ h ∂μc, (radialTarget K .bare (cis (b / 2)) (T h)).life = ⊤ ∧
      (radialTarget K .bare (cis (b / 2)) (T h)).valid := by
    rw [show Word.bare.field K = μb from rfl, ← hTlaw] at haeb
    exact (ae_of_ae_map hTm haeb).mono fun h hh => ⟨hh.1, hh.2.1⟩
  -- the restart of the radial path at the cut
  have hres : ∀ᵐ h ∂μc, (X h).1.resume (hitTime 2 b (X h).1) ∧ (X h).1 ∈ RadTransfer.Cont := by
    obtain ⟨hgap, ht, hρ⟩ := cle_marks K u0
    have hlife : ∀ᵐ x ∂diskK K 0 ((cleWord K).diskConstant K u0) a0, x.1.life = ⊤ := by
      have hLm : MeasurableSet {x : DiskPair | x.1.life = ⊤} :=
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          RadTransfer.measurable_obs))).comp measurable_fst (measurableSet_singleton ⊤)
      rw [← hP, ae_map_iff hXm hLm]
      exact hae0.mono fun h hh => hh.1
    have hcut := ae_disk_cut hK hb0 hbπ ha0 (jcle K u0) hgap ht hρ hlife
    have hL : DiskKernels K 0 ((cleWord K).diskConstant K u0)
        (diskK K 0 ((cleWord K).diskConstant K u0)) :=
      Classical.epsilon_spec (exists_diskKernels_all K 0 _ hK0)
    obtain ⟨hcoup, -⟩ := hL.2 a0 ha0.1
    rw [zero_div] at hcoup
    have hlr : ∀ᵐ r ∂radial K 0 a0, r.life = ⊤ := by
      have hLm : MeasurableSet {r : Radial | r.life = ⊤} :=
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          RadTransfer.measurable_obs))) (measurableSet_singleton ⊤)
      rw [← hcoup.1, ae_map_iff measurable_fst.aemeasurable hLm]
      exact hlife
    have hRS : RecordStop (radial K 0 a0) Radial.past (hitTime 2 b) := by
      refine recordStop_hitTime ?_
      filter_upwards [ae_hit_level hK hb0 hbπ ha0 (jcle K u0) hgap ht hρ, hlr] with r hr hl
      exact ⟨hr.1, hr.2.1, hr.2.2 hl⟩
    have h1 := (radialMarkov_all (μ := 0) hK0 ha0.1 (hitTime 2 b) hRS).1
    rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ r ∂radial K 0 a0,
      r ∈ {r : Radial | (hitTime 2 b r : ℝ≥0∞) < r.life} from hlr.mono fun r hr => by
        show (hitTime 2 b r : ℝ≥0∞) < r.life
        rw [hr]
        exact ENNReal.coe_lt_top)] at h1
    rw [← hcoup.1] at h1
    have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
    have h3 : ∀ᵐ x ∂diskK K 0 ((cleWord K).diskConstant K u0) a0,
        x.1.resume (hitTime 2 b x.1) ∧ x.1 ∈ RadTransfer.Cont := by
      filter_upwards [h2, hcut] with x hx hc
      exact ⟨hx, hc.1⟩
    rw [← hP] at h3
    exact ae_of_ae_map hXm h3
  filter_upwards [hae, hae0, hvb, hres] with h hh hv hvb' hr
  obtain ⟨hgapτ, hl, -, hW, hV, hfield⟩ := hh
  set r := radialTarget K (cleWord K) u0 h with hrdef
  set τ := hitTime 2 b r with hτ
  set rb := radialTarget K .bare (cis (b / 2)) (T h) with hrb
  have hE : cutMap b u0 (E h) = fun y => diskToHalf u0 (pt (radialInv r.W τ
      (cis (r.W τ - b) * backDisk (cis (b / 2)) y))) :=
    cutMap_record b u0 a0 2 (X h)
  have hg : diskGenerated r.W τ := hv.2.1.2 τ (by rw [hv.1]; exact ENNReal.coe_lt_top)
  intro _ _ _ Φ
  have hΦ : Φ = chartAt r.W τ b u0 (cis (b / 2)) := hE
  have hf := chart_follow (b := b) (rb := rb) hu0 hu' hr.1 hr.2.1 hg hv.1 hvb'.1 hvb'.2 hW
  obtain ⟨p1, p2, p3, p4, p5⟩ := hf
  rw [hΦ]
  refine ⟨p1, p2, p3, p4, hgapτ, ⟨hv.1, hv.2.1⟩, hvb', p5, fun t => ?_, hfield⟩
  show gapAt r 2 (τ + t) = gapAt rb 1 t
  unfold gapAt
  rw [hW t, hV t]
  ring

end IGBlueprint.Lib.N36_3
