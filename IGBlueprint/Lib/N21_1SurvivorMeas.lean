import IGBlueprint.Lib.N21_1DiskPredRead
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N4_6Transfer

/-!
# Node 21.1, survivor mean: measurability on the path space

* `dom_iff_dense`: a compact set in the disk survives to time `t` exactly when a dense sequence in
  it survives with images bounded away from the circle.
* `nullMeasurableSet_survive`: the event that `t` is before the lifetime and a compact set survives
  to time `t` is null-measurable for every law carried by continuous paths.
* `ae_radial_map`: an almost sure statement along a radial path passes to its law.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Survivor

open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.RadTransfer

theorem dom_iff_dense {W : Angle} (hW : Continuous W) {t : ℝ≥0} {K : Set ℂ} (hK : IsCompact K)
    {z : ℕ → ℂ} (hz : ∀ k, z k ∈ K) (hd : K ⊆ closure (range z)) :
    K ⊆ radialDomain W t ↔ ∃ m : ℕ, ∀ k, z k ∈ radialDomain W t ∧
      ‖radialMap W t (z k)‖ ≤ 1 - 1/((m:ℝ)+1) := by
  have hW' : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t:ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  constructor
  · intro h
    have hne : K.Nonempty := ⟨z 0, hz 0⟩
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne ((RadGen.continuousOn_radialMap hW').mono h).norm
    have hlt : ‖radialMap W t x‖ < 1 := mem_ball_zero_iff.1 (radialMap_mem (h hx))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    exact ⟨m, fun k => ⟨h (hz k), (hmax (hz k)).trans (by linarith)⟩⟩
  · rintro ⟨m, hm⟩ x hx
    set ρ : ℝ := 1 - 1/((m:ℝ)+1)
    have hρ : ρ < 1 := sub_lt_self _ (by positivity)
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 (hd hx)
    choose k hk using hu
    obtain ⟨w, hw, f, hf, hfw⟩ := (isCompact_closedBall (0:ℂ) ρ).tendsto_subseq
      (x := fun j => radialMap W t (z (k j))) fun j => mem_closedBall_zero_iff.2 (hm (k j)).2
    have hwD : w ∈ D := mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hρ)
    have hc : ContinuousAt (radialInv W t) w :=
      ((radialInv_differentiableOn hW').continuousOn).continuousAt (RadGen.isOpen_D.mem_nhds hwD)
    have h1 := hc.tendsto.comp hfw
    have h2 : (radialInv W t ∘ (fun j => radialMap W t (z (k j))) ∘ f) = u ∘ f := by
      funext j
      simp only [Function.comp_apply]
      rw [← hk (f j)]
      exact radialInv_radialMap (hm (k (f j))).1
    rw [h2] at h1
    have he := tendsto_nhds_unique (hux.comp hf.tendsto_atTop) h1
    rw [he]
    exact (radialInv_spec hW' hwD).1

theorem nullMeasurableSet_survive {ν : Measure Radial} (hν : ∀ᵐ r ∂ν, r ∈ RadTransfer.Cont) (t : ℝ≥0)
    {K : Set ℂ} (hK : IsCompact K) :
    NullMeasurableSet {r : Radial | (t:ℝ≥0∞) < r.life ∧ K ⊆ r.dom t} ν := by
  have hlife : MeasurableSet {r : Radial | (t:ℝ≥0∞) < r.life} :=
    measurableSet_lt measurable_const (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_obs)))
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa using hlife.nullMeasurableSet
  · obtain ⟨c, hcK, hcc, hcd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
    have hcne : c.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl
      simp at hcd; exact hne.ne_empty hcd
    obtain ⟨z, rfl⟩ := hcc.exists_eq_range hcne
    have henc : Measurable fun r : Radial => (encodeRadial r).1 := measurable_encodeRadial.fst
    set S : Set Radial := {r | ∃ m : ℕ, ∀ k,
      z k ∈ radialDomain (decodeAngle (encodeRadial r).1) t ∧
        ‖diskMapRead ((encodeRadial r).1, t, z k)‖ ≤ 1 - 1/((m:ℝ)+1)}
    have hS : MeasurableSet S := by
      have : S = ⋃ m : ℕ, ⋂ k, ({r : Radial | z k ∈ radialDomain (decodeAngle (encodeRadial r).1) t} ∩
          {r | ‖diskMapRead ((encodeRadial r).1, t, z k)‖ ≤ 1 - 1/((m:ℝ)+1)}) := by
        ext r; simp [S]
      rw [this]
      refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k => ?_
      have hp : Measurable fun r : Radial => (((encodeRadial r).1, t, z k) : DiskFlowInput) :=
        henc.prodMk measurable_const
      exact (measurableSet_diskSurvives.preimage hp).inter
        (measurableSet_le (measurable_diskMapRead.comp hp).norm measurable_const)
    refine (hlife.inter hS).nullMeasurableSet.congr ?_
    filter_upwards [hν] with r hr
    apply propext
    change ((t:ℝ≥0∞) < r.life ∧ r ∈ S) ↔ ((t:ℝ≥0∞) < r.life ∧ K ⊆ radialDomain r.W t)
    refine and_congr_right fun _ => ?_
    rw [dom_iff_dense hr.1 hK (fun k => hcK (mem_range_self k)) hcd]
    have hdec : decodeAngle (encodeRadial r).1 = r.W := decodeAngle_enc hr.1
    change (∃ m : ℕ, ∀ k, z k ∈ radialDomain (decodeAngle (encodeRadial r).1) t ∧
        ‖diskMapRead ((encodeRadial r).1, t, z k)‖ ≤ 1 - 1/((m:ℝ)+1)) ↔ _
    refine exists_congr fun m => forall_congr' fun k => ?_
    rw [hdec]
    refine and_congr_right fun h => ?_
    have : diskMapRead ((encodeRadial r).1, t, z k) = radialMap r.W t (z k) := by
      unfold diskMapRead
      simp only [hdec]
      exact ite_eq_left h
    rw [this]

/-- An almost sure statement along a continuous radial path passes to its law. -/
theorem ae_radial_map {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → Radial} (hX : Measurable X) (hc : ∀ ω, X ω ∈ RadTransfer.Cont)
    {Q : Radial → Prop} (hQ : ∀ᵐ ω ∂P, Q (X ω)) : ∀ᵐ r ∂P.map X, Q r :=
  N4_6.ae_map_of_injOn hX measurable_encodeRadial measurableSet_cont
    (fun r hr r' hr' h => by rw [← decodeRadial_encode hr, h, decodeRadial_encode hr'])
    (ae_of_all _ hc) hQ

end IGBlueprint.Lib.N21_1Survivor
