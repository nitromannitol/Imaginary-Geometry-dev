import IGBlueprint.Lib.N72_7FinCwaRng
import IGBlueprint.Lib.N24_2FinRest
import IGBlueprint.Lib.N72_7FinCwaWal

/-!
# Node 72.7, `TipSide`: at the critical weight the path lands at the last mark

`off_null`: at a near time the event that the rest of the path lands neither at the first nor at the last mark is null (Markov property and the law of the landing, as in
`N72_5Fin.no_mid`). `tipSide : TipSide`. `criticalStep_of_cap`: `CriticalStep` from `CapStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Near)
open IGBlueprint.Lib.N72_5Fin (Evt evt_meas Usd ae_usd markov_null land_real near_land cut_total cut_past untouched_lt)
open IGBlueprint.Lib.N72_3Fin (Fit T rad hK0 all_offset)
open IGBlueprint.Lib.RadSew (shiftW)

variable {p : ConeProfile} {r : Radial}

/-- The rest of the path from `t` ends neither at the first nor at the last mark. -/
def Off (p : ConeProfile) (t : ℝ≥0) : Set Radial :=
  {r | radialTip (shiftW r.W t) (T p r - t) ≠ cis (r.V 0 t) ∧ radialTip (shiftW r.W t) (T p r - t) ≠ cis (r.V (lst p) t)}

theorem off_meas (hp : Fit p) (t : ℝ≥0) : NullMeasurableSet (Off p t) (rad p) := by
  have hP := N72_3Fin.prob_rad hp
  have hcs : ∀ᵐ r ∂rad p, r ∈ N21_3.Cset := RepDisk.ae_cont (hK0 hp) (N72_3Fin.marked_ordered hp.1)
  have h1 : AEMeasurable (fun r : Radial => r.rest t) (rad p) := by
    refine (N24_2Fin.measurable_rest' t).aemeasurable.congr ?_
    filter_upwards [hcs] with r hr
    rw [N21_2Fin.radC_of_mem hr]
  have h2 : AEMeasurable (fun r : Radial => (r.rest t).tip (T p r - t)) (rad p) := by
    refine N28_2P3.aemeas_tip h1 ((N72_3Fin.aem_T hp).sub aemeasurable_const) ?_
    filter_upwards [N72_3Fin.ae_pth hp] with r hr
    have hA : N23_1Fin.AllGen (r.rest t).W := N28_1Fin.allGen_shift hr.gen t
    exact ⟨hA.cont, hA.tip0.continuousOn, fun v _ => hA.gen0 v⟩
  have h3 : ∀ i : ℕ, AEMeasurable (fun r : Radial => cis (r.V i t)) (rad p) := fun i =>
    ((show Continuous cis by unfold cis; fun_prop).measurable.comp ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp N20_1Z.measurable_V))).aemeasurable
  exact (nullMeasurableSet_eq_fun h2 (h3 0)).compl.inter (nullMeasurableSet_eq_fun h2 (h3 (lst p))).compl

/-- **At a near time the path lands at the first or at the last mark.** (ADAPTED COPY of `N72_5Fin.no_mid`.) -/
theorem off_null (hp : Fit p) (hc : p.c = crit p.K) (t : ℝ≥0) : ∀ᵐ r ∂rad p, r ∉ Evt p t univ ∩ Off p t := by
  have hK : 4 < p.K := hp.1.1
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls (a := markedWord p) (N72_2Fin.marked_legal hp.1 (N72_3Fin.low hp))
  refine markov_null (hK0 hp) hε hcl t ((evt_meas hp t MeasurableSet.univ).inter (off_meas hp t)) (ae_usd hp t) fun J r₀ hJ hleg hpast hm hl hA => ?_
  have h1 := land_real hK hleg (N := ∅) (by simp [circleNull]) hm hl (by
    filter_upwards [hA] with c hc
    exact hc.pth.gen.cont.comp (continuous_const.add continuous_id))
  filter_upwards [h1, hA, hpast] with c h2 h3 h4 ⟨⟨hf, hNe, _⟩, hO1, hO2⟩
  set r := N21_1Pair.decodeRadial c with hr
  obtain ⟨e1, -, -⟩ := cut_past h4 (markedWord p)
  have hG := h3.good hf
  have htT : t < T p r := by rw [← hG.first]; exact hNe.2.1
  rw [← e1] at h2
  have hl' : (markedWord p).data ≠ [] := by unfold markedWord; simp
  obtain ⟨s, g, m, ψ, hg, hfree, hfar, hland, k1, k2⟩ := near_land hl' all_offset hG.mono hG.run hNe
  rw [hG.first] at hfree hland
  have h5 := h2 (T p r - t) s g m ψ (tsub_pos_of_lt htT) hg hfree hfar hland
  rw [cut_total, show (markedWord p).total = p.c from N72_2Fin.marked_total p] at h5
  have hmψ : m = ψ := by
    by_contra hne
    exact absurd (h5.2 hne).1 (by rw [hc]; exact lt_irrefl _)
  subst hmψ
  -- `m` is the first or the last mark
  have hcut : ∀ k : (markedWord p).Idx, (r.atCut (markedWord p) t).gap (N21_1Pair.cutLabel r (markedWord p) t k) = r.V k.val t - r.W t := fun k => by
    rw [N21_1Pair.cutLabel_gap r (markedWord p) t k]; unfold Radial.gap; rw [all_offset, add_zero]
  have htip := hland.tip
  cases s with
  | left =>
    have h6 := hfar.last (N21_1Pair.cutLabel r (markedWord p) t (N72_3Fin.i0 p))
    rw [hcut] at h6
    simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff] at h6
    refine hO1 (htip.trans (congrArg cis (le_antisymm ?_ k2.1)))
    have h7 : m ≤ r.V 0 t - r.W t := h6
    linarith
  | right =>
    have h6 := hfar.last (N21_1Pair.cutLabel r (markedWord p) t (N72_3Fin.i1 p))
    rw [hcut] at h6
    simp only [Side.sign, one_mul] at h6
    refine hO2 (htip.trans (congrArg cis (le_antisymm k2.2 ?_)))
    have h7 : r.V (lst p) t - r.W t ≤ m := h6
    show r.V (lst p) t ≤ _
    linarith

/-- **The side of the collision.** -/
theorem tipSide : TipSide := by
  intro p hp hc
  filter_upwards [ae_all_iff.2 fun q : ℚ => off_null hp hc (q : ℝ).toNNReal, ae_usd hp 0, N72_5Fin.tipStep p hp] with r h1 h2 h3 hf
  have hG := h2.good hf
  obtain ⟨s, hs, hs1, hs2⟩ := N61_2Fin.tendStep _ _ hG.run
  refine tipIn_of hG (fun e => ((h3 hf).2 hc).2 (by rw [e]; rfl)) fun v₀ hv₀ => ?_
  obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ (max_lt hs (by rw [hG.first]; exact hv₀))
  have hN := hs1 _ ((le_max_left _ _).trans_lt hq1) hq2 hq3
  rw [hG.first] at hq2
  refine ⟨_, (le_max_right _ _).trans_lt hq1, hq2, untouched_lt h2 hq2, ?_, ?_⟩
  · have h4 := hq3 (N72_3Fin.i0 p)
    unfold Radial.gap at h4
    rw [all_offset, add_zero] at h4
    have h5 : r.V 0 (q : ℝ).toNNReal - r.W (q : ℝ).toNNReal ∈ Ioo 0 fullTurn := h4
    unfold fullTurn at h5
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  · by_contra hn
    rw [not_or] at hn
    exact h1 q ⟨⟨hf, hN, mem_univ _⟩, hn⟩

/-- **`CriticalStep` from `CapStep`.** -/
theorem criticalStep_of_cap (h : CapStep) : CriticalStep := criticalStep_of_side tipSide wallSide h

end IGBlueprint.Lib.N72_7Fin
