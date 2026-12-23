import IGBlueprint.Lib.N64_8FinRgk
import IGBlueprint.Lib.N51_1FinFrB

/-!
# Node 64.8: no piece of the path is on a simple arc

`rest_rw`: at a fixed time without a collision the rest of the path has no early piece on a simple arc. `free_time`: such times are dense.
`roughStep`: the step `RoughStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N61_3Fin (Clr rst meas_clr given_past gp_past wd_past meas_rt)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem rest_rw (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) : ∀ᵐ g ∂w.field K,
    (N33_1Rep.radialTarget K w u g).past t ∈ Clr (w.circular K u) t → RW (RadSew.shiftW (N33_1Rep.radialTarget K w u g).W t) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hoff := N51_1Fin.circ_off w K u
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  have hF : Measurable fun g => (N33_1Rep.radialTarget K w u g).past t := (N20_1Z.measurable_past t).comp (meas_rt hK0 w hu)
  obtain ⟨h1, h2⟩ := given_past h35 hK hw hu t
  have hf : Measurable fun y : DiskPair => qt y.1.W := meas_qt.comp (N20_1T.measurable_W.comp measurable_fst)
  have h3 := giv_um h1 hF (meas_clr (w.circular K u) t) hf um_TT (h2.mono fun g hg hC => kern_rw h35 hK (wd_past hoff htot hn hg hC).1)
  filter_upwards [h3, N49_5Fin.whole_ae h35 hK hw hu] with g k1 ⟨_, k3, _⟩ hC
  have hA := N28_1Fin.allGen_shift k3 t
  exact (qt_iff hA.cont hA.gen0 (k3.tip t)).1 (k1 hC)

/-- **The times without a collision are dense.** -/
theorem free_time {a : CircleWord} {r : Radial} (hoff : ∀ i, a.offset i = 0) (hc : ∀ i, Continuous (r.gap a i))
    (hnc : ∀ i t, noCollisionTime (r.gap a i) t) {p q : ℝ≥0} (hpq : p < q) :
    ∃ s : ℚ, p ≤ (s : ℝ).toNNReal ∧ (s : ℝ).toNNReal < q ∧ r.past (s : ℝ).toNNReal ∈ Clr a (s : ℝ).toNNReal := by
  have hpq' : (p:ℝ) < q := hpq
  have h1 : ∀ᵐ x ∂volume.restrict (Icc 0 (q:ℝ)), ∀ i, r.gap a i x.toNNReal ∈ Ioo 0 (2 * π) := ae_all_iff.2 fun i => (hnc i q).1
  have h2 : ∀ᵐ x ∂volume.restrict (Ioo (p:ℝ) q), ∀ i, r.gap a i x.toNNReal ∈ Ioo 0 (2 * π) :=
    ae_restrict_of_ae_restrict_of_subset (show Ioo (p:ℝ) q ⊆ Icc 0 (q:ℝ) from fun x hx => ⟨p.coe_nonneg.trans hx.1.le, hx.2.le⟩) h1
  have hne : (volume.restrict (Ioo (p:ℝ) q)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hpq')).ne'
  have : (ae (volume.restrict (Ioo (p:ℝ) q))).NeBot := ae_neBot.2 hne
  obtain ⟨x, h3, h4⟩ := (h2.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hO : IsOpen (Ioo (p:ℝ) q ∩ ⋂ i, {x : ℝ | r.gap a i x.toNNReal ∈ Ioo 0 (2 * π)}) :=
    isOpen_Ioo.inter (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ((hc i).comp continuous_real_toNNReal))
  obtain ⟨_, ⟨h5, h6⟩, s, rfl⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty _ hO ⟨x, h4, mem_iInter.2 h3⟩
  refine ⟨s, NNReal.le_toNNReal_of_coe_le h5.1.le, (Real.toNNReal_lt_iff_lt_coe (p.coe_nonneg.trans h5.1.le)).2 h5.2, fun i hi => ?_⟩
  have h7 : r.gap a ⟨i, hi⟩ (s:ℝ).toNNReal ∈ Ioo 0 (2 * π) := mem_iInter.1 h6 ⟨i, hi⟩
  rw [gp_past]
  have h8 : r.gap a ⟨i, hi⟩ (s:ℝ).toNNReal = r.V i (s:ℝ).toNNReal - r.W (s:ℝ).toNNReal := by show _ + _ - _ = _; rw [hoff, add_zero]
  rwa [← h8]

/-- **No piece of the path is on a simple arc.** -/
theorem roughStep : RoughStep := by
  intro h35 K w u hK hw hu
  obtain ⟨ε, hε, hgood⟩ := N61_2Fin.good_ae h35 hK hw hu
  have h1 := ae_all_iff.2 fun s : ℚ => rest_rw h35 hK hw hu (s : ℝ).toNNReal
  filter_upwards [h1, hgood, N49_5Fin.whole_ae h35 hK hw hu] with g k1 ⟨_, _, _, hG⟩ ⟨k2, k3, _⟩
  refine rough_of_rest k2 k3 fun p q hpq => ?_
  obtain ⟨s, h2, h3, h4⟩ := free_time (N51_1Fin.circ_off w K u) (fun i => N51_1Fin.Good.cg hG i) (fun i t => N51_1Fin.Good.nc hG i t) hpq
  exact ⟨_, h2, h3, k1 s h4⟩

end IGBlueprint.Lib.N64_8Fin
