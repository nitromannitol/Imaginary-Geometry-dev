import IGBlueprint.Lib.N63_4FinRoot
import IGBlueprint.Lib.N12_1FinEnd
import IGBlueprint.Lib.N6_3Closed
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N63_4FinAsm

/-!
# Node 63.4: a chord near its end

`farStep : FarStep`. The set of curves with large contact sets near their start is a germ set; by node 6.3 the reversed chord looks at
its start like the adjacent chord of the totals, and `rootStep` applies to that chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin (dd)
open IGBlueprint.Lib.N56_3Fin (Low near0 measurableSet_Low)
open IGBlueprint.Lib.N6_3 (stubSeq rad rad_pos rad_anti stub_stub measurable_stub Germ)
open IGBlueprint.Lib.N12_1Fin (Tl two two_known flt_st)

/-- The tests at the levels `m ≥ n`. -/
def Test (d : ℝ≥0∞) (n : ℕ) : Set Curve :=
  {c | ∀ m ≥ n, ∀ j : ℕ, ∀ q : ℚ, ENNReal.ofReal q < d → c.stub (rad m) ∉ Low q (1/((j:ℝ)+1))}

theorem test_meas (d : ℝ≥0∞) (n : ℕ) : MeasurableSet (Test d n) := by
  have e : Test d n = ⋂ m : ℕ, ⋂ (_ : m ≥ n), ⋂ j : ℕ, ⋂ q : ℚ, ⋂ (_ : ENNReal.ofReal q < d),
      (fun c : Curve => c.stub (rad m)) ⁻¹' (Low q (1/((j:ℝ)+1)))ᶜ := by
    ext c; simp [Test]
  rw [e]
  exact .iInter fun m => .iInter fun _ => .iInter fun j => .iInter fun q => .iInter fun _ =>
    measurable_stub _ (measurableSet_Low _ _).compl

theorem stub_mono (c : Curve) {r R : ℝ} (hr : 0 < r) (h : r ≤ R) : (c.stub r).trace ⊆ (c.stub R).trace := by
  rw [← stub_stub c hr h]; exact N9_4Fin.stub_sub _ _

theorem root_iff {d : ℝ≥0∞} (n : ℕ) (c : Curve) : Root d c ↔ c ∈ Test d n := by
  constructor
  · intro h m _ j q hq hc
    exact (hq.trans_le (h _ (rad_pos m) _ (by positivity))).not_ge hc
  · intro h r hr e he
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt he
    have h1 : rad (max m n) ≤ r := (rad_anti (le_max_left m n)).trans hm.le
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨q, hq0, hbq, hqd⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hb
    have h2 := h (max m n) (le_max_right _ _) j q (by simpa [ENNReal.ofReal] using hqd)
    have h3 : ENNReal.ofReal q < dimH (near0 (c.stub (rad (max m n))) (1/((j:ℝ)+1))) := not_le.1 h2
    refine (show b < ENNReal.ofReal q by simpa [ENNReal.ofReal] using hbq).trans (h3.trans_le (dimH_mono ?_))
    rintro x ⟨hx, hx0, hx1⟩
    exact ⟨stub_mono c (rad_pos _) h1 hx, hx0, hx1.trans hj⟩

/-- **Large contacts near the start are a germ event.** -/
theorem root_germ {d : ℝ≥0∞} : Germ stubSeq {c | Root d c} := by
  intro n
  refine MeasurableSpace.measurableSet_comap.2 ⟨Test d n, test_meas d n, ?_⟩
  ext c
  have h : ∀ m ≥ n, (stubSeq n c).stub (rad m) = c.stub (rad m) := fun m hm => stub_stub c (rad_pos m) (rad_anti hm)
  show stubSeq n c ∈ Test d n ↔ Root d c
  rw [root_iff n]
  constructor
  · intro h1 m hm j q hq; rw [← h m hm]; exact h1 m hm j q hq
  · intro h1 m hm j q hq; rw [h m hm]; exact h1 m hm j q hq

/-- **A chord near its end.** -/
theorem farStep : FarStep := by
  intro k v hk hv hc ha
  set σ := v.total .left with hσ
  set T : Set Curve := {c | ¬ Root (dd k σ) c} with hT
  have hTg : Germ stubSeq T := fun n => (root_germ n).compl
  set T' : Set Curve := N1_1.cmap N6_3.iso_exchange ⁻¹' T with hT'
  have hTg' : Germ stubSeq T' := N6_3.germ_preimage_exchange hTg
  have hG : Tl (two stubSeq stubSeq) (univ ×ˢ T') := fun n => by
    obtain ⟨D, hD, e⟩ := MeasurableSpace.measurableSet_comap.1 (hTg' n)
    exact ⟨univ ×ˢ D, MeasurableSet.univ.prod hD, by rw [← e]; rfl⟩
  have hTm : MeasurableSet T := N6_3.germ_measurable (measurable_stub _) hTg
  have hTm' : MeasurableSet T' := N6_3.germ_measurable (measurable_stub _) hTg'
  obtain ⟨-, h63⟩ := N6_3Fin.Closed.n6_3 k v hk hv
  have hl : -2 < v.total .left := N6_3.total_gt hv .left
  have hr : -2 < v.total .right := N6_3.total_gt hv .right
  have h1 : adjLaw k (v.total .right) (v.total .left) T = 0 := by
    have := rootStep k _ _ hk.1 hr hl hc ha
    exact ae_iff.1 this
  have hinv : ∀ c : Curve, N1_1.cmap N6_3.iso_exchange (N1_1.cmap N6_3.iso_exchange c) = c :=
    N1_1.cmap_invol _ N3_2.exchange_exchange
  have h2 : inChart exchange (adjLaw k (v.total .right) (v.total .left)) T' = 0 := by
    unfold inChart
    rw [N1_1.map_eq_cmap' N6_3.iso_exchange, Measure.map_apply (N1_1.measurable_cmap _) hTm']
    convert h1 using 2
    ext c
    show N1_1.cmap _ (N1_1.cmap _ c) ∈ T ↔ _
    rw [hinv]
  have h3 : endReference k v (univ ×ˢ T') = 0 := by
    have := N12_1Fin.adj_prob (a := v.total .right) (b := v.total .left) hk.1
    have : IsProbabilityMeasure (inChart exchange (adjLaw k (v.total .right) (v.total .left))) :=
      (Measure.isProbabilityMeasure_map_iff N12_1Fin.measurable_exch.aemeasurable).2 this
    unfold endReference
    rw [Measure.prod_prod, h2, mul_zero]
  have h4 := (h63 _ (two_known hG _)).1.trans h3
  have h5 : ∀ᵐ c ∂chordal k v, c.rev ∉ T' := by
    have h6 := ae_of_ae_map N12_1Fin.measurable_ends.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h4)
    exact h6.mono fun c hc h => hc ⟨mem_univ _, h⟩
  filter_upwards [h5, N3_2.ae_trace hk.1 hv.1] with c h6 h7
  refine ⟨h7, fun M => ?_⟩
  have h8 : Root (dd k σ) (N1_1.cmap N6_3.iso_exchange c.rev) := not_not.1 h6
  set M' := max M 1 with hM
  have hM0 : 0 < M' := lt_max_of_lt_right one_pos
  have h9 := h8 1 one_pos M'⁻¹ (inv_pos.2 hM0)
  refine h9.trans ?_
  have hsub : (Curve.stub (N1_1.cmap N6_3.iso_exchange c.rev) 1).realTrace ∩ Ioo 0 M'⁻¹ ⊆
      (fun y : ℝ => -y⁻¹) '' (c.realTrace ∩ Iio (-M')) := by
    rintro x ⟨hx, hx0, hx1⟩
    have h10 : exchange (realPt x) ∈ c.trace := by
      have h11 := N9_4Fin.stub_sub _ _ hx
      rw [← N1_1.map_eq_cmap] at h11
      have h12 := map_exchange_mem h11
      rwa [N10_7Fin.rev_trace] at h12
    rw [DefectA03.exchange_realPt hx0.ne'] at h10
    refine ⟨-x⁻¹, ⟨h10, ?_⟩, by simp⟩
    have : M' < x⁻¹ := (lt_inv_comm₀ hM0 hx0).2 hx1
    exact mem_Iio.2 (by linarith)
  have hlip : LipschitzOnWith 1 (fun y : ℝ => -y⁻¹) (Iio (-M')) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hM1 : 1 ≤ M' := le_max_right _ _
    have hx1 : x < -1 := lt_of_lt_of_le hx (by linarith)
    have hy1 : y < -1 := lt_of_lt_of_le hy (by linarith)
    have hx2 : x ≠ 0 := by linarith
    have hy2 : y ≠ 0 := by linarith
    have hxy : 1 ≤ x*y := by nlinarith
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have e : -x⁻¹ - -y⁻¹ = (x-y)/(x*y) := by field_simp; ring
    rw [e, abs_div, abs_of_pos (by linarith : 0 < x*y)]
    exact div_le_self (abs_nonneg _) hxy
  calc _ ≤ _ := dimH_mono hsub
    _ ≤ dimH (c.realTrace ∩ Iio (-M')) := (hlip.mono inter_subset_right).dimH_image_le
    _ ≤ _ := dimH_mono (inter_subset_inter_right _ (Iio_subset_Iio (neg_le_neg (le_max_left _ _))))

end IGBlueprint.Lib.N63_4Fin
