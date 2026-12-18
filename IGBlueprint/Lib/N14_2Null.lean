import IGBlueprint.Lib.N6_3Keep

/-! With ordinary variance every legal cumulative lies above the
critical level. Insert an inert mark at a deterministic real point
on either side and then integrate over the point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N15_3

theorem ordinary_polar {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    {x : ℝ} (hx : x ≠ 0) : ∀ᵐ c ∂chordal k w, x ∉ c.realTrace := by
  have hc : crit k ≤ -2 := by unfold crit; linarith [hk.2]
  have hf := N6_3.ae_finish_legal hk.1 hw
  rcases hx.lt_or_gt with h | h
  · obtain ⟨n,hn,hlo,hhi⟩ := exists_split (f := fun i => -w.xL i)
      (fun i j hij => neg_le_neg (hw.1.1 hij)) (-x)
    have ha := fun i hi => neg_le_neg_iff.mp (hlo i hi)
    have hb := fun i hi => neg_le_neg_iff.mp (hhi i hi).le
    have ho := ordered_insL hw.1 hn h.le ha hb
    have he := chordal_insL hk.1 hw.1 hn h.le ha hb
    let j : Fin (insL w n x).left.length := ⟨n,by rw [← len_insL hn]; omega⟩
    have hj : (insL w n x).xL j = x := by
      show ((insL w n x).left.get j).1 = x
      rw [get_insL_self hn]
    have hv := N15_2.novisit_left hk.1 ho j (by rwa [hj])
      (fun r hr _ => by rw [cum_insL w hn]; exact hw.2 _ r hr)
      (by rw [hj,cum_insL w hn]; exact hc.trans_lt (hw.2 _ _ (abs_nonneg x)))
    rw [he,hj] at hv
    filter_upwards [hv,hf] with c hv hf using hv hf
  · obtain ⟨n,hn,hlo,hhi⟩ := exists_split hw.1.2.2.1 x
    have ho := ordered_insR hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
    have he := chordal_insR hk.1 hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
    let j : Fin (insR w n x).right.length := ⟨n,by rw [← len_insR hn]; omega⟩
    have hj : (insR w n x).xR j = x := xR_ins_self hn x
    have hv := novisit_right hk.1 ho j (by rwa [hj])
      (fun r hr _ => by rw [cum_insR w hn]; exact hw.2 _ r hr)
      (by rw [hj,cum_insR w hn]; exact hc.trans_lt (hw.2 _ _ h.le))
    rw [he,hj] at hv
    filter_upwards [hv,hf] with c hv hf using hv hf

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem ordinary_null {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, volume c.realTrace = 0 := by
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hm : MeasurableSet {p : ℝ × Curve | p.1 ∉ p.2.realTrace} :=
    (measurableSet_mem_trace (g := realPt)
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable).compl
  have hv : ∀ᵐ x : ℝ ∂volume, ∀ᵐ c ∂chordal k w, x ∉ c.realTrace :=
    (Measure.ae_ne volume (0 : ℝ)).mono fun _ hx => ordinary_polar hk hw hx
  filter_upwards [(Measure.ae_ae_comm (p := fun (x : ℝ) (c : Curve) => x ∉ c.realTrace) hm).1 hv]
    with c hc using measure_eq_zero_iff_ae_notMem.mpr hc

end IGBlueprint.Lib.N14_2
