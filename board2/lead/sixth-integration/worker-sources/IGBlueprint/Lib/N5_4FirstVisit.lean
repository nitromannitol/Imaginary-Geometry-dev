import IGBlueprint.Lib.N5_4Reference
import IGBlueprint.Lib.N5_1Full
import InteractingSLE.Spec.Dimension.TraceBridge
import IGBlueprint.Lib.N15_1RetD

/-! The one-mark reference chord's first force collision has no earlier
real visit. The exact physical mark is excluded by the Loewner
forward-flow criterion at a real tip. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N5_4

open IGBlueprint

/-- A positive-time real trace value is no longer exposed at its visit. -/
theorem real_visit_not_exposed {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : 0 < t) (htl : (t : ℝ≥0∞) ≤ a.life)
    {x : ℝ} (hη : a.η t = x) : ¬ a.toDrive.exposed x t := by
  change ¬ ∃ u, QuantumZipper.IsForwardSol (fun s : ℝ => a.W s.toNNReal) (x : ℂ) (t : ℝ) u
  let γ (s : ℝ) := a.η s.toNNReal
  have hγ0 : γ 0 = 0 := by simpa [γ] using hg.1.1
  have hγc : ContinuousOn γ (Icc 0 (t : ℝ)) := hg.1.2.1.comp
    continuous_real_toNNReal.continuousOn fun s hs =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hs.2)).trans (by simpa using htl)
  have hfill (s : ℝ) (hs : s ∈ Ico 0 (t : ℝ)) :
      InteractingSLE.IsFilling (QuantumZipper.fwdHull (fun u : ℝ => a.W u.toNNReal) s)
        (γ '' Icc 0 s) := by
    have hst : s.toNNReal < t := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs.1]
      exact hs.2
    have hh := hg.1.2.2 _ ((ENNReal.coe_lt_coe.2 hst).trans_le htl)
    rw [Real.coe_toNNReal _ hs.1, ← InteractingSLE.image_toNNReal_Icc a.η hs.1] at hh
    exact hh
  exact N5_1F.not_alive_of_tip (hW.comp continuous_real_toNNReal)
    (by simpa using hW0) (NNReal.coe_pos.2 ht) hγ0 hγc hfill (by simpa [γ] using hη)

/-- A real value at or beyond a positive force mark is impossible before
the latter's first swallowing time. -/
theorem no_visit_beyond_before_swallow {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ} (hx : 0 < x)
    {τ t : ℝ≥0} (hτ : a.toDrive.swallows x τ) (ht : 0 < t) (htτ : t < τ)
    {y : ℝ} (hxy : x ≤ y) : a.η t ≠ (y : ℂ) := by
  intro he
  have htl : (t : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 htτ).trans_le hτ.2.1
  rcases hxy.lt_or_eq with hy | rfl
  · exact N5_1.not_exposed_right hg hW hW0 htl he hx hy (hτ.2.2.2 t htτ)
  · exact real_visit_not_exposed hg hW hW0 ht htl.le he (hτ.2.2.2 t htτ)

/-- A separated right mark is a ready word, for every force weight. -/
theorem reference_ready {x r : ℝ} (hx : 0 < x) : (Word.one .right x r).ready := by
  rw [N2_4.one_right]
  refine ⟨N2_4.ordered_one hx.le,?_⟩
  intro h
  have he := N2_4Meet.eq_of_threshold h
  change x = 0 at he
  exact hx.ne' he

/-- The whole reference trace avoids the negative ray and the open real
interval between its launch and its single positive mark. -/
theorem ae_reference_avoids_beforeMark {k x r : ℝ} (hk : flowing k) (hx : 0 < x) :
    ∀ᵐ a ∂stageLaw k (.one .right x r),
      Disjoint a.path.realTrace (Iio 0) ∧ Disjoint a.path.realTrace (Ioo 0 x) := by
  let w := Word.one .right x r
  have hready := reference_ready (r := r) hx
  have hk' : ordinary k := ⟨hk.1,hk.2.le⟩
  have h0 : avoid k ≤ 0 := by
    change k/2-2 ≤ 0
    linarith [hk.2]
  have hL : OpenReading w .left (Iio 0) 0 := by
    refine ⟨isOpen_Iio,isConnected_Iio,?_,?_⟩
    · intro y hy
      simpa [Side.ray,Side.sign] using hy
    · intro y hy
      simp [w,Word.one,Word.cum,Word.atSide,Side.select]
      exact Finset.sum_eq_zero (fun i _ => i.elim0)
  have hR : OpenReading w .right (Ioo 0 x) 0 := by
    refine ⟨isOpen_Ioo,isConnected_Ioo hx,?_,?_⟩
    · intro y hy
      simpa [Side.ray,Side.sign] using hy.1
    · intro y hy
      simp [w,Word.one,Word.cum,Word.atSide,Side.select,abs_of_pos hx,abs_of_pos hy.1,not_le.2 hy.2]
  have hm := PathMeasurable.aemeasurable_path hk.1 hready.1
  have h1 := N5_1Full.n5_1_full k w .left (Iio 0) 0 hk' hready hL h0
  have h2 := N5_1Full.n5_1_full k w .right (Ioo 0 x) 0 hk' hready hR h0
  exact (ae_of_ae_map hm h1).and (ae_of_ae_map hm h2)

/-- Every physical real visit is recorded by the full curve. -/
theorem real_visit_mem_trace {a : Stage} (hg : a.generated) {t : ℝ≥0}
    {y : ℝ} (he : a.η t = y) : y ∈ a.path.realTrace := by
  change realPt y ∈ a.path.trace
  rw [N9_2Path.trace_path hg]
  refine ⟨(t : ℝ)/(1+t),⟨div_nonneg t.coe_nonneg (by positivity),
    (N15_1.phi_lt_one t.coe_nonneg).le⟩,?_⟩
  rw [N15_1.fromTime_phi,he]
  rfl

/-- The genuine reference stage remains strictly inside the half-plane
at all positive times before its first mark swallowing. -/
theorem ae_reference_first_visit {k x r : ℝ} (hk : flowing k) (hx : 0 < x) :
    ∀ᵐ a ∂stageLaw k (.one .right x r),
      a.generated → Continuous a.W → a.W 0 = 0 →
      ∀ τ : ℝ≥0, a.toDrive.swallows x τ →
      ∀ t : ℝ≥0, 0 < t → t < τ → 0 < (a.η t).im := by
  filter_upwards [ae_reference_avoids_beforeMark (r := r) hk hx,
    n2_8 k (.one .right x r) ⟨hk.1,hk.2.le⟩ (reference_ready hx)] with a ha hs hg hW hW0 τ hτ t ht htτ
  have htL : (t : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 htτ).trans_le hτ.2.1
  refine lt_of_le_of_ne (hg.2.1 t htL.le) ?_
  intro he
  have he0 : (a.η t).im = 0 := he.symm
  have hy : a.η t = ((a.η t).re : ℂ) := Complex.ext (by simp) (by simpa using he0)
  have hm := real_visit_mem_trace hg hy
  rcases lt_trichotomy (a.η t).re 0 with hneg | hz | hpos
  · exact (Set.disjoint_left.1 ha.1 hm hneg)
  · have hη0 : a.η t = a.η 0 := by rw [hy,hz,Complex.ofReal_zero,hg.1.1]
    exact ht.ne' (hs.1 htL (lt_of_le_of_lt zero_le htL) hη0)
  · by_cases hlt : (a.η t).re < x
    · exact (Set.disjoint_left.1 ha.2 hm ⟨hpos,hlt⟩)
    · exact no_visit_beyond_before_swallow hg hW hW0 hx hτ ht htτ (le_of_not_gt hlt) hy

end IGBlueprint.Lib.N5_4
