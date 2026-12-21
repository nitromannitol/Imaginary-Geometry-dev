import IGBlueprint.Lib.N3_2IntermediateUniversal
import IGBlueprint.Lib.N3_2ActualColumnTrace

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N21_1Pair

/-- The singular inverse first gap is integrable at the seed:
the actual complete integrated gap equation contains its positive
coefficient, and the residual drift is continuous through zero. -/
theorem IntermediateGapOn.inv_seed_integrable {k ρ T : ℝ} (hk : 0<k) (hk4 : k<4)
    (hρ : 0≤ρ) (hT : 0≤T) {B X D : ℝ→ℝ} (h : IntermediateGapOn k ρ T B X D) :
    IntervalIntegrable (fun t=>1/X t) volume 0 T := by
  let R t := intermediateSeedRegular k ρ (X t,D t)
  have hY (t : ℝ) (ht : t∈Icc 0 T) : 0<X t+D t := add_pos_of_nonneg_of_pos (h.posX t ht) (h.posD t ht)
  have hQc : ContinuousOn (fun t=>X t/(X t+D t)) (Icc 0 T) :=
    h.contX.div (h.contX.add h.contD) fun t ht=>(hY t ht).ne'
  have hMaps : MapsTo (fun t=>X t/(X t+D t)) (Icc 0 T) (Ioo (-1:ℝ) 1) := by
    intro t ht
    exact ⟨by linarith [div_nonneg (h.posX t ht) (hY t ht).le],
      (div_lt_one (hY t ht)).2 (lt_add_of_pos_right _ (h.posD t ht))⟩
  obtain ⟨hU,hUp⟩ := intermediateU_smooth_positive hk hk4 hρ
  have hU₁ : ContDiffOn ℝ 1 (intermediateU k ρ) (Ioo (-1:ℝ) 1) := hU.of_le (by simp)
  have hU₂ : ContDiffOn ℝ 1 (deriv (intermediateU k ρ)) (Ioo (-1:ℝ) 1) := hU.deriv_of_isOpen isOpen_Ioo (by simp)
  have hL := (hU₂.continuousOn.comp hQc hMaps).div (hU₁.continuousOn.comp hQc hMaps)
    (fun t ht=>(hUp _ (hMaps ht)).ne')
  have hRc : ContinuousOn R (Icc 0 T) :=
    (continuousOn_const.div (h.contX.add h.contD) (fun t ht=>(hY t ht).ne')).add
      (((continuousOn_const.mul h.contD).div ((h.contX.add h.contD).pow 2)
        (fun t ht=>pow_ne_zero _ (hY t ht).ne')).mul hL)
  have hRi := hRc.intervalIntegrable_of_Icc hT
  have hI := (h.intX.sub hRi).const_mul (1/(ρ+2))
  apply hI.congr
  intro t ht
  rw [uIoc_of_le hT] at ht
  have he := (intermediate_seed_drift_decompose (k:=k) hρ (h.strictX t ht) (h.posD t (Ioc_subset_Icc_self ht))).1
  dsimp [R]
  rw [he]
  field_simp [show ρ+2≠0 by linarith,h.strictX t ht |>.ne']
  ring

/-- Read the centered driving path from the first-gap coordinate,
using the actual force ODE and zero initial force mark. -/
def gapDriver (z : GapRecord) (t : ℝ≥0) : ℝ :=
  (∫ s in (0:ℝ)..t,2/z.2.1 s.toNNReal)-z.2.1 t

theorem measurable_gapDriver (t : ℝ≥0) : Measurable (fun z : GapRecord=>gapDriver z t) := by
  have hx : Measurable (fun p : GapRecord×ℝ=>p.1.2.1 p.2.toNNReal) :=
    measurable_gap_eval.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_intervalIntegral_at (measurable_const.div hx) (measurable_const (a:=t))).sub
    ((ContinuousMap.measurable_eval t).comp (measurable_fst.comp measurable_snd))

theorem continuous_gapDriver {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {z : GapRecord} (hz : GapGlobalRelation k ρ d z) : Continuous (gapDriver z) := by
  apply continuous_iff_continuousAt.2
  intro t
  have hi := ((hz.2.2.2 (t+1)).inv_seed_integrable hk hk4 hρ (show 0≤((t+1:ℝ≥0):ℝ) from (t+1).coe_nonneg)).const_mul 2
  have hi' : IntervalIntegrable (fun s : ℝ=>2/z.2.1 s.toNNReal) volume 0 (t+1:ℝ≥0) := by
    apply hi.congr
    intro s hs
    simp [div_eq_mul_inv]
  have hc := intervalIntegral.continuousOn_primitive_interval' hi' left_mem_uIcc
  rw [uIcc_of_le (t+1:ℝ≥0).coe_nonneg] at hc
  have hcc : ContinuousAt (fun r : ℝ≥0=>∫ s in (0:ℝ)..r,2/z.2.1 s.toNNReal) t := by
    apply (hc.comp_continuousWithinAt NNReal.continuous_coe.continuousWithinAt
      (fun r hr=>⟨r.coe_nonneg,NNReal.coe_le_coe.2 hr.le⟩)
      ⟨t.coe_nonneg,NNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le_one)⟩).continuousAt
    exact Iio_mem_nhds (lt_add_one t)
  exact hcc.sub z.2.1.continuous.continuousAt

/-- A stopped actual zero-seed column has exactly the same driver
as the universal global read on its own physical capacity interval.
This is pathwise and uses only the actual integrated first mark. -/
theorem gapDriver_eq_actual_prefix {k ρ d T : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hT : 0≤T) {z : GapRecord} (hz : GapGlobalRelation k ρ d z)
    {X D A V : ℝ→ℝ} (h : IntermediateGapOn k ρ T (fun t=>z.1 t.toNNReal) X D)
    (hX0 : X 0=0) (hD0 : D 0=d) (hV0 : V 0=0)
    (hX : ∀ t∈Icc 0 T,X t=V t-A t)
    (hVe : ∀ t∈Icc 0 T,V t=V 0+∫ s in (0:ℝ)..t,2/X s) :
    ∀ t∈Icc 0 T,A t=gapDriver z t.toNNReal := by
  have hglobal : IntermediateGapOn k ρ T (fun t=>z.1 t.toNNReal) (fun t=>z.2.1 t.toNNReal)
      (fun t=>z.2.2 t.toNNReal) := by simpa only [Real.coe_toNNReal _ hT] using hz.2.2.2 T.toNNReal
  have hEq := h.seed_unique hk hk4 hρ hT hglobal
    (by simpa [hz.2.1] using hX0) (by simpa [hz.2.2.1] using hD0)
  intro t ht
  have he : (∫ s in (0:ℝ)..t,2/X s)=∫ s in (0:ℝ)..t,2/z.2.1 s.toNNReal := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    rw [hEq.1 ⟨hs.1,hs.2.trans ht.2⟩]
  have hA := hX t ht
  rw [hVe t ht,hV0,zero_add,he] at hA
  rw [hEq.1 ht] at hA
  dsimp [gapDriver]
  rw [Real.coe_toNNReal t ht.1]
  linarith

end IGBlueprint.Lib.N3_2
