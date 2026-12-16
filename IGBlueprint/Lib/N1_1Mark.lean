import IGBlueprint.Lib.N1_1StagePath
import InteractingSLE.Spec.Sec2.MartingaleDefect

/-!
# Node 1.1, step 3: the mark equation without excess (IG.tex 268-283)

For a continuous driver `w` the geometric image `V_t = rightImg w x t` of a right mark is
continuous, nondecreasing and solves `dV = 2/(V − w) dt` off its null collision set (Leo's
`isForcePath_rightImg`). Its *defect* `V_t − V_0 − ∫₀ᵗ 2/(V − w)` is nondecreasing. This file
shows it vanishes when the alive frontier has a null range:

* `front w x t`: the infimum of the points `y > x` alive at time `t` ("the larger of the mark and
  the greatest visit", IG.tex 268);
* `rightImg_sub_le_front` (IG.tex 268-277): `V_t − V_s ≤ (m_t − m_s) + ∫ₛᵗ 2/(V − w)`, by
  contraction on the exposed ray, `O_u ≤ g_u(y)`, and `y ↓ m_t`;
* `eq_of_le_null` (IG.tex 278-283): a continuous nondecreasing `I` with `I_t − I_s ≤ m_t − m_s` is
  constant when `m` has a null range (`I` is a `1`-Lipschitz image of `m`);
* `rightImg_eq_integral`: hence `V_t = V_0 + ∫₀ᵗ 2/(V − w)` ("there is no excess").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open InteractingSLE InteractingSLE.MartChar.RealFlow

/-! ### A continuous nondecreasing function dominated by a function with null range -/

/-- **No continuous increase below a null range.** -/
theorem eq_of_le_null {I m : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hI : ContinuousOn I (Icc a b))
    (hmono : MonotoneOn I (Icc a b))
    (hb : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → I t - I s ≤ m t - m s)
    (hnull : volume (m '' Icc a b) = 0) : I b = I a := by
  set S := Icc a b with hS
  have hlip : ∀ u ∈ S, ∀ u' ∈ S, |I u - I u'| ≤ |m u - m u'| := by
    intro u hu u' hu'
    rcases le_total u u' with h | h
    · have h1 := hmono hu hu' h
      have h2 := hb u hu u' hu' h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have h1 := hmono hu' hu h
      have h2 := hb u' hu' u hu h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  set g : ℝ → ℝ := fun y => I (Function.invFunOn m S y) with hgdef
  have hg : ∀ u ∈ S, g (m u) = I u := fun u hu => by
    have h1 : Function.invFunOn m S (m u) ∈ S := Function.invFunOn_mem ⟨u, hu, rfl⟩
    have h2 : m (Function.invFunOn m S (m u)) = m u := Function.invFunOn_eq ⟨u, hu, rfl⟩
    have := hlip _ h1 u hu
    rw [h2, sub_self, abs_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hL : LipschitzOnWith 1 g (m '' S) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨u', hu', rfl⟩ := hy'
    rw [hg u hu, hg u' hu', Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact hlip u hu u' hu'
  have himg : g '' (m '' S) = I '' S := by
    rw [← image_comp]
    exact image_congr fun u hu => hg u hu
  have hvol : volume (I '' S) = 0 := by
    have h1 := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
    simp only [hausdorffMeasure_real, hnull, mul_zero, himg] at h1
    exact nonpos_iff_eq_zero.1 h1
  have hsub : Icc (I a) (I b) ⊆ I '' S := intermediate_value_Icc hab hI
  have h0 : volume (Icc (I a) (I b)) = 0 := measure_mono_null hsub hvol
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  exact le_antisymm (by linarith) (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

/-! ### The alive frontier -/

/-- The alive frontier beyond the mark: the infimum of the points `y > x` alive at time `t`. -/
def front (w : ℝ → ℝ) (x t : ℝ) : ℝ := sInf {y | x < y ∧ Alive w y t}

section Front

variable {w : ℝ → ℝ} (hw : Continuous w)
include hw

theorem front_set_nonempty (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    {y | x < y ∧ Alive w y t}.Nonempty := by
  obtain ⟨_, ⟨y, hxy, hy, -⟩⟩ := imgSet_nonempty hw x ht
  exact ⟨y, hxy, hy⟩

theorem le_front (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : x ≤ front w x t :=
  le_csInf (front_set_nonempty hw x ht) fun _ h => h.1.le

omit hw in
theorem front_le {x y t : ℝ} (hxy : x < y) (hy : Alive w y t) : front w x t ≤ y :=
  csInf_le ⟨x, fun _ h => h.1.le⟩ ⟨hxy, hy⟩

theorem alive_of_front_lt {x y t : ℝ} (ht : 0 ≤ t) (hy : front w x t < y) :
    x < y ∧ Alive w y t := by
  obtain ⟨y', ⟨hxy', hy'⟩, hlt⟩ := exists_lt_of_csInf_lt (front_set_nonempty hw x ht) hy
  exact ⟨hxy'.trans hlt, hy'.of_le hw hlt.le ht⟩

/-- The reciprocal gap of the geometric image is integrable on `[a, b] ⊆ [0, ∞)`. -/
theorem gap_intervalIntegrable (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun r => 2 / (rightImg w x r - w r)) volume a b := by
  have hv := MartChar.isForcePath_rightImg hw x
  refine (hv.intervalIntegrable_gap ha hab).congr fun r hr => ?_
  rw [uIoc_of_le hab] at hr
  have hr0 : 0 ≤ r := ha.trans hr.1.le
  simp only [Real.coe_toNNReal _ hr0]

/-- The integral of the reciprocal gap lies between `0` and the increment of the image. -/
theorem integral_gap_le (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ r in a..b, 2 / (rightImg w x r - w r) ∧
      ∫ r in a..b, 2 / (rightImg w x r - w r) ≤ rightImg w x b - rightImg w x a := by
  have hv := MartChar.isForcePath_rightImg hw x
  have h := hv.integral_gap_mem_uIcc ha hab
  have he : ∫ r in a..b, 2 / (rightImg w x ((r.toNNReal : ℝ≥0) : ℝ) - w ((r.toNNReal : ℝ≥0) : ℝ)) =
      ∫ r in a..b, 2 / (rightImg w x r - w r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hab] at hr
    simp only [Real.coe_toNNReal _ (ha.trans hr.1)]
  rw [he, Real.coe_toNNReal _ (ha.trans hab), Real.coe_toNNReal _ ha] at h
  have hmono : rightImg w x a ≤ rightImg w x b := rightImg_mono_time hw x ha hab
  rw [uIcc_of_le (sub_nonneg.2 hmono)] at h
  exact h

/-- **The bound by the frontier** (IG.tex 268-277). -/
theorem rightImg_sub_le_front (x : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    rightImg w x t - rightImg w x s ≤
      front w x t - front w x s + ∫ r in s..t, 2 / (rightImg w x r - w r) := by
  have ht : 0 ≤ t := hs.trans hst
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set y := front w x t + ε with hydef
  obtain ⟨hxy, hy⟩ := alive_of_front_lt hw (x := x) (y := y) ht (by linarith)
  have h1 := rightImg_le_gImg hw ht hxy hy
  have h2 := gImg_sub_rightImg_le hw hs hxy (hy.mono hst) fun y' hxy' hy' => front_le hxy' hy'
  have hcI : IntervalIntegrable (fun r => 2 / cflow w y r) volume 0 t :=
    (hy.continuousOn_inv hw).intervalIntegrable_of_Icc ht
  have hsub1 : uIcc (0 : ℝ) s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs, uIcc_of_le ht]
    exact Icc_subset_Icc_right hst
  have hsub2 : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst, uIcc_of_le ht]
    exact Icc_subset_Icc hs le_rfl
  have h3 : gImg w y t - gImg w y s = ∫ r in s..t, 2 / cflow w y r := by
    rw [hy.gImg_eq hw ⟨ht, le_rfl⟩, hy.gImg_eq hw ⟨hs, hst⟩,
      ← intervalIntegral.integral_add_adjacent_intervals (hcI.mono_set hsub1)
        (hcI.mono_set hsub2)]
    ring
  have h4 : ∫ r in s..t, 2 / cflow w y r ≤ ∫ r in s..t, 2 / (rightImg w x r - w r) := by
    refine intervalIntegral.integral_mono_ae_restrict hst (hcI.mono_set hsub2)
      (gap_intervalIntegrable hw x hs hst) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_rightImg_eq_zero hw x)] with r hr hrI
    have hr0 : 0 ≤ r := hs.trans hrI.1
    have hne : rightImg w x r ≠ w r := fun h => hr ⟨hr0, h⟩
    have hpos : 0 < rightImg w x r - w r :=
      sub_pos.2 (lt_of_le_of_ne (le_rightImg hw x hr0) (Ne.symm hne))
    have hle : rightImg w x r - w r ≤ cflow w y r := by
      have := rightImg_le_gImg hw hr0 hxy (hy.mono hrI.2)
      simp only [gImg] at this
      linarith
    exact div_le_div_of_nonneg_left zero_le_two hpos hle
  linarith

/-- **No excess** (IG.tex 278-283): if the alive frontier has a null range on `[0, t]`, the
geometric image solves `V_t = V_0 + ∫₀ᵗ 2/(V − w)`. -/
theorem rightImg_eq_integral (x : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hnull : volume (front w x '' Icc 0 t) = 0) :
    rightImg w x t = rightImg w x 0 + ∫ r in (0 : ℝ)..t, 2 / (rightImg w x r - w r) := by
  set D : ℝ → ℝ := fun r => rightImg w x r - ∫ u in (0 : ℝ)..r, 2 / (rightImg w x u - w u)
    with hD
  have hsplit : ∀ s r, 0 ≤ s → s ≤ r →
      ∫ u in (0 : ℝ)..r, 2 / (rightImg w x u - w u) =
        (∫ u in (0 : ℝ)..s, 2 / (rightImg w x u - w u)) +
          ∫ u in s..r, 2 / (rightImg w x u - w u) := fun s r hs hsr =>
    (intervalIntegral.integral_add_adjacent_intervals (gap_intervalIntegrable hw x le_rfl hs)
      (gap_intervalIntegrable hw x hs hsr)).symm
  have hcV : ContinuousOn (rightImg w x) (Icc 0 t) :=
    (continuousOn_rightImg hw x).mono Icc_subset_Ici_self
  have hcP : ContinuousOn (fun r => ∫ u in (0 : ℝ)..r, 2 / (rightImg w x u - w u)) (Icc 0 t) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (gap_intervalIntegrable hw x le_rfl ht) (left_mem_uIcc (a := (0 : ℝ)) (b := t))
    rwa [uIcc_of_le ht] at h
  have hcD : ContinuousOn D (Icc 0 t) := hcV.sub hcP
  have hmono : MonotoneOn D (Icc 0 t) := fun s hs r hr hsr => by
    simp only [hD]
    rw [hsplit s r hs.1 hsr]
    linarith [(integral_gap_le hw x hs.1 hsr).2]
  have hb : ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t, s ≤ r → D r - D s ≤ front w x r - front w x s :=
    fun s hs r hr hsr => by
      simp only [hD]
      rw [hsplit s r hs.1 hsr]
      linarith [rightImg_sub_le_front hw x hs.1 hsr]
  have h := eq_of_le_null ht hcD hmono hb hnull
  simp only [hD, intervalIntegral.integral_same, sub_zero] at h
  linarith

end Front

/-! ### The mark fields of a drive -/

/-- The driver read on `ℝ`. -/
def wR (W : ℝ≥0 → ℝ) : ℝ → ℝ := fun s => W s.toNNReal

/-- **The mark of a continuous driver** (fields `cont_v`, `v0`, `le`, `integrable`, `v_eq`, `null`
of `OneRightPath`). The integral equation `v_eq` uses that the alive frontier has a null range
(`hfront`). -/
theorem mark_fields {W : ℝ≥0 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {x : ℝ} (hx : 0 ≤ x)
    (hfront : ∀ T : ℝ, 0 ≤ T → volume (front (wR W) x '' Icc 0 T) = 0) :
    let V : ℝ≥0 → ℝ := fun t => rightImg (wR W) x t
    Continuous V ∧ V 0 = x ∧ (∀ t, W t ≤ V t) ∧
      (∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => (V s.toNNReal - W s.toNNReal)⁻¹) volume 0 t) ∧
      (∀ t : ℝ≥0, V t = x + ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal)) ∧
      volume {s : ℝ | 0 ≤ s ∧ W s.toNNReal = V s.toNNReal} = 0 := by
  intro V
  have hw : Continuous (wR W) := hW.comp continuous_real_toNNReal
  have hw0 : wR W 0 = 0 := by simp [wR, hW0]
  have hv : MartChar.IsForcePath W V := by
    have h := MartChar.isForcePath_rightImg hw x
    simp only [wR, Real.toNNReal_coe] at h
    exact h
  have hVt : ∀ s : ℝ, 0 ≤ s → V s.toNNReal = rightImg (wR W) x s := fun s hs => by
    simp only [V, Real.coe_toNNReal _ hs]
  refine ⟨hv.1, rightImg_zero hw hw0 hx, fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · have h := le_rightImg hw x t.coe_nonneg
    simpa only [wR, Real.toNNReal_coe] using h
  · refine (hv.intervalIntegrable_inv_sub t).neg.congr fun s _ => ?_
    simp only [Pi.neg_apply]
    rw [← inv_neg, neg_sub]
  · have h := rightImg_eq_integral hw x t.coe_nonneg (hfront t t.coe_nonneg)
    rw [rightImg_zero hw hw0 hx] at h
    show rightImg (wR W) x t = _
    rw [h]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp only [hVt s hs.1, wR]
  · refine measure_mono_null (fun s hs => ?_) hv.2.2.2
    exact ⟨hs.1, hs.2.symm⟩

end IGBlueprint.Lib.N1_1
