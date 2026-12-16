import IGBlueprint.Lib.N2_5SeedPath
import InteractingSLE.Spec.Supplement.GB6LifeBase
import InteractingSLE.Spec.Sec2.MartingaleFinalGeom
import InteractingSLE.Spec.Sec2.MartingaleFinalNull
import InteractingSLE.Spec.Sec2.MartingaleDefect

/-!
# The seed coordinate: the geometric image of `0⁺`

The seed coordinate is the image of `0⁺` under the Loewner flow,
`seedImg w t = rightImg (frz w t) 0 t`, read with the driver frozen at the current time
(`frz w T s = w (min s T)`), so that only the driver on `[0, t]` is used.

Deterministic part, for one path of an integrated evolution (`seedPath_of`):

* `seedImg_zero`, `continuousOn_seedImg`, `le_seedImg`, `intervalIntegrable_seedImg`,
  `volume_seedImg`: start at `0`, continuity before `ζ`, `w ≤ v`, integrable reciprocal gap and null
  collision set (Leo's `rightImg` toolbox for the driver frozen at a time `T < ζ`, transported by
  `Supp8.GB6.rightImg_congr`);
* `le_of_eqs`: two solutions of `v_t = x + ∫₀ᵗ 2/(v − w)` stay ordered if they start ordered
  (on an interval where the lower one is above, its drift is smaller off the null collision set
  of the upper one); this gives `v ≤ V^{R,i}`.

The remaining probabilistic inputs are `SeedAdaptStatement` (an adapted version of the seed image)
and `SeedNoDefectStatement` (no singular motion of the seed image before `ζ`);
`seedCoord_of` derives `SeedCoordStatement` from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_5

open InteractingSLE InteractingSLE.MartChar.RealFlow

/-- The driver frozen at `T`, read on `ℝ`. -/
def frz (w : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ → ℝ := fun s => w (min s.toNNReal T)

/-- The image of the seed `0⁺`, read with the driver frozen at the current time. -/
def seedImg (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := rightImg (frz w t) 0 t

/-- Two coefficients: `2/(a − b) = −2 (b − a)⁻¹`. -/
theorem two_div_sub (a b : ℝ) : 2 / (a - b) = -2 * (b - a)⁻¹ := by
  rw [div_eq_mul_inv, ← neg_sub b a, inv_neg]
  ring

theorem gap_integrable {w v : ℝ≥0 → ℝ} {t : ℝ}
    (h : IntervalIntegrable (fun s : ℝ => (w s.toNNReal - v s.toNNReal)⁻¹) volume 0 t) :
    IntervalIntegrable (fun s : ℝ => 2 / (v s.toNNReal - w s.toNNReal)) volume 0 t :=
  (h.const_mul (-2)).congr fun s _ => (two_div_sub (v s.toNNReal) (w s.toNNReal)).symm

/-- **Comparison of two force coordinates.** Two solutions of `v_t = x + ∫₀ᵗ 2/(v − w)` before `ζ`
that start ordered stay ordered, provided the upper one stays above the driver with a null
collision set. -/
theorem le_of_eqs {w u v : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {xu xv : ℝ} (hx : xv ≤ xu)
    (hu : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      u t = xu + ∫ s in (0 : ℝ)..t, 2 / (u s.toNNReal - w s.toNNReal))
    (hv : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      v t = xv + ∫ s in (0 : ℝ)..t, 2 / (v s.toNNReal - w s.toNNReal))
    (hui : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      IntervalIntegrable (fun s : ℝ => (w s.toNNReal - u s.toNNReal)⁻¹) volume 0 t)
    (hvi : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      IntervalIntegrable (fun s : ℝ => (w s.toNNReal - v s.toNNReal)⁻¹) volume 0 t)
    (hwu : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → w t ≤ u t)
    (hnull : volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = u s.toNNReal} = 0)
    (huc : ContinuousOn u {t | (t : ℝ≥0∞) < ζ}) (hvc : ContinuousOn v {t | (t : ℝ≥0∞) < ζ})
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) < ζ) : v t ≤ u t := by
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hlt': ∀ s : ℝ, s ∈ Icc (0 : ℝ) t → (s.toNNReal : ℝ≥0∞) < ζ := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht
  have hmaps : MapsTo Real.toNNReal (Icc (0 : ℝ) t) {t | (t : ℝ≥0∞) < ζ} := fun s hs => hlt' s hs
  have hfc : ContinuousOn (fun s : ℝ => v s.toNNReal) (Icc 0 t) :=
    hvc.comp continuous_real_toNNReal.continuousOn hmaps
  have hgc : ContinuousOn (fun s : ℝ => u s.toNNReal) (Icc 0 t) :=
    huc.comp continuous_real_toNNReal.continuousOn hmaps
  set S := {s ∈ Icc (0 : ℝ) t | v s.toNNReal ≤ u s.toNNReal} with hS
  have hSc : IsClosed S := isClosed_Icc.isClosed_le hfc hgc
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, ht0⟩, ?_⟩
    have h0ζ : ((0 : ℝ≥0) : ℝ≥0∞) < ζ := lt_of_le_of_lt (by simp) ht
    rw [Real.toNNReal_zero, hu 0 h0ζ, hv 0 h0ζ]
    simp [hx]
  have hSb : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  set s₀ := sSup S with hs₀
  have hs₀S : s₀ ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSb
  have hs₀0 : 0 ≤ s₀ := hs₀S.1.1
  have hs₀t : s₀ < t := by
    refine lt_of_le_of_ne hs₀S.1.2 fun he => ?_
    have h2 := hs₀S.2
    rw [he, Real.toNNReal_coe] at h2
    linarith
  have hafter : ∀ s ∈ Ioc s₀ t, u s.toNNReal < v s.toNNReal := fun s hs => by
    by_contra hle0
    have hle := not_lt.1 hle0
    have : s ≤ s₀ := le_csSup hSb ⟨⟨hs₀0.trans hs.1.le, hs.2⟩, hle⟩
    linarith [hs.1]
  have Iv := gap_integrable (hvi t ht)
  have Iu := gap_integrable (hui t ht)
  have hsub0 : uIcc (0 : ℝ) s₀ ⊆ uIcc 0 t :=
    uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs₀0 hs₀t.le)
  have hsub1 : uIcc s₀ (t : ℝ) ⊆ uIcc 0 t :=
    uIcc_subset_uIcc (mem_uIcc_of_le hs₀0 hs₀t.le) right_mem_uIcc
  have hr := hlt' s₀ hs₀S.1
  have e1 : v t - v s₀.toNNReal =
      ∫ s in s₀..(t : ℝ), 2 / (v s.toNNReal - w s.toNNReal) := by
    rw [hv t ht, hv _ hr, Real.coe_toNNReal _ hs₀0,
      ← intervalIntegral.integral_interval_sub_left Iv (Iv.mono_set hsub0)]
    ring
  have e2 : u t - u s₀.toNNReal =
      ∫ s in s₀..(t : ℝ), 2 / (u s.toNNReal - w s.toNNReal) := by
    rw [hu t ht, hu _ hr, Real.coe_toNNReal _ hs₀0,
      ← intervalIntegral.integral_interval_sub_left Iu (Iu.mono_set hsub0)]
    ring
  have hmono : ∫ s in s₀..(t : ℝ), 2 / (v s.toNNReal - w s.toNNReal) ≤
      ∫ s in s₀..(t : ℝ), 2 / (u s.toNNReal - w s.toNNReal) := by
    refine intervalIntegral.integral_mono_ae_restrict hs₀t.le (Iv.mono_set hsub1)
      (Iu.mono_set hsub1) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull,
      measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := s₀))] with s hs1 hs2 hs
    have hsI : s ∈ Ioc s₀ t := ⟨lt_of_le_of_ne hs.1 fun h => hs2 h.symm, hs.2⟩
    have hsζ := hlt' s ⟨hs₀0.trans hs.1, hs.2⟩
    have hwu' := hwu _ hsζ
    have hne : w s.toNNReal ≠ u s.toNNReal := fun he => hs1 ⟨hs₀0.trans hs.1, hsζ, he⟩
    have hgap : 0 < u s.toNNReal - w s.toNNReal := sub_pos.2 (lt_of_le_of_ne hwu' hne)
    have hv' := hafter s hsI
    exact div_le_div_of_nonneg_left (by norm_num) hgap (by linarith)
  have h3 := hs₀S.2
  linarith

section Det

variable {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

theorem continuous_frz (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < ζ) : Continuous (frz w T) := by
  have h := hw.comp_continuous (continuous_real_toNNReal.min continuous_const)
    (f := fun s : ℝ => min s.toNNReal T) fun s =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) hT
  exact h

theorem frz_eq {T : ℝ≥0} {s : ℝ} (hs : s.toNNReal ≤ T) : frz w T s = w s.toNNReal := by
  simp only [frz, min_eq_left hs]

theorem seedImg_eq (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {t T : ℝ≥0} (htT : t ≤ T)
    (hT : (T : ℝ≥0∞) < ζ) : seedImg w t = rightImg (frz w T) 0 t :=
  Supp8.GB6.rightImg_congr (continuous_frz hw hT) t.coe_nonneg fun r hr => by
    have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    rw [frz_eq h1, frz_eq (h1.trans htT)]

theorem isForcePath_frz (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < ζ) :
    MartChar.IsForcePath (fun t : ℝ≥0 => frz w T t) (fun t : ℝ≥0 => rightImg (frz w T) 0 t) :=
  MartChar.isForcePath_rightImg (continuous_frz hw hT) 0

theorem seedImg_zero (hw0 : w 0 = 0) : seedImg w 0 = 0 := by
  have hc : frz w 0 = fun _ => 0 := funext fun s => by
    simp only [frz]
    rw [min_eq_right zero_le, hw0]
  simp only [seedImg]
  rw [hc, NNReal.coe_zero]
  exact rightImg_zero continuous_const rfl le_rfl

theorem continuousOn_seedImg (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) :
    ContinuousOn (seedImg w) {t | (t : ℝ≥0∞) < ζ} := by
  intro t₀ ht₀
  obtain ⟨T, hT1, hT2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht₀
  have hT1' : t₀ < T := ENNReal.coe_lt_coe.1 hT1
  have hc : Continuous (fun t : ℝ≥0 => rightImg (frz w T) 0 t) := (isForcePath_frz hw hT2).1
  refine (hc.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [Iio_mem_nhds hT1'] with t ht
  exact (seedImg_eq hw (le_of_lt ht) hT2).symm

theorem le_seedImg (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) : w t ≤ seedImg w t := by
  have h := le_rightImg (continuous_frz hw ht) 0 t.coe_nonneg
  have e : frz w t t = w t := by simp only [frz, Real.toNNReal_coe, min_self]
  rw [e] at h
  exact h

theorem intervalIntegrable_seedImg (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) :
    IntervalIntegrable (fun s : ℝ => (w s.toNNReal - seedImg w s.toNNReal)⁻¹) volume 0 t := by
  have h := (isForcePath_frz hw ht).intervalIntegrable_inv_sub t
  refine h.congr fun s hs => ?_
  rw [uIoc_of_le t.coe_nonneg] at hs
  have h1 : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
  have h2 : ((s.toNNReal : ℝ)).toNNReal ≤ t := by rw [Real.toNNReal_coe]; exact h1
  show (frz w t (s.toNNReal : ℝ) - rightImg (frz w t) 0 (s.toNNReal : ℝ))⁻¹ =
    (w s.toNNReal - seedImg w s.toNNReal)⁻¹
  rw [frz_eq h2, Real.toNNReal_coe, seedImg_eq hw h1 ht]

theorem volume_seedImg (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) :
    volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = seedImg w s.toNNReal} =
      0 := by
  have hA : ∀ q : ℚ, volume {s : ℝ | 0 ≤ s ∧ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < ζ ∧
      rightImg (frz w (q : ℝ).toNNReal) 0 s = frz w (q : ℝ).toNNReal s} = 0 := fun q => by
    by_cases hq : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < ζ
    · refine measure_mono_null ?_ (volume_rightImg_eq_zero (continuous_frz hw hq) 0)
      intro s hs
      exact ⟨hs.1, hs.2.2⟩
    · refine measure_mono_null ?_ measure_empty
      intro s hs
      exact (hq hs.2.1).elim
  refine measure_mono_null (fun s hs => ?_) (measure_iUnion_null hA)
  obtain ⟨hs0, hsζ, hseq⟩ := hs
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hsζ
  have hr1' : s < r := by
    have h := ENNReal.coe_lt_coe.1 hr1
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0] at h
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr1'
  have hqr : (q : ℝ).toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hq2.le
  have hqζ : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < ζ :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hqr) hr2
  have hsq : s.toNNReal ≤ (q : ℝ).toNNReal := Real.toNNReal_le_toNNReal hq1.le
  refine mem_iUnion.2 ⟨q, hs0, hqζ, ?_⟩
  rw [frz_eq hsq, hseq, seedImg_eq hw hsq hqζ, Real.coe_toNNReal _ hs0]

end Det

/-- **The seed path on one path of an integrated evolution**, given the absence of singular motion
of the seed image. -/
theorem seedPath_of {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
    {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) (hxR : ∀ i, 0 ≤ xR i)
    (hdef : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      seedImg w t = ∫ s in (0 : ℝ)..t, 2 / (seedImg w s.toNNReal - w s.toNNReal)) :
    SeedPath w vR (seedImg w) ζ := by
  obtain ⟨hw0, -, -, hwc, -, hvRc, -, -, hwvR, -, -, hgapR, -, -, hvReq, -, hnullR, -⟩ := h
  refine ⟨seedImg_zero hw0, continuousOn_seedImg hwc,
    fun t ht => ⟨le_seedImg hwc ht, fun i => ?_⟩,
    fun t ht => intervalIntegrable_seedImg hwc ht, hdef, volume_seedImg hwc⟩
  exact le_of_eqs (hxR i) (fun t ht => hvReq t ht i)
    (fun t ht => by rw [zero_add]; exact hdef t ht)
    (fun t ht => hgapR t ht i) (fun t ht => intervalIntegrable_seedImg hwc ht)
    (fun t ht => hwvR t ht i) (hnullR i) (hvRc i) (continuousOn_seedImg hwc) t ht

/-- `SeedPath` only sees the coordinate at `0` and before `ζ`. -/
theorem seedPath_congr {nR : ℕ} {w : ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {v v' : ℝ≥0 → ℝ}
    {ζ : ℝ≥0∞} (h : SeedPath w vR v ζ) (h0 : v' 0 = 0)
    (heq : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → v' t = v t) : SeedPath w vR v' ζ := by
  obtain ⟨-, hc, hle, hint, heqn, hnull⟩ := h
  have hIcc : ∀ (t : ℝ≥0) (s : ℝ), (t : ℝ≥0∞) < ζ → s ≤ t → (s.toNNReal : ℝ≥0∞) < ζ :=
    fun t s ht hs => lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs)) ht
  refine ⟨h0, hc.congr fun t ht => heq t ht, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [heq t ht]
    exact hle t ht
  · refine (hint t ht).congr fun s hs => ?_
    rw [uIoc_of_le t.coe_nonneg] at hs
    simp only [heq _ (hIcc t s ht hs.2)]
  · rw [heq t ht, heqn t ht]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp only [heq _ (hIcc t s ht hs.2)]
  · refine measure_mono_null ?_ hnull
    intro s hs
    exact ⟨hs.1, hs.2.1, hs.2.2.trans (heq _ hs.2.1)⟩

/-- Setting a coordinate to `0` at time `0` keeps it adapted before `ζ`. -/
theorem adaptedBefore_patch {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {ζ : Ω → ℝ≥0∞} {V W : ℝ≥0 → Ω → ℝ} (hW : AdaptedBefore 𝓕 ζ W) (hV : AdaptedBefore 𝓕 ζ V) :
    AdaptedBefore 𝓕 ζ (fun t ω => if t = 0 then 0 else V t ω) := by
  intro t A hA
  by_cases ht : t = 0
  · subst ht
    by_cases h0 : (0 : ℝ) ∈ A
    · convert hW 0 univ MeasurableSet.univ using 1
      ext ω
      simp [h0]
    · convert @MeasurableSet.empty Ω (𝓕 0) using 1
      ext ω
      simp [h0]
  · convert hV t A hA using 1
    ext ω
    simp [ht]

/-- **Named input (not proved): an adapted version of the seed image.** -/
def SeedAdaptStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ), IsOrderedForceWord xL xR → (∀ i, 0 < xR i) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
      (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ →
    ∃ V : ℝ≥0 → Ω → ℝ, AdaptedBefore 𝓕 ζ V ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → V t ω = seedImg (fun s => W s ω) t

/-- **Named input (not proved): no singular motion of the seed image before `ζ`.** -/
def SeedNoDefectStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ), IsOrderedForceWord xL xR → (∀ i, 0 < xR i) →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
      (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ →
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      seedImg (fun s => W s ω) t =
        ∫ s in (0 : ℝ)..t, 2 / (seedImg (fun s => W s ω) s.toNNReal - W s.toNNReal ω)

/-- **The seed coordinate from the two probabilistic inputs.** -/
theorem seedCoord_of (hA : SeedAdaptStatement) (hD : SeedNoDefectStatement) :
    SeedCoordStatement := by
  intro κ hκ nL nR xL xR ρL ρR hord hpos Ω mΩ P _ 𝓕 W VL VR B ζ hE
  obtain ⟨V, hVa, hV⟩ := hA κ hκ xL xR ρL ρR hord hpos P 𝓕 W VL VR B ζ hE
  have hD' := hD κ hκ xL xR ρL ρR hord hpos P 𝓕 W VL VR B ζ hE
  refine ⟨fun t ω => if t = 0 then 0 else V t ω, adaptedBefore_patch hE.2.1 hVa, ?_⟩
  filter_upwards [hE.2.2.2.2, hV, hD'] with ω hp hVω hDω
  have hs := seedPath_of hp (fun i => (hpos i).le) hDω
  refine seedPath_congr hs (by simp) fun t ht => ?_
  by_cases h0 : t = 0
  · subst h0
    simpa using (seedImg_zero (w := fun s => W s ω) hp.1).symm
  · simpa [h0] using hVω t ht

end IGBlueprint.Lib.N2_5

