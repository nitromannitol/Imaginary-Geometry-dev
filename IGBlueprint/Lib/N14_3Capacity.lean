import IGBlueprint.Lib.N24_5K
import InteractingSLE.Spec.Sec7.SideHeightGeom

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_3

open IGBlueprint InteractingSLE

private def unitTime (t : ℝ≥0) : unitInterval :=
  ⟨(t : ℝ) / (1 + t), div_nonneg t.coe_nonneg (by positivity),
    (div_le_one (by positivity)).2 (by linarith)⟩

private theorem unitTime_lt_one (t : ℝ≥0) : (unitTime t : ℝ) < 1 :=
  (div_lt_one (by positivity)).2 (by linarith)

private theorem strictMono_unitTime : StrictMono unitTime := by
  intro s t h
  change (s : ℝ) / (1 + s) < (t : ℝ) / (1 + t)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hst : (s : ℝ) < t := h
  nlinarith

private def capacityTime (u : unitInterval) : ℝ≥0 := ((u : ℝ) / (1 - u)).toNNReal

private theorem capacityTime_unitTime (t : ℝ≥0) : capacityTime (unitTime t) = t := by
  unfold capacityTime unitTime
  have hd : 0 < 1 + (t : ℝ) := by positivity
  have he : 1 - (t : ℝ) / (1 + t) = 1 / (1 + t) := by field_simp; ring
  simp only [he, div_div_div_cancel_right₀ hd.ne', div_one, Real.toNNReal_coe]

private theorem unitTime_capacityTime {u : unitInterval} (hu : (u : ℝ) < 1) :
    unitTime (capacityTime u) = u := by
  apply Subtype.ext
  show ((capacityTime u : ℝ) / (1 + (capacityTime u : ℝ))) = (u : ℝ)
  unfold capacityTime
  rw [Real.coe_toNNReal _ (div_nonneg u.2.1 (sub_nonneg.2 hu.le))]
  have hden : 1 - (u : ℝ) ≠ 0 := (sub_pos.2 hu).ne'
  rw [show 1 + (u : ℝ) / (1 - u) = 1 / (1 - u) by field_simp; ring]
  field_simp

private theorem raw_apply_of_lt {a : Stage} (ha : a.generated) (u : unitInterval) (hu : (u : ℝ) < 1) :
    PathMeasurable.raw a u = pt (a.η (capacityTime u)) := by
  rw [PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated ha)]
  exact ite_eq_left hu

private theorem raw_image_prefix {a : Stage} (ha : a.generated) (t : ℝ≥0) :
    (PathMeasurable.raw a) '' Iic (unitTime t) = pt '' a.track t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : (u : ℝ) < 1 := lt_of_le_of_lt hu (unitTime_lt_one t)
    have hut : capacityTime u ≤ t := by
      apply strictMono_unitTime.le_iff_le.1
      rw [unitTime_capacityTime hu']
      exact hu
    exact ⟨a.η (capacityTime u), ⟨capacityTime u, ⟨zero_le, hut⟩, rfl⟩,
      (raw_apply_of_lt ha u hu').symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨unitTime s, strictMono_unitTime.monotone hs.2,
      (raw_apply_of_lt ha (unitTime s) (unitTime_lt_one s)).trans
        (congrArg (pt ∘ a.η) (capacityTime_unitTime s))⟩

private theorem eq_time_of_track_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (haTop : a.life = ⊤) (hbTop : b.life = ⊤) (hW : Continuous a.W) (hW' : Continuous b.W)
    (h₀ : a.W 0 = 0) (h₀' : b.W 0 = 0) {s t : ℝ≥0} (h : a.track s = b.track t) : s = t := by
  let W := fun u : ℝ => a.W u.toNNReal
  let V := fun u : ℝ => b.W u.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hVc : Continuous V := hW'.comp continuous_real_toNNReal
  have hW₀ : W 0 = 0 := by simpa only [W, Real.toNNReal_zero] using h₀
  have hV₀ : V 0 = 0 := by simpa only [V, Real.toNNReal_zero] using h₀'
  have hA := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace ha.1
    (show (s : ℝ≥0∞) < a.life by rw [haTop]; exact ENNReal.coe_lt_top)
  have hB := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1
    (show (t : ℝ≥0∞) < b.life by rw [hbTop]; exact ENNReal.coe_lt_top)
  have he : (⟨QuantumZipper.fwdHull W s, isHPHull_fwdHull hWc s.coe_nonneg⟩ : HPHull) =
      ⟨QuantumZipper.fwdHull V t, isHPHull_fwdHull hVc t.coe_nonneg⟩ := by
    apply Subtype.ext
    change QuantumZipper.fwdHull W s = QuantumZipper.fwdHull V t
    rw [hA, hB]
    exact congrArg fillH h
  have hcap := congrArg HPHull.hcap he
  rw [hcap_fwdHull hWc hW₀ s.coe_nonneg, hcap_fwdHull hVc hV₀ t.coe_nonneg] at hcap
  exact Subtype.ext (show (s : ℝ) = (t : ℝ) by linarith only [hcap])

/-- The directed unparametrized path of a generated chord of infinite lifetime determines its
capacity-parametrized tip. Matching prefixes have equal filled hulls and thus equal capacity. -/
theorem eta_eq_of_path_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (haTop : a.life = ⊤) (hbTop : b.life = ⊤) (hW : Continuous a.W) (hW' : Continuous b.W)
    (h₀ : a.W 0 = 0) (h₀' : b.W 0 = 0) (he : a.path = b.path) : a.η = b.η := by
  have hraw : Curve.ofRaw (PathMeasurable.raw a) = Curve.ofRaw (PathMeasurable.raw b) := by
    rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha),
      ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb), he]
  have hm := IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq hraw
  funext s
  obtain ⟨u, hu, htrace⟩ := N24_5.exists_match hm (unitTime s)
  rw [raw_apply_of_lt ha _ (unitTime_lt_one s), capacityTime_unitTime] at hu
  have hu1 : (u : ℝ) < 1 := by
    refine lt_of_le_of_ne u.2.2 fun heq => ?_
    have hue : u = 1 := Subtype.ext heq
    rw [hue, PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated hb)] at hu
    change (if (1 : ℝ) < 1 then _ else _) = _ at hu
    simp only [lt_irrefl, ite_false, Stage.endPoint, hbTop, ite_true] at hu
    exact OnePoint.coe_ne_infty _ hu.symm
  let t := capacityTime u
  have hu' : u = unitTime t := (unitTime_capacityTime hu1).symm
  rw [hu', raw_image_prefix ha, raw_image_prefix hb] at htrace
  have ht := eq_time_of_track_eq ha hb haTop hbTop hW hW' h₀ h₀'
    (OnePoint.coe_injective.image_injective htrace)
  rw [raw_apply_of_lt hb u hu1, ← show s = capacityTime u from ht] at hu
  exact (OnePoint.coe_injective hu).symm

end IGBlueprint.Lib.N14_3
