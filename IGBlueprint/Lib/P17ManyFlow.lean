import InteractingSLE.Spec.Sec2.MartingaleFinalGeom
import InteractingSLE.Frozen.Spec.AdaptedBefore

/-!
# The flow of a point as an adapted process

The distance from the image of `y` to the driver, with the drift `2 / z` replaced by `2 / max z c`. It exists up to the lifetime
of the driver, is adapted, and is the distance itself as long as that is at least `c`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

theorem exists_flow {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ}
    (hW : AdaptedBefore 𝓕 ζ W) (hWc : ∀ ω, ContinuousOn (W · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω}) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ∃ Z : ℝ≥0 → Ω → ℝ, AdaptedBefore 𝓕 ζ Z ∧ (∀ ω, ContinuousOn (Z · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω}) ∧
      (∀ ω (t : ℝ≥0), (t : ℝ≥0∞) < ζ ω → Z t ω = y - W t ω + ∫ s in (0 : ℝ)..t, 2 / max (Z s.toNNReal ω) c) ∧
      ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) < ζ ω → ∀ X : ℝ → ℝ, IsPosSol (fun u : ℝ => W u.toNNReal ω) y t X →
        (∀ s ∈ Icc (0 : ℝ) t, c ≤ X s) → ∀ s ∈ Icc (0 : ℝ) t, Z s.toNNReal ω = X s := by
  classical
  have hbef : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := fun t => by
    simpa using hW t univ MeasurableSet.univ
  have hlt : ∀ {ω} {s t : ℝ≥0}, s ≤ t → (t : ℝ≥0∞) < ζ ω → (s : ℝ≥0∞) < ζ ω :=
    fun hs ht => (ENNReal.coe_le_coe.2 hs).trans_lt ht
  -- the driver stopped at `t`, on the samples with a longer life
  let V : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun t s ω => if (t : ℝ≥0∞) < ζ ω then W (min s t) ω else 0
  have hVc : ∀ t ω, Continuous (V t · ω) := by
    intro t ω
    by_cases ht : (t : ℝ≥0∞) < ζ ω
    · simp only [V, if_pos ht]
      exact (hWc ω).comp_continuous (continuous_id.min continuous_const)
        fun s => hlt (min_le_right s t) ht
    · simp only [V, if_neg ht]
      exact continuous_const
  have hVm : ∀ t s, Measurable[𝓕 t] (V t s) := by
    intro t s A hA
    have h1 : MeasurableSet[𝓕 t] {ω | ((min s t : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ W (min s t) ω ∈ A} :=
      𝓕.mono (min_le_right s t) _ (hW (min s t) A hA)
    have e : V t s ⁻¹' A = ({ω | (t : ℝ≥0∞) < ζ ω} ∩
        {ω | ((min s t : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ W (min s t) ω ∈ A}) ∪
        ({ω | (t : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ A}) := by
      ext ω
      by_cases ht : (t : ℝ≥0∞) < ζ ω
      · have h2 : ((min s t : ℝ≥0) : ℝ≥0∞) < ζ ω := hlt (min_le_right s t) ht
        simp only [V, mem_preimage, if_pos ht, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff,
          ht, h2, true_and, not_true, false_and, or_false, ↓reduceIte]
      · simp only [V, mem_preimage, if_neg ht, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff,
          ht, false_and, not_false_eq_true, true_and, false_or, ↓reduceIte]
    rw [e]
    exact ((hbef t).inter h1).union ((hbef t).compl.inter (MeasurableSet.const _))
  let w : ℝ≥0 → Ω → ℝ → ℝ := fun t ω => Bessel.realPath (V t) ω
  have hwc : ∀ t ω, Continuous (w t ω) := fun t ω => (hVc t ω).comp continuous_real_toNNReal
  have hw : ∀ {ω} {t : ℝ≥0} {r : ℝ}, (t : ℝ≥0∞) < ζ ω → r ≤ t → w t ω r = W r.toNNReal ω := by
    intro ω t r ht hr
    have h1 : min r.toNNReal t = r.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)
    change (if (t : ℝ≥0∞) < ζ ω then W (min r.toNNReal t) ω else 0) = _
    rw [if_pos ht, h1]
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => regFlow (w t ω) c y t
  have hZm : ∀ t, Measurable[𝓕 t] (Z t) := by
    intro t
    let G : Filtration ℝ≥0 mΩ := ⟨fun _ => 𝓕 t, monotone_const, fun _ => 𝓕.le t⟩
    exact MartChar.measurable_regFlow_realPath (𝓕 := G) (W := V t) (hVm t) (hVc t) hc y t
  -- the flows of two stopped drivers agree as long as both run
  have hZ : ∀ {ω} {t : ℝ≥0} {r : ℝ}, (t : ℝ≥0∞) < ζ ω → r ∈ Icc (0 : ℝ) t →
      Z r.toNNReal ω = regFlow (w t ω) c y r := by
    intro ω t r ht hr
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hr0 : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1
    have key : EqOn (OneForce.lipSol (Bessel.regDrift 2 c) y fun u => -w r.toNNReal ω u)
        (regFlow (w t ω) c y) (Icc 0 r) := by
      refine OneForce.eqOn_lipSol (lipData_regDrift_two (hwc _ ω) hc) hr.1
        ((continuousOn_regFlow (hwc t ω) hc y).mono fun s hs => hs.1) fun s hs => ?_
      have e1 : w t ω s = W s.toNNReal ω := hw ht (hs.2.trans hr.2)
      have e2 : w r.toNNReal ω s = W s.toNNReal ω := hw (hlt hrt ht) (by rw [hr0]; exact hs.2)
      have e3 := regFlow_eq (hwc t ω) hc y hs.1
      rw [e1] at e3
      rw [e2]
      exact e3
    have h2 := key ⟨hr.1, le_rfl⟩
    change regFlow (w r.toNNReal ω) c y ((r.toNNReal : ℝ≥0) : ℝ) = _
    rw [hr0]
    exact h2
  refine ⟨Z, fun t A hA => (hbef t).inter (hZm t hA), fun ω t ht => ?_, fun ω t ht => ?_,
    fun ω t ht X hX hcX s hs => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (show (t : ℝ≥0∞) < ζ ω from ht)
    have hnhds : Iic r ∈ 𝓝 t := Iic_mem_nhds (ENNReal.coe_lt_coe.1 hr)
    have h1 : ContinuousOn (fun s : ℝ≥0 => regFlow (w r ω) c y (s : ℝ)) (Iic r) :=
      ((continuousOn_regFlow (hwc r ω) hc y).comp_continuous NNReal.continuous_coe
        fun s => s.coe_nonneg).continuousOn
    have h2 : ContinuousOn (Z · ω) (Iic r) := h1.congr fun s hs => by
      have := hZ (r := (s : ℝ)) hr' ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
      rwa [Real.toNNReal_coe] at this
    exact (h2.continuousAt hnhds).continuousWithinAt
  · have h1 := regFlow_eq (hwc t ω) hc y t.coe_nonneg
    have h2 : w t ω t = W t ω := by
      rw [hw ht le_rfl, Real.toNNReal_coe]
    have h3 : ∫ s in (0 : ℝ)..t, Bessel.regDrift 2 c (regFlow (w t ω) c y s) =
        ∫ s in (0 : ℝ)..t, 2 / max (Z s.toNNReal ω) c := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      change 2 / max (regFlow (w t ω) c y s) c = 2 / max (Z s.toNNReal ω) c
      rw [hZ ht hs]
    rw [h2, h3] at h1
    exact h1.trans (by ring)
  · have hX' : IsPosSol (w t ω) y t X := by
      refine ⟨hX.1, fun r hr => ?_⟩
      have h1 := hX.2 r hr
      rw [hw ht hr.2]
      exact h1
    exact (hZ ht hs).trans (hX'.eqOn_regFlow (hwc t ω) hc t.coe_nonneg hcX hs)

end IGBlueprint.Lib.BoundaryPoint.Many
