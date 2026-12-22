import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N24_5DCore

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Polarity of points for a plane ray, reduced to two facts about its law: invariance under
rotations of the plane, and zero area of the trace. Dilation invariance is part of `PlaneLaw`. -/

namespace IGBlueprint.Lib.N28_4

/-- The pairs `(e, y)` with `y` in the closure of the rational points of `e.η` on some
interval `[-n, n]`. On continuous rays this says `y ∈ range e.η`. -/
def hitSet : Set (PlaneRay × ℂ) :=
  ⋃ n : ℕ, {z | (⨅ (q : ℚ) (_ : |q| ≤ (n : ℚ)), edist (z.1.η q) z.2) = 0}

theorem measurableSet_hitSet : MeasurableSet hitSet := by
  have hT : Measurable (fun a : PlaneRay =>
      (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))) :=
    Measurable.of_comap_le le_rfl
  have hη : Measurable (fun a : PlaneRay => a.η) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp hT
  refine MeasurableSet.iUnion fun n => measurableSet_eq_fun ?_ measurable_const
  refine Measurable.iInf fun q => Measurable.iInf fun _ => ?_
  exact (((measurable_pi_apply (q : ℝ)).comp hη).comp measurable_fst).edist measurable_snd

theorem mem_hitSet_iff {a : PlaneRay} (ha : Continuous a.η) (y : ℂ) :
    (a, y) ∈ hitSet ↔ y ∈ range a.η := by
  have hf : Continuous (fun s : ℝ => edist (a.η s) y) := ha.edist continuous_const
  simp only [hitSet, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    have hK : IsCompact (Icc (-(n : ℝ)) n) := isCompact_Icc
    have h0 : (0 : ℝ) ∈ Icc (-(n : ℝ)) n := ⟨by simp, by simp⟩
    obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn ⟨0, h0⟩ hf.continuousOn
    have hle : edist (a.η s) y ≤ ⨅ (q : ℚ) (_ : |q| ≤ (n : ℚ)), edist (a.η q) y := by
      refine le_iInf fun q => le_iInf fun hq => hmin ?_
      have h : |(q : ℝ)| ≤ n := by exact_mod_cast hq
      exact abs_le.1 h
    rw [hn] at hle
    exact ⟨s, edist_eq_zero.1 (le_antisymm hle bot_le)⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |s|
    refine ⟨n, ?_⟩
    have hs : s ∈ closure ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | |q| ≤ (n : ℚ)}) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      have hgap : 0 < (n : ℝ) - |s| := sub_pos.2 hn
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn
        (show s - min δ ((n : ℝ) - |s|) < s + min δ ((n : ℝ) - |s|) by
          linarith [lt_min hδ hgap])
      have hqs : |(q : ℝ) - s| < min δ ((n : ℝ) - |s|) :=
        abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      have hq : |(q : ℝ)| ≤ n := by
        have h3 := abs_sub_abs_le_abs_sub (q : ℝ) s
        have h4 := hqs.le.trans (min_le_right _ _)
        linarith
      refine ⟨(q : ℝ), ⟨q, by exact_mod_cast hq, rfl⟩, ?_⟩
      rw [dist_comm, Real.dist_eq]
      exact hqs.trans_le (min_le_left _ _)
    have hcl : IsClosed {u : ℝ |
        (⨅ (q : ℚ) (_ : |q| ≤ (n : ℚ)), edist (a.η q) (a.η s)) ≤ edist (a.η u) (a.η s)} :=
      isClosed_le continuous_const (ha.edist continuous_const)
    have hsub : (fun q : ℚ => (q : ℝ)) '' {q : ℚ | |q| ≤ (n : ℚ)} ⊆ {u : ℝ |
        (⨅ (q : ℚ) (_ : |q| ≤ (n : ℚ)), edist (a.η q) (a.η s)) ≤ edist (a.η u) (a.η s)} := by
      rintro _ ⟨q, hq, rfl⟩
      change (⨅ (q : ℚ) (_ : |q| ≤ (n : ℚ)), edist (a.η q) (a.η s)) ≤ edist (a.η (q : ℝ)) (a.η s)
      exact iInf_le_of_le q (iInf_le_of_le hq le_rfl)
    have h := closure_minimal hsub hcl hs
    rw [mem_ofPred_eq, edist_self] at h
    exact le_antisymm h bot_le

/-- Polarity from rotation invariance and zero area. -/
theorem polarity_of_rotation_area (p : Seed) (hp : p.good)
    (hrot : ∀ α : ℝ, ∃ R : PlaneRay → PlaneRay, Measurable R ∧ p.rayLaw.map R = p.rayLaw ∧
      ∀ᵐ e ∂p.rayLaw, range (R e).η = (fun z : ℂ => cis α * z) '' range e.η)
    (harea : ∀ᵐ e ∂p.rayLaw, volume (range e.η) = 0)
    {y : ℂ} (hy : y ≠ 0) : ∀ᵐ e ∂p.rayLaw, y ∉ range e.η := by
  have hP := N24_5.planeLaw_rayLaw hp
  letI : IsProbabilityMeasure p.rayLaw := hP.1
  have hc : ∀ᵐ e ∂p.rayLaw, Continuous e.η :=
    hP.2.1.mono fun e he => N24_5.continuous_η_of_generated he.1
  set H : ℂ → ℝ≥0∞ := fun z => p.rayLaw {e | (e, z) ∈ hitSet} with hH
  have hmeas : ∀ z : ℂ, MeasurableSet {e : PlaneRay | (e, z) ∈ hitSet} := fun z =>
    measurable_prodMk_right measurableSet_hitSet
  have hHr : ∀ z : ℂ, H z = p.rayLaw {e | z ∈ range e.η} := fun z =>
    measure_congr (hc.mono fun e he => propext (mem_hitSet_iff he z))
  -- a measure preserving map sending `range e.η` to `c * range e.η` leaves `H` unchanged
  have hinv : ∀ (R : PlaneRay → PlaneRay) (c : ℂ), c ≠ 0 → Measurable R →
      p.rayLaw.map R = p.rayLaw →
      (∀ᵐ e ∂p.rayLaw, range (R e).η = (fun z : ℂ => c * z) '' range e.η) →
      ∀ z : ℂ, H (c * z) = H z := by
    intro R c hc0 hR hmap hrange z
    have h1 : H (c * z) = p.rayLaw (R ⁻¹' {e | (e, c * z) ∈ hitSet}) := by
      rw [← Measure.map_apply hR (hmeas _), hmap]
    have hcR : ∀ᵐ e ∂p.rayLaw, Continuous (R e).η := by
      have h := hc
      rw [← hmap] at h
      exact ae_of_ae_map hR.aemeasurable h
    rw [h1]
    refine measure_congr ?_
    filter_upwards [hc, hcR, hrange] with e he heR hr
    refine propext ?_
    change (R e, c * z) ∈ hitSet ↔ (e, z) ∈ hitSet
    rw [mem_hitSet_iff heR, mem_hitSet_iff he, hr]
    exact (mul_right_injective₀ hc0).mem_set_image
  have hprod : (p.rayLaw.prod volume) hitSet = 0 := by
    rw [Measure.prod_apply measurableSet_hitSet]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hc, harea] with e he ha
    have hs : Prod.mk e ⁻¹' hitSet = range e.η := by
      ext z
      exact mem_hitSet_iff he z
    simp [hs, ha]
  have hae : ∀ᵐ z : ℂ, H z = 0 := by
    rw [Measure.prod_apply_symm measurableSet_hitSet,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right measurableSet_hitSet)] at hprod
    exact hprod
  obtain ⟨z, hz, hz0⟩ : ∃ z : ℂ, H z = 0 ∧ z ≠ 0 := by
    have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by
      refine measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ)) |>.mono fun z hz => ?_
      simpa using hz
    exact (hae.and h0).exists
  have hyz : H y = H z := by
    obtain ⟨α, hα⟩ : ∃ α : ℝ, cis α = (y / z) / (‖y / z‖ : ℂ) := by
      have hn : ‖y / z‖ ≠ 0 := by simpa using And.intro hy hz0
      refine ⟨(y / z).arg, ?_⟩
      rw [eq_div_iff (by exact_mod_cast hn), mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I (y / z)
    set r : ℝ := ‖y / z‖ with hr
    have hr0 : 0 < r := by
      rw [hr, norm_pos_iff]
      exact div_ne_zero hy hz0
    have hyz' : y = (Real.exp (-(-Real.log r)) : ℂ) * (cis α * z) := by
      rw [neg_neg, Real.exp_log hr0, hα]
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      field_simp
    obtain ⟨R, hR, hmap, hrange⟩ := hrot α
    have hcis : cis α ≠ 0 := by
      rw [hα]
      exact div_ne_zero (div_ne_zero hy hz0) (by exact_mod_cast hr0.ne')
    have hview : Measurable (fun a : PlaneRay => a.viewedAt (-Real.log r)) :=
      N24_5.measurable_viewedAt _
    have hscale : ∀ z : ℂ, H ((Real.exp (-(-Real.log r)) : ℂ) * z) = H z :=
      hinv _ _ (by exact_mod_cast (Real.exp_pos _).ne') hview (hP.2.2 _).1
        (ae_of_all _ fun e => by
          ext w
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨e.η (s + -Real.log r), mem_range_self _, rfl⟩
          · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
            exact ⟨s - -Real.log r, by simp [PlaneRay.viewedAt]⟩)
    rw [hyz', hscale, hinv R (cis α) hcis hR hmap hrange]
  have h0 : p.rayLaw {e | y ∈ range e.η} = 0 := by rw [← hHr, hyz, hz]
  exact measure_eq_zero_iff_ae_notMem.1 h0

end IGBlueprint.Lib.N28_4
