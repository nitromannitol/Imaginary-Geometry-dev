import IGBlueprint.Lib.N4_1AmbientClockPairing
import IGBlueprint.Lib.N2_2Act5
import IGBlueprint.Lib.N4_1AmbientRealClock

/-! The reciprocal-speed elementary mixed bracket coefficient is
measurable and square integrable under the localized clock bounds. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Avg

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ambient_clock_cut_data
    {a r : Ω → ℝ → ℝ} {d : Ω → ℝ → ℝ} {σ η : Ω → ℝ≥0}
    (hη : Measurable η) {U : ℝ≥0} (hηU : ∀ ω, η ω ≤ U)
    (ha : ∀ ω, StrictMono (a ω)) (ha0 : ∀ ω, a ω 0 = 0)
    (hac : ∀ ω, ContinuousOn (a ω) (Icc 0 (σ ω:ℝ)))
    (had : ∀ ω x, x ∈ Ioo 0 (σ ω:ℝ) → HasDerivAt (a ω) (d ω x^2) x)
    (hdc : ∀ ω, ContinuousOn (d ω) (Icc 0 (σ ω:ℝ)))
    {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ ω x, x ∈ Icc 0 (σ ω:ℝ) → ε ≤ d ω x)
    (hinv : ∀ ω, Function.LeftInverse (r ω) (a ω))
    (hr : ∀ ω, Function.RightInverse (r ω) (a ω))
    (hηa : ∀ ω, (η ω:ℝ) = a ω (σ ω))
    (ham : ∀ t : ℝ≥0, Measurable fun ω => a ω (min (t:ℝ) (σ ω)))
    (hrm : Measurable (fun p : Ω × ℝ => r p.1 p.2))
    (hdm : Measurable (fun p : Ω × ℝ => d p.1 p.2))
    {p q : Ω → ℝ → ℝ} (hq : ∀ ω, MemLp (q ω) 2 (volume.restrict (Ioi 0)))
    (hqread : ∀ ω u, q ω u = p ω (a ω u)*d ω u)
    {s t : ℝ≥0} (hst : s ≤ t)
    {c : Ω → ℝ} (hc : Measurable c) {C : ℝ} (hC : 0 ≤ C) (hcC : ∀ ω, |c ω| ≤ C) :
    ∃ θ : Ω → ℝ → ℝ,
      (∀ (v : ℝ≥0) ω,
        c ω*((∫ u in (0:ℝ)..min (min (r ω v) (t:ℝ)) (σ ω:ℝ),d ω u) -
          (∫ u in (0:ℝ)..min (min (r ω v) (s:ℝ)) (σ ω:ℝ),d ω u)) =
          driftT θ (fun ω => (η ω:ℝ≥0∞)) v ω) ∧
      (∀ ω b, IntegrableOn (θ ω) (Ioc 0 b)) ∧
      (∀ v, Integrable (driftT θ (fun ω => (η ω:ℝ≥0∞)) v) P) ∧
      (∀ ω, MemLp (θ ω) 2 (volume.restrict (below (fun ω => (η ω:ℝ≥0∞)) ω ∩ Ioi 0))) ∧
      (∃ L : ℝ, ∀ ω, ∫ u in below (fun ω => (η ω:ℝ≥0∞)) ω ∩ Ioi 0, θ ω u^2 ≤ L) ∧
      (∀ ω, (∫ u in below (fun ω => (η ω:ℝ≥0∞)) ω ∩ Ioi 0,p ω u*θ ω u) =
        c ω*(driftT q (fun ω => (σ ω:ℝ≥0∞)) t ω-driftT q (fun ω => (σ ω:ℝ≥0∞)) s ω)) := by
  let S (ω : Ω) := Ioc (a ω (min (s:ℝ) (σ ω))) (a ω (min (t:ℝ) (σ ω)))
  let θ (ω : Ω) (u : ℝ) := (S ω).indicator (fun u => c ω / d ω (r ω u)) u
  have hθm : Measurable fun z : Ω × ℝ => θ z.1 z.2 := by
    have hm : MeasurableSet {z : Ω × ℝ | z.2 ∈ S z.1} :=
      (measurableSet_lt ((ham s).comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd ((ham t).comp measurable_fst))
    exact (hc.comp measurable_fst).div (hdm.comp (measurable_fst.prodMk hrm)) |>.indicator hm
  have hθb (ω : Ω) (u : ℝ) : |θ ω u| ≤ C/ε := by
    by_cases hu : u ∈ S ω
    · have hu' : r ω u ∈ Icc 0 (σ ω:ℝ) := by
        constructor
        · apply (ha ω).le_iff_le.1
          rw [ha0,hr ω]
          have hs0 := (ha ω).monotone (le_min s.coe_nonneg (σ ω).coe_nonneg)
          rw [ha0] at hs0
          exact hs0.trans hu.1.le
        · apply (ha ω).le_iff_le.1
          rw [hr ω]
          exact hu.2.trans ((ha ω).monotone (min_le_right _ _))
      have hpos := hε.trans_le (hd ω _ hu')
      rw [show θ ω u = c ω/d ω (r ω u) from indicator_of_mem hu _,abs_div,abs_of_pos hpos]
      exact (div_le_div_of_nonneg_right (hcC ω) hpos.le).trans (div_le_div_of_nonneg_left hC hε (hd ω _ hu'))
    · rw [show θ ω u = 0 from indicator_of_notMem hu _,abs_zero]
      exact div_nonneg hC hε.le
  have hθω (ω : Ω) : Measurable (θ ω) := hθm.comp (measurable_const.prodMk measurable_id)
  have hbelow (ω : Ω) : below (fun ω => (η ω:ℝ≥0∞)) ω ∩ Ioi 0 = Ioo 0 (η ω:ℝ) := by
    ext u
    simp only [below,mem_setOf_eq,mem_inter_iff,mem_Ioi,mem_Ioo]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h2,(ENNReal.ofReal_lt_iff_lt_toReal h2.le ENNReal.coe_ne_top).1 h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ENNReal.coe_ne_top).2 h2,h1⟩
  have hθLp (ω : Ω) : MemLp (θ ω) 2 (volume.restrict (below (fun ω => (η ω:ℝ≥0∞)) ω ∩ Ioi 0)) := by
    rw [hbelow]
    exact memLp_two_of_abs_le (hθω ω) measure_Ioo_lt_top.ne (hθb ω)
  have hθenergy (ω : Ω) : ∫ u in below (fun ω => (η ω:ℝ≥0∞)) ω ∩ Ioi 0, θ ω u^2 ≤ (C/ε)^2*(U:ℝ) := by
    have hi := (hθLp ω).integrable_sq
    rw [hbelow] at hi ⊢
    calc
      (∫ u in Ioo 0 (η ω:ℝ),θ ω u^2) ≤ ∫ u in Ioo 0 (η ω:ℝ),(C/ε)^2 := by
        refine setIntegral_mono hi (integrableOn_const measure_Ioo_lt_top.ne) fun u => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hθb ω u) 2
      _ = (C/ε)^2*(η ω:ℝ) := by
        rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,sub_zero,max_eq_left (η ω).coe_nonneg,mul_comm]
      _ ≤ (C/ε)^2*(U:ℝ) := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hηU ω)) (sq_nonneg _)
  refine ⟨θ,?_,fun ω b => integrableOn_of_abs_le (hθω ω) measure_Ioc_lt_top.ne (hθb ω),
    ?_,hθLp,⟨_,hθenergy⟩,?_⟩
  · intro v ω
    have h := ambient_clock_bracket_read hst (ha ω) (ha0 ω) (hac ω) (had ω) (hdc ω)
      (fun x hx => hε.trans_le (hd ω x hx)) (hinv ω) (hr ω) v (c ω)
    unfold driftT
    rw [h]
    have he : Ioc 0 (v:ℝ) ∩ Iio (a ω (σ ω)) =
        Ioc 0 (v:ℝ) ∩ below (fun ω => (η ω:ℝ≥0∞)) ω := by
      ext u
      simp only [mem_inter_iff,mem_Ioc,mem_Iio,below,mem_setOf_eq]
      constructor
      · rintro ⟨hu,h⟩
        refine ⟨hu,(ENNReal.ofReal_lt_iff_lt_toReal hu.1.le ENNReal.coe_ne_top).2 ?_⟩
        simpa only [ENNReal.coe_toReal,hηa] using h
      · rintro ⟨hu,h⟩
        refine ⟨hu,?_⟩
        simpa only [ENNReal.coe_toReal,hηa] using (ENNReal.ofReal_lt_iff_lt_toReal hu.1.le ENNReal.coe_ne_top).1 h
    rw [he]
  · intro v
    have htm : MeasurableSet {z : Ω × ℝ | z.2 ∈ Ioc 0 (v:ℝ) ∩ below (fun ω => (η ω:ℝ≥0∞)) z.1} :=
      (measurableSet_Ioc.preimage measurable_snd).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
          (measurable_coe_nnreal_ennreal.comp (hη.comp measurable_fst)))
    have hm : Measurable (driftT θ (fun ω => (η ω:ℝ≥0∞)) v) := by
      convert (hθm.indicator htm).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable using 1
      funext ω
      rw [driftT,← integral_indicator (measurableSet_Ioc.inter (measurableSet_below _ _))]
      rfl
    refine Integrable.of_bound hm.aestronglyMeasurable ((C/ε)*(v:ℝ)) (ae_of_all _ fun ω => ?_)
    have hint : IntegrableOn (θ ω) (Ioc 0 (v:ℝ)) :=
      integrableOn_of_abs_le (hθω ω) measure_Ioc_lt_top.ne (hθb ω)
    rw [driftT,Real.norm_eq_abs]
    refine (show |∫ u in Ioc 0 (v:ℝ) ∩ below (fun ω => (η ω:ℝ≥0∞)) ω, θ ω u| ≤
      ∫ u in Ioc 0 (v:ℝ) ∩ below (fun ω => (η ω:ℝ≥0∞)) ω, |θ ω u| from by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict _) (θ ω)).trans ?_
    refine (setIntegral_mono_set hint.abs (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ inter_subset_left)).trans ?_
    refine (setIntegral_mono hint.abs (integrableOn_const measure_Ioc_lt_top.ne) (fun u => hθb ω u)).trans ?_
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left v.coe_nonneg,mul_comm]
  · intro ω
    rw [hbelow,hηa]
    have hi : IntervalIntegrable (fun u => p ω (a ω u)*d ω u) volume 0 (σ ω) := by
      simpa only [← hqread] using intervalIntegrable_of_memLp (hq ω) le_rfl (σ ω).coe_nonneg
    rw [ambient_clock_pairing_read hst (ha ω) (ha0 ω) (hac ω) (had ω)
      (fun x hx => hε.trans_le (hd ω x hx)) (hinv ω) (hr ω) (p ω) (c ω) hi,
      ambient_driftT_finite,ambient_driftT_finite]
    simp only [hqread,NNReal.coe_min]

end IGBlueprint.Lib.N4_1
