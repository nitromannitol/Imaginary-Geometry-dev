import IGBlueprint.Lib.N22_1FinLiftDir

/-!
# Node 22.1, uniqueness: the lifted law determines the exit law
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

/-- the fields with bounded pairing with the unit test -/
def flvl (R : ℕ) : Set (Fld ⊤) := {x | |x unitT| ≤ R}

theorem measurableSet_flvl (R : ℕ) : MeasurableSet (flvl R) :=
  measurableSet_le (measurable_distOn_apply unitT).norm measurable_const

theorem flat_flvl (R : ℕ) : flat (flvl R) < ⊤ := by
  have hi : Measurable ((flvl R).indicator (1 : Fld ⊤ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_flvl R)
  rw [← lintegral_indicator_one (measurableSet_flvl R), lintegral_flat hi]
  have h1 : ∀ x : Fld ⊤, ∫⁻ c : ℝ, (flvl R).indicator (1 : Fld ⊤ → ℝ≥0∞) (shift x c) =
      ENNReal.ofReal (2 * R) := fun x => by
    have e : ∀ c : ℝ, (flvl R).indicator (1 : Fld ⊤ → ℝ≥0∞) (shift x c) =
        (Icc (-(R : ℝ) - x unitT) (R - x unitT)).indicator (1 : ℝ → ℝ≥0∞) c := fun c => by
      have h2 : shift x c ∈ flvl R ↔ c ∈ Icc (-(R : ℝ) - x unitT) (R - x unitT) := by
        show |shift x c unitT| ≤ R ↔ _
        rw [N21_2.shift_apply, mass_unitT, mul_one, abs_le, mem_Icc]
        constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
      by_cases h : shift x c ∈ flvl R
      · rw [indicator_of_mem h, indicator_of_mem (h2.1 h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (h2.2 h')]
    simp only [e]
    rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    congr 1; ring
  simp only [h1, lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

section Eq

variable {J J' : Measure (ExitPair U)} [IsProbabilityMeasure J] [IsProbabilityMeasure J']

theorem norm_bk_le {v : RayPath → ℂ} (hb : ∀ s, ‖v s‖ ≤ 1) (y : Fld O) : ‖bk J O v y‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hb)).trans ?_
  simp

theorem weight_flvl {v : RayPath → ℂ} (hv : Measurable v) (hb : ∀ s, ‖v s‖ ≤ 1) {G : Fld ⊤ → ℂ}
    (hG : Measurable G) (hGi : Integrable G flat) :
    ∫ y, G y.2 * v y.1 ∂flatLift J O = ∫ x, G x * bk J O v (restrictField O x) ∂flat := by
  have hm : Measurable fun y : RayPath × Fld ⊤ => G y.2 * v y.1 :=
    (hG.comp measurable_snd).mul (hv.comp measurable_fst)
  have h1 : Integrable (fun y : RayPath × Fld ⊤ => G y.2) (flatLift J O) := by
    rw [← lift_snd (O := O) J] at hGi
    exact hGi.comp_measurable measurable_snd
  have hi : Integrable (fun y : RayPath × Fld ⊤ => G y.2 * v y.1) (flatLift J O) :=
    h1.mul_bdd (c := 1) (hv.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun y => hb _)
  rw [integral_flatLift hm hi]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_const_mul (G x) v)

/-- Equal lifted laws have equal conditional means. -/
theorem bk_eq (h : flatLift J O = flatLift J' O) {v : RayPath → ℂ} (hv : Measurable v)
    (hb : ∀ s, ‖v s‖ ≤ 1) :
    ∀ᵐ x ∂flat, bk J O v (restrictField O x) = bk J' O v (restrictField O x) := by
  let f : Fld ⊤ → ℂ := fun x => bk J O v (restrictField O x) - bk J' O v (restrictField O x)
  have hf : Measurable f := ((measurable_bk hv).comp mres).sub ((measurable_bk hv).comp mres)
  have hfb : ∀ x, ‖f x‖ ≤ 2 := fun x => (norm_sub_le _ _).trans (by
    linarith [norm_bk_le (J := J) (O := O) hb (restrictField O x),
      norm_bk_le (J := J') (O := O) hb (restrictField O x)])
  have key : ∀ R : ℕ, ∀ᵐ x ∂flat, x ∈ flvl R → f x = 0 := fun R => by
    have hfin : IsFiniteMeasure (flat.restrict (flvl R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact flat_flvl R⟩
    let G : Fld ⊤ → ℂ := (flvl R).indicator fun x => starRingEnd ℂ (f x)
    have hGm : Measurable G :=
      (Complex.continuous_conj.measurable.comp hf).indicator (measurableSet_flvl R)
    have hGi : Integrable G flat := by
      rw [integrable_indicator_iff (measurableSet_flvl R)]
      exact Integrable.of_bound (Complex.continuous_conj.measurable.comp hf).aestronglyMeasurable 2
        (Eventually.of_forall fun x => by rw [RCLike.norm_conj]; exact hfb x)
    have h1 := weight_flvl (J := J) (O := O) hv hb hGm hGi
    rw [h, weight_flvl (J := J') (O := O) hv hb hGm hGi] at h1
    have hbi : ∀ (K : Measure (ExitPair U)) [IsProbabilityMeasure K],
        Integrable (fun x => G x * bk K O v (restrictField O x)) flat := fun K _ =>
      hGi.mul_bdd (c := 1) ((measurable_bk hv).comp mres).aestronglyMeasurable
        (Eventually.of_forall fun x => norm_bk_le hb _)
    have h2 : ∫ x, G x * f x ∂flat = 0 := by
      have : ∀ x, G x * f x = G x * bk J O v (restrictField O x) -
          G x * bk J' O v (restrictField O x) := fun x => mul_sub _ _ _
      simp only [this]
      rw [integral_sub (hbi J) (hbi J'), h1, sub_self]
    have e : ∀ x, G x * f x = (((flvl R).indicator (fun x => ‖f x‖ ^ 2) x : ℝ) : ℂ) := fun x => by
      by_cases hx : x ∈ flvl R
      · show (flvl R).indicator _ x * _ = _
        rw [indicator_of_mem hx, indicator_of_mem hx, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      · show (flvl R).indicator _ x * _ = _
        rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, Complex.ofReal_zero]
    simp only [e] at h2
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero,
      integral_indicator (measurableSet_flvl R)] at h2
    have h3 := (integral_eq_zero_iff_of_nonneg (μ := flat.restrict (flvl R))
      (f := fun x => ‖f x‖ ^ 2) (fun x => sq_nonneg _)
      (Integrable.of_bound (hf.norm.pow_const 2).aestronglyMeasurable 4
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have := hfb x; have := norm_nonneg (f x); nlinarith))).1 h2
    refine (ae_restrict_iff' (measurableSet_flvl R)).1 (h3.mono fun x hx => ?_)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
  filter_upwards [ae_all_iff.2 key] with x hx
  obtain ⟨R, hR⟩ := exists_nat_ge |x unitT|
  exact sub_eq_zero.1 (hx R hR)

/-- **The lifted law determines the exit law.** -/
theorem exit_eq_of_lift (hp : p.good) (hU : properData U m) (hV : exitWindow V U)
    (hO : exitWindow O U) (hVO : insideCompactly V O) (hJ : ExitPrescription p m V J)
    (hJ' : ExitPrescription p m V J') (h : flatLift J O = flatLift J' O) : J = J' := by
  have hOU : O ≤ U := fun z hz => hO.2.2.2 (subset_closure hz)
  have hrU : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hOU
  have key : ∀ (v : PlaneRay → ℂ) (g : Fld U → ℂ), Measurable v → (∀ e, ‖v e‖ ≤ 1) → Measurable g →
      (∀ h, ‖g h‖ ≤ 1) → ∫ x, g x.2 * v x.1 ∂J = ∫ x, g x.2 * v x.1 ∂J' := fun v g hv hvb hg hgb => by
    have hvm : Measurable fun s : RayPath => v (rayDecode s) := hv.comp measurable_rayDecode
    have h1 : ∀ (K : Measure (ExitPair U)) [IsProbabilityMeasure K], ExitPrescription p m V K →
        ∫ x, g x.2 * v x.1 ∂K =
          ∫ f, g f * bk K O (fun s => v (rayDecode s)) (restrictField O f) ∂gffLaw U m :=
      fun K _ hK => by
        rw [N22_1Kern.cond_ray hp hU hV hO hVO hK hv hvb hg hgb, ← gff_map_eq hU hK.1,
          integral_map (f := fun f : Fld U =>
              g f * bk K O (fun s => v (rayDecode s)) (restrictField O f)) measurable_snd.aemeasurable
            (hg.mul ((measurable_bk hvm).comp hrU)).aestronglyMeasurable]
        rfl
    rw [h1 J hJ, h1 J' hJ']
    have h2 := bk_eq h hvm fun s => hvb _
    have hs : MeasurableSet {f : Fld O | bk J O (fun s => v (rayDecode s)) f =
        bk J' O (fun s => v (rayDecode s)) f} :=
      measurableSet_eq_fun (measurable_bk hvm) (measurable_bk hvm)
    have h3 := (flat_equiv hU hO.2.2 hO.1).2.ae_le ((ae_map_iff mres.aemeasurable hs).2 h2)
    refine integral_congr_ae ?_
    filter_upwards [ae_of_ae_map hrU.aemeasurable h3] with f hf
    rw [show bk J O (fun s => v (rayDecode s)) (restrictField O f) = _ from hf]
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have h1 := key (A.indicator 1) (B.indicator 1) (measurable_one.indicator hA)
    (fun e => (norm_indicator_le_norm_self _ _).trans (by simp)) (measurable_one.indicator hB)
    (fun e => (norm_indicator_le_norm_self _ _).trans (by simp))
  have e : ∀ x : ExitPair U, B.indicator (1 : Fld U → ℂ) x.2 * A.indicator (1 : PlaneRay → ℂ) x.1 =
      (A ×ˢ B).indicator (1 : ExitPair U → ℂ) x := fun x => by
    by_cases h1 : x.1 ∈ A <;> by_cases h2 : x.2 ∈ B <;> simp [indicator, h1, h2]
  simp only [e] at h1
  have h2 : ∀ (K : Measure (ExitPair U)) [IsProbabilityMeasure K],
      ∫ x, (A ×ˢ B).indicator (1 : ExitPair U → ℂ) x ∂K = ((K.real (A ×ˢ B) : ℝ) : ℂ) :=
    fun K _ => by
      rw [integral_indicator (hA.prod hB)]
      simp
  rw [h2 J, h2 J'] at h1
  exact (measureReal_eq_measureReal_iff).1 (Complex.ofReal_injective h1)

end Eq

end IGBlueprint.Lib.N22_1Fin
