import MoT.S03A1BC
import MoT.S03A1BA

/-!
# A1b, part D: the comparison in mean
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal

namespace MoT.S03A1B

variable {Ω I X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Measure Ω} {Y : I → Ω → ℝ} {a b c : X → I} {K : Set X} {β L C₀ : ℝ} {q : X → X → ℝ}

/-- The difference of the two exponentials, truncated, times a bounded weight. -/
def G (Y : I → Ω → ℝ) (P : Measure Ω) (a b c : X → I) (A : ℝ) (f : X → ℝ) (t : X) (ω : Ω) : ℝ :=
  f t * ((wick Y P (a t) ω - wick Y P (b t) ω) * cut A (Y (c t) ω))

/-- The part removed by the truncation. -/
def R (Y : I → Ω → ℝ) (P : Measure Ω) (a b c : X → I) (A : ℝ) (f : X → ℝ) (t : X) (ω : Ω) : ℝ :=
  f t * ((wick Y P (a t) ω - wick Y P (b t) ω) * (1 - cut A (Y (c t) ω)))

theorem Fam.mwa (H : Fam Y P a b c K β L C₀ q) : Measurable fun p : Ω × X => wick Y P (a p.2) p.1 :=
  ((H.ma.comp measurable_swap).sub ((H.va.comp measurable_snd).div_const 2)).exp

theorem Fam.mwb (H : Fam Y P a b c K β L C₀ q) : Measurable fun p : Ω × X => wick Y P (b p.2) p.1 :=
  ((H.mb.comp measurable_swap).sub ((H.vb.comp measurable_snd).div_const 2)).exp

theorem Fam.mcut (H : Fam Y P a b c K β L C₀ q) (A : ℝ) : Measurable fun p : Ω × X => cut A (Y (c p.2) p.1) :=
  (continuous_cut A).measurable.comp (H.mc.comp measurable_swap)

theorem Fam.mG (H : Fam Y P a b c K β L C₀ q) (A : ℝ) {f : X → ℝ} (hf : Measurable f) :
    Measurable fun p : Ω × X => G Y P a b c A f p.2 p.1 :=
  (hf.comp measurable_snd).mul ((H.mwa.sub H.mwb).mul (H.mcut A))

theorem Fam.mR (H : Fam Y P a b c K β L C₀ q) (A : ℝ) {f : X → ℝ} (hf : Measurable f) :
    Measurable fun p : Ω × X => R Y P a b c A f p.2 p.1 :=
  (hf.comp measurable_snd).mul ((H.mwa.sub H.mwb).mul (measurable_const.sub (H.mcut A)))

variable {ν : Measure X} [SFinite ν]

theorem int_wick (H : Fam Y P a b c K β L C₀ q) (hν : ν K < ⊤) {e : X → I}
    (he : Measurable fun p : Ω × X => wick Y P (e p.2) p.1) :
    Integrable (fun p : Ω × X => wick Y P (e p.2) p.1) (P.prod (ν.restrict K)) := by
  have := H.gauss.isProbabilityMeasure
  have : IsFiniteMeasure (ν.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine (integrable_prod_iff' he.aestronglyMeasurable).2 ⟨ae_of_all _ fun t => (integral_wick H.gauss H.meas H.cent (e t)).1, ?_⟩
  have h : ∀ t, ∫ ω, ‖wick Y P (e t) ω‖ ∂P = 1 := fun t => by
    rw [← (integral_wick H.gauss H.meas H.cent (e t)).2]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Real.norm_eq_abs, abs_of_pos (wick_pos (Y := Y) (P := P) (e t) ω)])
  simp only [h]
  exact integrable_const _

theorem G_le {A : ℝ} {f : X → ℝ} (hf : ∀ t, |f t| ≤ 1) (t : X) (ω : Ω) :
    ‖G Y P a b c A f t ω‖ ≤ wick Y P (a t) ω + wick Y P (b t) ω := by
  have h1 := (wick_pos (Y := Y) (P := P) (a t) ω).le
  have h2 := (wick_pos (Y := Y) (P := P) (b t) ω).le
  unfold G
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _)]
  refine (mul_le_of_le_one_left (by have := cut_nonneg A (Y (c t) ω); positivity) (hf t)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (cut_le_one _ _)).trans ?_)
  rw [abs_le]; constructor <;> linarith

theorem R_le {A : ℝ} {f : X → ℝ} (hf : ∀ t, |f t| ≤ 1) (t : X) (ω : Ω) :
    ‖R Y P a b c A f t ω‖ ≤ wick Y P (a t) ω * (1 - cut A (Y (c t) ω)) + wick Y P (b t) ω * (1 - cut A (Y (c t) ω)) := by
  have h1 := (wick_pos (Y := Y) (P := P) (a t) ω).le
  have h2 := (wick_pos (Y := Y) (P := P) (b t) ω).le
  have h3 : 0 ≤ 1 - cut A (Y (c t) ω) := sub_nonneg.2 (cut_le_one _ _)
  unfold R
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3, ← add_mul]
  refine (mul_le_of_le_one_left (by positivity) (hf t)).trans (mul_le_mul_of_nonneg_right ?_ h3)
  rw [abs_le]; constructor <;> linarith

/-- The second moment of the truncated part. -/
theorem second (H : Fam Y P a b c K β L C₀ q) (hK : MeasurableSet K) (hν : ν K < ⊤) (hat : ∀ t, ν {t} = 0)
    (hdg : MeasurableSet {p : X × X | p.1 = p.2}) {f : X → ℝ} (hf : Measurable f) (hf1 : ∀ t, |f t| ≤ 1) (hβ : 0 < β) {A : ℝ}
    {F : X × X → ℝ≥0∞}
    (hS : ∀ t ∈ K, ∀ u ∈ K, t ≠ u → ENNReal.ofReal |S Y P a b c A t u| ≤ F (t, u)) :
    Integrable (fun ω => (∫ t in K, G Y P a b c A f t ω ∂ν) ^ 2) P ∧
      ENNReal.ofReal (∫ ω, (∫ t in K, G Y P a b c A f t ω ∂ν) ^ 2 ∂P) ≤ ∫⁻ p, F p ∂((ν.restrict K).prod (ν.restrict K)) := by
  have hP := H.gauss.isProbabilityMeasure
  set μ := ν.restrict K with hμ
  have hfin : IsFiniteMeasure μ := ⟨by rwa [hμ, Measure.restrict_apply_univ]⟩
  set g := G Y P a b c A f with hg
  have hgm : Measurable fun p : Ω × X => g p.2 p.1 := H.mG A hf
  have hm2 : Measurable fun p : Ω × (X × X) => g p.2.1 p.1 * g p.2.2 p.1 :=
    (hgm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hgm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hsq : ∀ ω, (∫ t, g t ω ∂μ) ^ 2 = ∫ p : X × X, g p.1 ω * g p.2 ω ∂(μ.prod μ) := fun ω => by
    rw [integral_prod_mul (fun t => g t ω) fun t => g t ω, sq]
  have hKae : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 := by
    have hk : ∀ᵐ t ∂μ, t ∈ K := ae_restrict_mem hK
    have h1 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ K := Measure.quasiMeasurePreserving_fst.ae hk
    have h2 : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ K := Measure.quasiMeasurePreserving_snd.ae hk
    have h3 : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
      have h0 : (μ.prod μ) {p : X × X | p.1 = p.2} = 0 := by
        refine (Measure.measure_prod_null hdg).2 (ae_of_all _ fun t => ?_)
        refine measure_mono_null (t := {t}) (fun u hu => ?_) (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (hat t))
        exact (show t = u from hu).symm
      exact measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [h1, h2, h3] with p a1 a2 a3 using ⟨a1, a2, a3⟩
  set N := 4 * Real.exp (β * L + C₀) with hN
  have hwb : ∀ t ∈ K, ∀ u ∈ K, t ≠ u → ∀ i ∈ ({a t, b t} : Set I), ∀ j ∈ ({a u, b u} : Set I),
      ∫ ω, wick Y P i ω * wick Y P j ω ∂P ≤ Real.exp (β * L + C₀) := by
    intro t ht u hu htu i hi j hj
    rw [integral_wick_mul H.gauss H.meas H.cent]
    have hi' : i ∈ ({a t, b t, c t} : Set I) := by rcases hi with h | h <;> simp_all
    have hj' : j ∈ ({a u, b u, c u} : Set I) := by rcases hj with h | h <;> simp_all
    have := (abs_le.1 (H.off t ht u hu htu i hi' j hj')).2
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (H.qL t u) hβ.le
    linarith
  have hiw := integrable_wick_mul H.gauss H.meas H.cent
  have hin : ∀ t u, Integrable (fun ω => g t ω * g u ω) P := fun t u => by
    have hgt : ∀ t, Measurable (g t) := fun t => hgm.comp (measurable_id.prodMk measurable_const)
    refine ((((hiw (a t) (a u)).add (hiw (a t) (b u))).add (hiw (b t) (a u))).add (hiw (b t) (b u))).mono'
      ((hgt t).mul (hgt u)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [norm_mul]
    refine (mul_le_mul (G_le hf1 t ω) (G_le hf1 u ω) (norm_nonneg _) (add_nonneg (wick_pos _ _).le (wick_pos _ _).le)).trans
      (le_of_eq ?_)
    simp only [Pi.add_apply]; ring
  have hbd : ∀ᵐ p ∂(μ.prod μ), ‖∫ ω, ‖g p.1 ω * g p.2 ω‖ ∂P‖ ≤ N := by
    filter_upwards [hKae] with p hp
    obtain ⟨t, u⟩ := p
    obtain ⟨ht, hu, htu⟩ := hp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hsum := (((hiw (a t) (a u)).add (hiw (a t) (b u))).add (hiw (b t) (a u))).add (hiw (b t) (b u))
    refine (integral_mono (hin t u).norm hsum fun ω => ?_).trans ?_
    · simp only [norm_mul]
      refine (mul_le_mul (G_le hf1 t ω) (G_le hf1 u ω) (norm_nonneg _) (add_nonneg (wick_pos _ _).le (wick_pos _ _).le)).trans
        (le_of_eq ?_)
      simp only [Pi.add_apply]; ring
    · have e1 := integral_add (((hiw (a t) (a u)).add (hiw (a t) (b u))).add (hiw (b t) (a u))) (hiw (b t) (b u))
      have e2 := integral_add ((hiw (a t) (a u)).add (hiw (a t) (b u))) (hiw (b t) (a u))
      have e3 := integral_add (hiw (a t) (a u)) (hiw (a t) (b u))
      have b1 := hwb t ht u hu htu (a t) (by simp) (a u) (by simp)
      have b2 := hwb t ht u hu htu (a t) (by simp) (b u) (by simp)
      have b3 := hwb t ht u hu htu (b t) (by simp) (a u) (by simp)
      have b4 := hwb t ht u hu htu (b t) (by simp) (b u) (by simp)
      simp only [Pi.add_apply] at e1 e2 e3 ⊢
      rw [e1, e2, e3, hN]; linarith
  have hi2 : Integrable (fun p : Ω × (X × X) => g p.2.1 p.1 * g p.2.2 p.1) (P.prod (μ.prod μ)) := by
    refine (integrable_prod_iff' hm2.aestronglyMeasurable).2 ⟨ae_of_all _ fun p => hin p.1 p.2, ?_⟩
    exact Integrable.of_bound (hm2.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable N hbd
  have hsw : ∫ ω, (∫ t, g t ω ∂μ) ^ 2 ∂P = ∫ p : X × X, f p.1 * f p.2 * S Y P a b c A p.1 p.2 ∂(μ.prod μ) := by
    simp only [hsq]
    rw [integral_integral_swap (f := fun ω (p : X × X) => g p.1 ω * g p.2 ω) hi2]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [S, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hg, G]; ring
  refine ⟨by simp only [hsq]; exact hi2.integral_prod_left, ?_⟩
  rw [hsw]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hKae] with p hp
  obtain ⟨ht, hu, htu⟩ := hp
  refine le_trans ?_ (hS p.1 ht p.2 hu htu)
  rw [Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hf1 _) (abs_nonneg _) (hf1 _))

/-- The part removed by the truncation is small in mean. -/
theorem rest (H : Fam Y P a b c K β L C₀ q) (hK : MeasurableSet K) {f : X → ℝ} (hf : Measurable f) (hf1 : ∀ t, |f t| ≤ 1)
    (hβ : 0 < β) {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ ω, ∫⁻ t in K, ‖R Y P a b c (β * (1 + κ) * L) f t ω‖ₑ ∂ν ∂P ≤
      ENNReal.ofReal (2 * Real.exp (κ * C₀ + κ ^ 2 * C₀) * Real.exp (-(κ ^ 2 * β / 2 * L))) * ν K := by
  have hP := H.gauss.isProbabilityMeasure
  set A := β * (1 + κ) * L with hA
  have hm : Measurable fun p : Ω × X => ‖R Y P a b c A f p.2 p.1‖ₑ := (H.mR A hf).enorm
  rw [lintegral_lintegral_swap (f := fun ω t => ‖R Y P a b c A f t ω‖ₑ) hm.aemeasurable]
  refine (setLIntegral_mono measurable_const (g := fun _ => ENNReal.ofReal (2 * Real.exp (κ * C₀ + κ ^ 2 * C₀) *
    Real.exp (-(κ ^ 2 * β / 2 * L)))) fun t ht => ?_).trans (by rw [setLIntegral_const])
  have hC := H.C0
  have key : ∀ i ∈ ({a t, b t} : Set I), ∫ ω, wick Y P i ω * (1 - cut A (Y (c t) ω)) ∂P ≤
      Real.exp (κ * C₀ + κ ^ 2 * C₀) * Real.exp (-(κ ^ 2 * β / 2 * L)) := by
    intro i hi
    have hi' : i ∈ ({a t, b t, c t} : Set I) := by rcases hi with h | h <;> simp_all
    refine (removed H.gauss H.meas H.cent A i (c t) hκ.le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have k1 := mul_le_mul_of_nonneg_left (abs_le.1 (H.diag t ht (c t) (by simp) i hi')).2 hκ.le
    have k2 := mul_le_mul_of_nonneg_left (abs_le.1 (H.diag t ht (c t) (by simp) (c t) (by simp))).2 (sq_nonneg κ)
    have k3 : 0 ≤ κ ^ 2 * C₀ := by positivity
    rw [hA]; nlinarith
  have hint : ∀ i, Integrable (fun ω => wick Y P i ω * (1 - cut A (Y (c t) ω))) P := fun i =>
    (integral_wick H.gauss H.meas H.cent i).1.mul_bdd (c := 1)
      (measurable_const.sub ((continuous_cut A).measurable.comp (H.meas _))).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [cut_nonneg A (Y (c t) ω), cut_le_one A (Y (c t) ω)])
  calc ∫⁻ ω, ‖R Y P a b c A f t ω‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal (wick Y P (a t) ω * (1 - cut A (Y (c t) ω)) +
        wick Y P (b t) ω * (1 - cut A (Y (c t) ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (R_le hf1 t ω)
    _ = ENNReal.ofReal (∫ ω, (wick Y P (a t) ω * (1 - cut A (Y (c t) ω)) + wick Y P (b t) ω * (1 - cut A (Y (c t) ω))) ∂P) := by
        refine (ofReal_integral_eq_lintegral_ofReal ((hint _).add (hint _)) (ae_of_all _ fun ω => ?_)).symm
        have h3 : 0 ≤ 1 - cut A (Y (c t) ω) := sub_nonneg.2 (cut_le_one _ _)
        exact add_nonneg (mul_nonneg (wick_pos _ _).le h3) (mul_nonneg (wick_pos _ _).le h3)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := integral_add (hint (a t)) (hint (b t))
        have k1 := key (a t) (by simp)
        have k2 := key (b t) (by simp)
        rw [h, mul_assoc]; linarith

/-- **Comparison in mean.** `d ∈ [1,2]` the dimension, `β < 2 d`. Two regularizations at the scale `e^{-L}` have, up to a power of the
scale, the same normalized exponential. The constants do not depend on the process. -/
theorem compare {d : ℝ} (hβ : 0 < β) (hd : 1 ≤ d) (hd2 : d ≤ 2) (hbd : β < 2 * d) :
    ∃ η > 0, η < d ∧ ∃ r > 0, ∀ C₀ M : ℝ, 0 ≤ C₀ → 0 ≤ M → ∃ C, 0 ≤ C ∧ ∀ (Ω I X : Type) (_ : MeasurableSpace Ω)
      (_ : MeasurableSpace X) (P : Measure Ω) (Y : I → Ω → ℝ) (a b c : X → I) (K : Set X) (L : ℝ) (q : X → X → ℝ) (ν : Measure X)
      (_ : SFinite ν) (f : X → ℝ), Fam Y P a b c K β L C₀ q → MeasurableSet K → ν K ≤ ENNReal.ofReal M → (∀ t, ν {t} = 0) →
      MeasurableSet {p : X × X | p.1 = p.2} → Measurable f → (∀ t, |f t| ≤ 1) → Measurable (Function.uncurry q) →
      ∫⁻ t in K, ∫⁻ u in K, ENNReal.ofReal (Real.exp ((d - η) * q t u)) ∂ν ∂ν ≤ ENNReal.ofReal M →
      ∫⁻ ω, ‖∫ t in K, f t * (wick Y P (a t) ω - wick Y P (b t) ω) ∂ν‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * L))) := by
  obtain ⟨η, hη, hηd, κ, hκ, e, he, hexp⟩ := exponent hβ hd hd2 hbd
  set r := min (e / 2) (κ ^ 2 * β / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨η, hη, hηd, r, hr0, fun C₀ M hC hM => ?_⟩
  set D := 8 * C₀ * Real.exp (6 * C₀) with hD
  set E := 2 * Real.exp (κ * C₀ + κ ^ 2 * C₀) with hE
  have hD0 : 0 ≤ D := by positivity
  have hE0 : 0 ≤ E := by positivity
  refine ⟨1 / 2 + D * M / 2 + E * M, by positivity, ?_⟩
  intro Ω I X _ _ P Y a b c K L q ν _ f H hK hνM hat hdg hf hf1 hq hqM
  have hP := H.gauss.isProbabilityMeasure
  have hν : ν K < ⊤ := hνM.trans_lt ENNReal.ofReal_lt_top
  have hL := H.L0
  have hfin : IsFiniteMeasure (ν.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  set A := β * (1 + κ) * L with hA
  obtain ⟨s1, s2⟩ := second H hK hν hat hdg hf hf1 hβ (A := A)
    (F := fun p => ENNReal.ofReal (D * Real.exp (-(e * L))) * ENNReal.ofReal (Real.exp ((d - η) * q p.1 p.2))) (by
      intro t ht u hu htu
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((H.S_le hβ hκ ht hu htu).trans ?_)
      rw [mul_assoc D, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD0
      have := hexp L (q t u) hL (H.q0 t u) (H.qL t u)
      linarith)
  have hqm : Measurable fun p : X × X => ENNReal.ofReal (Real.exp ((d - η) * q p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (hq.const_mul _).exp
  rw [lintegral_const_mul _ hqm, lintegral_prod _ hqm.aemeasurable] at s2
  replace s2 := s2.trans (mul_le_mul_right hqM _)
  rw [← ENNReal.ofReal_mul (by positivity)] at s2
  set Z : Ω → ℝ := fun ω => ∫ t in K, G Y P a b c A f t ω ∂ν with hZ
  have hZ2 : ∫ ω, Z ω ^ 2 ∂P ≤ D * Real.exp (-(e * L)) * M := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 s2
  have hsum : Integrable (fun p : Ω × X => wick Y P (a p.2) p.1 + wick Y P (b p.2) p.1) (P.prod (ν.restrict K)) :=
    (int_wick H hν H.mwa).add (int_wick H hν H.mwb)
  have iG : Integrable (fun p : Ω × X => G Y P a b c A f p.2 p.1) (P.prod (ν.restrict K)) :=
    hsum.mono' (H.mG A hf).aestronglyMeasurable (ae_of_all _ fun p => G_le hf1 p.2 p.1)
  have iR : Integrable (fun p : Ω × X => R Y P a b c A f p.2 p.1) (P.prod (ν.restrict K)) := by
    refine hsum.mono' (H.mR A hf).aestronglyMeasurable (ae_of_all _ fun p => (R_le hf1 p.2 p.1).trans ?_)
    exact add_le_add (mul_le_of_le_one_right (wick_pos _ _).le (by linarith [cut_nonneg A (Y (c p.2) p.1)]))
      (mul_le_of_le_one_right (wick_pos _ _).le (by linarith [cut_nonneg A (Y (c p.2) p.1)]))
  set δ := Real.exp (-(e / 2 * L)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ2 : Real.exp (-(e * L)) = δ * δ := by rw [hδ, ← Real.exp_add]; congr 1; ring
  have hpt : ∀ᵐ ω ∂P, ‖∫ t in K, f t * (wick Y P (a t) ω - wick Y P (b t) ω) ∂ν‖ₑ ≤
      ENNReal.ofReal (δ / 2 + Z ω ^ 2 / (2 * δ)) + ∫⁻ t in K, ‖R Y P a b c A f t ω‖ₑ ∂ν := by
    filter_upwards [iG.prod_right_ae, iR.prod_right_ae] with ω h1 h2
    have e1 : ∫ t in K, f t * (wick Y P (a t) ω - wick Y P (b t) ω) ∂ν = Z ω + ∫ t in K, R Y P a b c A f t ω ∂ν := by
      rw [hZ, ← integral_add h1 h2]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [G, R]; ring
    rw [e1]
    refine (enorm_add_le _ _).trans (add_le_add ?_ (enorm_integral_le_lintegral_enorm _))
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : δ / 2 + Z ω ^ 2 / (2 * δ) - |Z ω| = (|Z ω| - δ) ^ 2 / (2 * δ) := by
      rw [← sq_abs]; field_simp; ring
    have h4 : 0 ≤ (|Z ω| - δ) ^ 2 / (2 * δ) := by positivity
    linarith
  have hiZ : Integrable (fun ω => δ / 2 + Z ω ^ 2 / (2 * δ)) P := (integrable_const _).add (s1.div_const _)
  have hr1 : δ ≤ Real.exp (-(r * L)) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_left (e / 2) (κ ^ 2 * β / 2)) hL.le; linarith)
  have hr2 : Real.exp (-(κ ^ 2 * β / 2 * L)) ≤ Real.exp (-(r * L)) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_right (e / 2) (κ ^ 2 * β / 2)) hL.le; linarith)
  have p1 : ∫ ω, (δ / 2 + Z ω ^ 2 / (2 * δ)) ∂P ≤ (1 / 2 + D * M / 2) * Real.exp (-(r * L)) := by
    have h := integral_add (integrable_const (μ := P) (δ / 2)) (s1.div_const (2 * δ))
    rw [h, integral_const, probReal_univ, one_smul, integral_div]
    have h5 : (∫ ω, Z ω ^ 2 ∂P) / (2 * δ) ≤ D * M / 2 * δ := by
      rw [div_le_iff₀ (by positivity)]
      refine hZ2.trans (le_of_eq ?_)
      rw [hδ2]; ring
    have h6 : 0 ≤ 1 / 2 + D * M / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hr1 h6
    linarith
  calc ∫⁻ ω, ‖∫ t in K, f t * (wick Y P (a t) ω - wick Y P (b t) ω) ∂ν‖ₑ ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (δ / 2 + Z ω ^ 2 / (2 * δ)) + ∫⁻ t in K, ‖R Y P a b c A f t ω‖ₑ ∂ν) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (∫ ω, (δ / 2 + Z ω ^ 2 / (2 * δ)) ∂P) + ∫⁻ ω, ∫⁻ t in K, ‖R Y P a b c A f t ω‖ₑ ∂ν ∂P := by
        rw [lintegral_add_left' hiZ.aemeasurable.ennreal_ofReal, ofReal_integral_eq_lintegral_ofReal hiZ
          (ae_of_all _ fun ω => by positivity)]
    _ ≤ ENNReal.ofReal ((1 / 2 + D * M / 2) * Real.exp (-(r * L))) + ENNReal.ofReal (E * Real.exp (-(r * L)) * M) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal p1) ((rest H hK hf hf1 hβ hκ).trans ?_)
        rw [ENNReal.ofReal_mul (q := M) (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr2 hE0)) hνM
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end MoT.S03A1B
