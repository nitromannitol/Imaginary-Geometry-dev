import IGBlueprint.S81EndsData
import Mathlib
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N19_2Geo
import InteractingSLE.Frozen.Spec.IsConformalRadius
import IGBlueprint.Lib.N80_1GreenUnique
import IGBlueprint.Lib.N80_1GreenDisk
import IGBlueprint.Lib.N80_1Hull

/-! The proof of `Energy`, in namespace PieceE (Asym80 uses Piece); the library sections before it
are imported. -/

set_option autoImplicit false
noncomputable section

section PieceCore
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ENNReal NNReal ComplexConjugate

namespace IGBlueprint.PieceE

/-! ### The Green kernel of the unit disk -/

noncomputable def gk (a b : ℂ) : ℝ := Real.log (‖1 - a * conj b‖ / ‖a - b‖)

/-- The kernel of the energy, the diagonal counted as infinite. -/
noncomputable def kk (a b : ℂ) : ℝ≥0∞ := if a = b then ⊤ else ENNReal.ofReal (gk a b)

noncomputable def pot (ν : Measure ℂ) (x : ℂ) : ℝ≥0∞ := ∫⁻ y, kk x y ∂ν

noncomputable def en (ν : Measure ℂ) : ℝ≥0∞ := ∫⁻ x, pot ν x ∂ν

lemma sq_diff (a b : ℂ) : ‖1 - a * conj b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

lemma sq_prod_pos {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  have h1 : ‖a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have h2 : ‖b‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hb two_ne_zero
  exact mul_pos (by linarith) (by linarith)

lemma lt_norm_one_sub {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < ‖1 - a * conj b‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have := sq_diff a b
  have := sq_prod_pos ha hb
  linarith

lemma one_sub_pos {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 0 < ‖1 - a * conj b‖ :=
  (norm_nonneg _).trans_lt (lt_norm_one_sub ha hb)

lemma gk_eq_sub {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b) :
    gk a b = Real.log ‖1 - a * conj b‖ - Real.log ‖a - b‖ :=
  Real.log_div (one_sub_pos ha hb).ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hab))

lemma norm_one_sub_comm (a b : ℂ) : ‖1 - a * conj b‖ = ‖1 - b * conj a‖ := by
  rw [← Complex.norm_conj (1 - a * conj b)]
  simp [mul_comm]

lemma gk_comm (a b : ℂ) : gk a b = gk b a := by
  unfold gk
  rw [norm_one_sub_comm a b, norm_sub_rev a b]

lemma kk_comm (a b : ℂ) : kk a b = kk b a := by
  unfold kk
  rw [gk_comm]
  simp only [eq_comm]

lemma gk_nonneg {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 0 ≤ gk a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [gk]
  have hd : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  exact Real.log_nonneg ((one_le_div hd).2 (lt_norm_one_sub ha hb).le)

lemma gk_le {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b) :
    gk a b ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / (2 * ‖a - b‖ ^ 2) := by
  have hd : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hn := one_sub_pos ha hb
  have h1 : 2 * gk a b = Real.log ((‖1 - a * conj b‖ / ‖a - b‖) ^ 2) := by
    rw [Real.log_pow]; rfl
  have h2 : (‖1 - a * conj b‖ / ‖a - b‖) ^ 2 = 1 + (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖a - b‖ ^ 2 := by
    rw [← sq_diff, div_pow]
    field_simp
    ring
  have h3 := Real.log_le_sub_one_of_pos
    (show 0 < (‖1 - a * conj b‖ / ‖a - b‖) ^ 2 by positivity)
  rw [← h1] at h3
  rw [h2] at h3
  have h4 : (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / (2 * ‖a - b‖ ^ 2)
      = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖a - b‖ ^ 2 / 2 := by
    field_simp
  rw [h4]
  linarith

lemma gk_meas : Measurable (fun p : ℂ × ℂ => gk p.1 p.2) := by
  unfold gk
  fun_prop

lemma kk_meas : Measurable (fun p : ℂ × ℂ => kk p.1 p.2) := by
  unfold kk
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
    gk_meas.ennreal_ofReal

lemma gk_contAt {p : ℂ × ℂ} (h1 : ‖p.1‖ < 1) (h2 : ‖p.2‖ < 1) (h : p.1 ≠ p.2) :
    ContinuousAt (fun p : ℂ × ℂ => gk p.1 p.2) p := by
  have hd : ‖p.1 - p.2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  have hn := one_sub_pos h1 h2
  unfold gk
  refine ContinuousAt.log (ContinuousAt.div (Continuous.continuousAt (by fun_prop))
    (Continuous.continuousAt (by fun_prop)) hd) ?_
  exact div_ne_zero hn.ne' hd

lemma kk_cont : ContinuousOn (fun p : ℂ × ℂ => kk p.1 p.2) (ball 0 1 ×ˢ ball 0 1) := by
  rintro p ⟨h1, h2⟩
  rw [mem_ball_zero_iff] at h1 h2
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : p.1 = p.2
  · have hp : kk p.1 p.2 = ⊤ := if_pos h
    rw [ContinuousAt, hp, ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    set c := ‖1 - p.1 * conj p.2‖ / 2 with hc
    have hc0 : 0 < c := half_pos (one_sub_pos h1 h2)
    have e1 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, c < ‖1 - q.1 * conj q.2‖ := by
      have : Continuous (fun q : ℂ × ℂ => ‖1 - q.1 * conj q.2‖) := by fun_prop
      exact this.continuousAt.eventually (lt_mem_nhds (half_lt_self (one_sub_pos h1 h2)))
    have e2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ‖q.1 - q.2‖ < c * Real.exp (-(n + 1)) := by
      have : Continuous (fun q : ℂ × ℂ => ‖q.1 - q.2‖) := by fun_prop
      refine this.continuousAt.eventually (gt_mem_nhds ?_)
      show ‖p.1 - p.2‖ < _
      rw [h, sub_self, norm_zero]
      positivity
    filter_upwards [e1, e2] with q q1 q2
    unfold kk
    split_ifs with hq
    · exact ENNReal.natCast_lt_top n
    · have hd : 0 < ‖q.1 - q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
      have h3 : Real.exp (n + 1) < ‖1 - q.1 * conj q.2‖ / ‖q.1 - q.2‖ := by
        rw [lt_div_iff₀ hd]
        calc Real.exp (n + 1) * ‖q.1 - q.2‖
            < Real.exp (n + 1) * (c * Real.exp (-(n + 1))) :=
              mul_lt_mul_of_pos_left q2 (Real.exp_pos _)
          _ = c := by
              rw [Real.exp_neg]; field_simp
          _ < _ := q1
      have h4 : (n : ℝ) + 1 < gk q.1 q.2 := by
        have := Real.log_lt_log (Real.exp_pos _) h3
        rwa [Real.log_exp] at this
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) h4)).2 (by linarith)
  · have he : (fun p : ℂ × ℂ => kk p.1 p.2) =ᶠ[𝓝 p] fun q => ENNReal.ofReal (gk q.1 q.2) := by
      filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h] with q hq
      exact if_neg hq
    exact (ENNReal.continuous_ofReal.continuousAt.comp (gk_contAt h1 h2 h)).congr he.symm

/-! ### Potentials and energies -/

lemma pot_meas (ν : Measure ℂ) [SFinite ν] : Measurable (pot ν) :=
  kk_meas.lintegral_prod_right'

lemma pot_lsc (ν : Measure ℂ) [SFinite ν] (hν : ∀ᵐ y ∂ν, y ∈ ball (0 : ℂ) 1) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) {c : ℝ≥0∞} (hc : c < pot ν x) : ∀ᶠ x' in 𝓝 x, c < pot ν x' := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨u, hu, hpu⟩ := exists_seq_forall_of_frequently h
  have h1 : ∀ᵐ y ∂ν, liminf (fun n => kk (u n) y) atTop = kk x y := by
    filter_upwards [hν] with y hy
    refine Tendsto.liminf_eq ?_
    have h2 : ContinuousAt (fun p : ℂ × ℂ => kk p.1 p.2) (x, y) :=
      kk_cont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hx, hy⟩)
    exact h2.tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  have h3 : pot ν x ≤ liminf (fun n => pot ν (u n)) atTop := by
    unfold pot
    rw [← lintegral_congr_ae h1]
    exact lintegral_liminf_le fun n => kk_meas.comp measurable_prodMk_left
  have h4 : liminf (fun n => pot ν (u n)) atTop ≤ c :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun n => not_lt.1 (hpu n))
  exact absurd (h3.trans h4) (not_le.2 hc)

lemma mutual_comm (μ ν : Measure ℂ) [SFinite μ] [SFinite ν] :
    ∫⁻ x, pot ν x ∂μ = ∫⁻ y, pot μ y ∂ν := by
  unfold pot
  rw [lintegral_lintegral_swap]
  · simp only [kk_comm]
  · exact kk_meas.aemeasurable

lemma no_atom (ν : Measure ℂ) (h : en ν ≠ ⊤) (a : ℂ) : ν {a} = 0 := by
  by_contra h0
  apply h
  rw [eq_top_iff]
  have h1 : pot ν a = ⊤ := by
    rw [eq_top_iff]
    have : ∫⁻ y in {a}, kk a y ∂ν ≤ pot ν a := setLIntegral_le_lintegral _ _
    rwa [lintegral_singleton, show kk a a = ⊤ from if_pos rfl, ENNReal.top_mul h0] at this
  have h2 : ∫⁻ x in {a}, pot ν x ∂ν ≤ en ν := setLIntegral_le_lintegral _ _
  rwa [lintegral_singleton, h1, ENNReal.top_mul h0] at h2

lemma en_mono {μ ν : Measure ℂ} (h : μ ≤ ν) : en μ ≤ en ν :=
  lintegral_mono' h fun _ => lintegral_mono' h le_rfl

/-- A measure of least energy on `K` has potential at least its energy, almost everywhere. -/
lemma pot_ge {K : Set ℂ} (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : ν Kᶜ = 0)
    (hmin : ∀ l : Measure ℂ, IsProbabilityMeasure l → l Kᶜ = 0 → en ν ≤ en l)
    (htop : en ν ≠ ⊤) : ∀ᵐ x ∂ν, en ν ≤ pot ν x := by
  set A := {x | pot ν x < en ν} with hA
  have hAm : MeasurableSet A := measurableSet_lt (pot_meas ν) measurable_const
  suffices ν A = 0 by
    rw [ae_iff]
    simpa only [not_le] using this
  by_contra h0
  set c := (ν A)⁻¹ with hc
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  set l := c • ν.restrict A with hl
  have hlp : IsProbabilityMeasure l := by
    constructor
    rw [hl, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hc,
      ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]
  have hlK : l Kᶜ = 0 := by
    have : ν.restrict A Kᶜ = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans hν.le) zero_le
    rw [hl, Measure.smul_apply, this, smul_zero]
  have hlle : l ≤ c • ν := by
    rw [hl]
    refine Measure.le_intro fun s hs _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
  set I := en ν with hI
  set J := ∫⁻ x, pot ν x ∂l with hJ
  have hJI : J < I := by
    have h1 : ∫⁻ x in A, pot ν x ∂ν < ∫⁻ _ in A, I ∂ν := by
      refine setLIntegral_strict_mono hAm h0 measurable_const ?_ (ae_of_all _ fun x hx => hx)
      exact ne_top_of_le_ne_top htop (setLIntegral_le_lintegral _ _)
    rw [setLIntegral_const] at h1
    calc J = c * ∫⁻ x in A, pot ν x ∂ν := by rw [hJ, hl, lintegral_smul_measure, smul_eq_mul]
      _ < c * (I * ν A) := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hct h1
      _ = I := by
          rw [mul_comm I, ← mul_assoc, hc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
  have hJt : J ≠ ⊤ := ne_top_of_lt hJI
  set E := en l with hE
  have hEt : E ≠ ⊤ := by
    have h1 : E ≤ c * (c * I) := by
      refine (en_mono hlle).trans_eq ?_
      have h2 : ∀ x, pot (c • ν) x = c * pot ν x := fun x => by
        unfold pot; rw [lintegral_smul_measure, smul_eq_mul]
      unfold en
      simp only [h2]
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_const_mul _ (pot_meas ν)]
      rfl
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hct (ENNReal.mul_ne_top hct htop)) h1
  set i := I.toReal with hi
  set j := J.toReal with hj
  set e := E.toReal with he
  have hij : j < i := (ENNReal.toReal_lt_toReal hJt htop).2 hJI
  have hj0 : 0 ≤ j := ENNReal.toReal_nonneg
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hi0 : 0 ≤ i := ENNReal.toReal_nonneg
  set t := min (1 / 2) ((i - j) / (e + i + 1)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t * (e + i + 1) ≤ i - j :=
    (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have h1t : 0 ≤ 1 - t := by linarith
  set ρ := ENNReal.ofReal (1 - t) • ν + ENNReal.ofReal t • l with hρ
  have hρp : IsProbabilityMeasure ρ := by
    constructor
    rw [hρ, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add h1t ht0.le]
    simp
  have hρK : ρ Kᶜ = 0 := by
    rw [hρ, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hν, hlK]
    simp
  have hmin' := hmin ρ hρp hρK
  have hpot : ∀ x, pot ρ x = ENNReal.ofReal (1 - t) * pot ν x + ENNReal.ofReal t * pot l x := by
    intro x
    unfold pot
    rw [hρ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
      smul_eq_mul]
  have hsplit : ∀ m : Measure ℂ, ∫⁻ x, pot ρ x ∂m
      = ENNReal.ofReal (1 - t) * ∫⁻ x, pot ν x ∂m + ENNReal.ofReal t * ∫⁻ x, pot l x ∂m := by
    intro m
    simp only [hpot]
    rw [lintegral_add_left ((pot_meas ν).const_mul _), lintegral_const_mul _ (pot_meas ν),
      lintegral_const_mul _ (pot_meas l)]
  have hen : en ρ = ENNReal.ofReal (1 - t) * (ENNReal.ofReal (1 - t) * I + ENNReal.ofReal t * J)
      + ENNReal.ofReal t * (ENNReal.ofReal (1 - t) * J + ENNReal.ofReal t * E) := by
    have h1 : en ρ = ENNReal.ofReal (1 - t) * ∫⁻ x, pot ρ x ∂ν
        + ENNReal.ofReal t * ∫⁻ x, pot ρ x ∂l := by
      conv_lhs => unfold en
      conv_lhs => arg 1; rw [hρ]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
        smul_eq_mul]
    have h2 : ∫⁻ x, pot l x ∂ν = J := (mutual_comm ν l).trans hJ.symm
    rw [h1, hsplit ν, hsplit l, h2]
    rfl
  have ha : ENNReal.ofReal (1 - t) * I + ENNReal.ofReal t * J ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJt⟩
  have hb : ENNReal.ofReal (1 - t) * J + ENNReal.ofReal t * E ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJt,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt⟩
  have hreal : i ≤ (1 - t) * ((1 - t) * i + t * j) + t * ((1 - t) * j + t * e) := by
    have h1 := ENNReal.toReal_mono (by
      rw [hen]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb⟩) hmin'
    rw [hen, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJt),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJt)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt)] at h1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1t, ENNReal.toReal_ofReal ht0.le] at h1
    exact h1
  have h5 : t * (2 * (i - j)) ≤ t * (t * (i - 2 * j + e)) := by nlinarith only [hreal]
  have h6 := le_of_mul_le_mul_left h5 ht0
  nlinarith only [h6, ht2, ht0, hj0, hij]

/-! ### The potential off the set that carries the measure -/

/-- The real potential. -/
noncomputable def up (ν : Measure ℂ) (y : ℂ) : ℝ := ∫ x, gk y x ∂ν

section Max
variable {S : Set ℂ} (ν : Measure ℂ) [IsProbabilityMeasure ν]

lemma ae_S (hν : ν Sᶜ = 0) : ∀ᵐ x ∂ν, x ∈ S := by
  rw [ae_iff]; exact hν

lemma gk_int_off (hS : IsCompact S) (hD : S ⊆ ball 0 1) (hν : ν Sᶜ = 0) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1)
    (hyS : y ∉ S) : Integrable (fun x => gk y x) ν := by
  have h1 : ContinuousOn (fun x => gk y x) S := by
    intro x hx
    have h2 : ContinuousAt (fun p : ℂ × ℂ => gk p.1 p.2) (y, x) :=
      gk_contAt (mem_ball_zero_iff.1 hy) (mem_ball_zero_iff.1 (hD hx)) (fun h => hyS (by rw [show y = x from h]; exact hx))
    exact (h2.comp (f := fun x => (y, x)) (by fun_prop)).continuousWithinAt
  have h3 := h1.integrableOn_compact (μ := ν) hS
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_S ν hν)] at h3

lemma pot_eq_off (hS : IsCompact S) (hD : S ⊆ ball 0 1) (hν : ν Sᶜ = 0) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1)
    (hyS : y ∉ S) : pot ν y = ENNReal.ofReal (up ν y) := by
  have h1 : ∀ᵐ x ∂ν, 0 ≤ gk y x := by
    filter_upwards [ae_S ν hν] with x hx
    exact gk_nonneg (mem_ball_zero_iff.1 hy) (mem_ball_zero_iff.1 (hD hx))
  rw [up, ofReal_integral_eq_lintegral_ofReal (gk_int_off ν hS hD hν hy hyS) h1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_S ν hν] with x hx
  exact if_neg fun h : y = x => hyS (h ▸ hx)

lemma up_le_on (hD : S ⊆ ball 0 1) (hν : ν Sᶜ = 0) {I : ℝ≥0∞} (hI : I ≠ ⊤) (hat : ∀ a : ℂ, ν {a} = 0)
    {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) (hp : pot ν y ≤ I) :
    Integrable (fun x => gk y x) ν ∧ up ν y ≤ I.toReal := by
  have h1 : ∀ᵐ x ∂ν, 0 ≤ gk y x := by
    filter_upwards [ae_S ν hν] with x hx
    exact gk_nonneg (mem_ball_zero_iff.1 hy) (mem_ball_zero_iff.1 (hD hx))
  have h2 : ∀ᵐ x ∂ν, x ≠ y := by
    rw [ae_iff]; simpa only [not_not, setOf_eq_eq_singleton] using hat y
  have h3 : pot ν y = ∫⁻ x, ENNReal.ofReal (gk y x) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [h2] with x hx
    exact if_neg (Ne.symm hx)
  have hm : AEStronglyMeasurable (fun x => gk y x) ν :=
    (gk_meas.comp measurable_prodMk_left).aestronglyMeasurable
  have h4 : Integrable (fun x => gk y x) ν := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h1, ← h3]
    exact lt_of_le_of_lt hp hI.lt_top
  refine ⟨h4, ?_⟩
  rw [up, integral_eq_lintegral_of_nonneg_ae h1 hm, ← h3]
  exact ENNReal.toReal_mono hI hp

lemma up_cont (hS : IsCompact S) (hD : S ⊆ ball 0 1) (hν : ν Sᶜ = 0) :
    ContinuousOn (up ν) (ball 0 1 \ S) := by
  intro y0 hy0
  refine ContinuousAt.continuousWithinAt ?_
  have ho : IsOpen (ball (0 : ℂ) 1 \ S) := isOpen_ball.sdiff hS.isClosed
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hy0)
  have hc : ContinuousOn (fun p : ℂ × ℂ => gk p.1 p.2) (closedBall y0 r ×ˢ S) := by
    rintro p ⟨h1, h2⟩
    exact (gk_contAt (mem_ball_zero_iff.1 (hrW h1).1) (mem_ball_zero_iff.1 (hD h2))
      (fun h => (hrW h1).2 (h ▸ h2))).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall y0 r).prod hS).exists_bound_of_continuousOn hc
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun y => (gk_meas.comp measurable_prodMk_left).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds y0 hr] with y hy
    filter_upwards [ae_S ν hν] with x hx
    exact hC (y, x) ⟨hy, hx⟩
  · filter_upwards [ae_S ν hν] with x hx
    have h2 : ContinuousAt (fun p : ℂ × ℂ => gk p.1 p.2) (y0, x) :=
      gk_contAt (mem_ball_zero_iff.1 hy0.1) (mem_ball_zero_iff.1 (hD hx)) (fun h => hy0.2 (by rw [show y0 = x from h]; exact hx))
    exact h2.comp (f := fun y => (y, x)) (by fun_prop)

lemma up_mean (hS : IsCompact S) (hD : S ⊆ ball 0 1) (hν : ν Sᶜ = 0) {y0 : ℂ} {r : ℝ} (hr : 0 < r)
    (hW : closedBall y0 r ⊆ ball 0 1 \ S) :
    ∫ θ in (0 : ℝ)..2 * π, up ν (circleMap y0 r θ) = 2 * π * up ν y0 := by
  have hmem : ∀ θ, circleMap y0 r θ ∈ closedBall y0 r := fun θ => circleMap_mem_closedBall _ hr.le _
  have hc : ContinuousOn (fun p : ℂ × ℂ => gk p.1 p.2) (closedBall y0 r ×ˢ S) := by
    rintro p ⟨h1, h2⟩
    exact (gk_contAt (mem_ball_zero_iff.1 (hW h1).1) (mem_ball_zero_iff.1 (hD h2))
      (fun h => (hW h1).2 (h ▸ h2))).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall y0 r).prod hS).exists_bound_of_continuousOn hc
  have h1 : ∀ x ∈ S, ∫ θ in (0 : ℝ)..2 * π, gk (circleMap y0 r θ) x = 2 * π * gk y0 x := by
    intro x hx
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hD hx)
    have hr' : |r| = r := abs_of_pos hr
    have e : ∀ y ∈ closedBall y0 r, gk y x
        = Real.log ‖1 - y * conj x‖ - Real.log ‖y - x‖ := fun y hy =>
      gk_eq_sub (mem_ball_zero_iff.1 (hW hy).1) hx1 (fun h => (hW hy).2 (h ▸ hx))
    have hh : InnerProductSpace.HarmonicOnNhd
        (fun y => Real.log ‖1 - y * conj x‖ - Real.log ‖y - x‖) (closedBall y0 |r|) := by
      rw [hr']
      intro y hy
      have a1 : 1 - y * conj x ≠ 0 :=
        norm_pos_iff.1 (one_sub_pos (mem_ball_zero_iff.1 (hW hy).1) hx1)
      have a2 : y - x ≠ 0 := sub_ne_zero.2 fun h => (hW hy).2 (h ▸ hx)
      have b1 : AnalyticAt ℂ (fun y => 1 - y * conj x) y :=
        analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
      have b2 : AnalyticAt ℂ (fun y => y - x) y := analyticAt_id.sub analyticAt_const
      exact (b1.harmonicAt_log_norm a1).sub (b2.harmonicAt_log_norm a2)
    have h2 := InnerProductSpace.HarmonicOnNhd.circleAverage_eq hh
    rw [Real.circleAverage_def, smul_eq_mul] at h2
    have h3 : ∫ θ in (0 : ℝ)..2 * π, gk (circleMap y0 r θ) x
        = ∫ θ in (0 : ℝ)..2 * π, (Real.log ‖1 - circleMap y0 r θ * conj x‖
          - Real.log ‖circleMap y0 r θ - x‖) :=
      intervalIntegral.integral_congr fun θ _ => e _ (hmem θ)
    rw [h3, e y0 (mem_closedBall_self hr.le), ← h2]
    rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  have hint : Integrable (Function.uncurry fun θ x => gk (circleMap y0 r θ) x)
      ((volume.restrict (uIoc 0 (2 * π))).prod ν) := by
    have hfin : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (2 * π))) := by
      rw [uIoc_of_le Real.two_pi_pos.le]; infer_instance
    refine Integrable.of_bound ?_ C ?_
    · exact (gk_meas.comp (((continuous_circleMap y0 r).measurable.comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable
    · have : ∀ᵐ p ∂(volume.restrict (uIoc (0 : ℝ) (2 * π))).prod ν, p.2 ∈ S :=
        Measure.quasiMeasurePreserving_snd.ae (ae_S ν hν)
      filter_upwards [this] with p hp
      exact hC (circleMap y0 r p.1, p.2) ⟨hmem _, hp⟩
  unfold up
  rw [intervalIntegral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_S ν hν] with x hx
  exact h1 x hx

lemma up_decay (hS : IsCompact S) (hD : S ⊆ ball 0 1) (hν : ν Sᶜ = 0) {c : ℝ} (hc : 0 < c) :
    ∃ t < 1, ∀ y, t < ‖y‖ → ‖y‖ < 1 → up ν y ≤ c := by
  have hne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [compl_empty, measure_univ] at hν
    exact one_ne_zero hν
  obtain ⟨x1, hx1, hmax⟩ := hS.exists_isMaxOn hne continuous_norm.continuousOn
  set m := ‖x1‖ with hm
  have hm1 : m < 1 := mem_ball_zero_iff.1 (hD hx1)
  set d := (1 - m) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have h1 : ∀ᶠ s : ℝ in 𝓝 1, (1 - s ^ 2) / (2 * d ^ 2) < c := by
    have : Continuous (fun s : ℝ => (1 - s ^ 2) / (2 * d ^ 2)) := by fun_prop
    refine this.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using hc
  obtain ⟨t0, ht0, ht⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨max (1 - t0) (1 - d), max_lt (by linarith) (by linarith), fun y hy hy1 => ?_⟩
  have hy2 : 1 - d < ‖y‖ := lt_of_le_of_lt (le_max_right _ _) hy
  have hy3 : (1 - ‖y‖ ^ 2) / (2 * d ^ 2) < c := by
    refine ht ?_
    have : 1 - t0 < ‖y‖ := lt_of_le_of_lt (le_max_left _ _) hy
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hyS : y ∉ S := fun h => by
    have h2 : ‖y‖ ≤ m := hmax h
    linarith [show 1 - d = (1 + m) / 2 by rw [hd]; ring]
  have h3 : ∀ᵐ x ∂ν, gk y x ≤ c := by
    filter_upwards [ae_S ν hν] with x hx
    have hxm : ‖x‖ ≤ m := hmax hx
    have hyx : d ≤ ‖y - x‖ := by
      have h4 := norm_sub_norm_le y x
      linarith [show 1 - d = m + d by rw [hd]; ring]
    have hxy : y ≠ x := fun h => hyS (h ▸ hx)
    refine (gk_le hy1 (mem_ball_zero_iff.1 (hD hx)) hxy).trans (le_of_lt (lt_of_le_of_lt ?_ hy3))
    have h5 : 0 ≤ 1 - ‖y‖ ^ 2 := by
      have := pow_le_one₀ (n := 2) (norm_nonneg y) hy1.le
      linarith
    have h6 : 1 - ‖x‖ ^ 2 ≤ 1 := by
      have := sq_nonneg ‖x‖
      linarith
    exact div_le_div₀ h5 (mul_le_of_le_one_right h5 h6) (by positivity)
      (by have := pow_le_pow_left₀ hd0.le hyx 2; linarith)
  have h7 := integral_mono_ae (gk_int_off ν hS hD hν (mem_ball_zero_iff.2 hy1) hyS)
    (integrable_const c) h3
  simpa [up] using h7

set_option maxHeartbeats 1000000 in
/-- The argument of Maria: the potential does not jump up from the carrier. -/
lemma up_maria (hS : IsCompact S) (hD : S ⊆ ball 0 1) (hν : ν Sᶜ = 0) {I : ℝ≥0∞} (hI : I ≠ ⊤)
    (hat : ∀ a : ℂ, ν {a} = 0) (hle : ∀ x ∈ S, pot ν x ≤ I) {x0 : ℂ} (hx0 : x0 ∈ S) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y in 𝓝[ball 0 1 \ S] x0, up ν y ≤ I.toReal + ε := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨y, hy, hpy⟩ := exists_seq_forall_of_frequently h
  rw [tendsto_nhdsWithin_iff] at hy
  obtain ⟨hyx, hyW⟩ := hy
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hyW
  have hne : S.Nonempty := ⟨x0, hx0⟩
  have hx' : ∀ n, ∃ x' ∈ S, infDist (y n) S = dist (y n) x' := fun n =>
    hS.exists_infDist_eq_dist hne (y n)
  choose x' hx'S hx'd using hx'
  have hx'x : Tendsto x' atTop (𝓝 x0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun n => 2 * dist (y n) x0) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.1 hyx).const_mul 2
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
    have h1 : dist (y n) (x' n) ≤ dist (y n) x0 := (hx'd n) ▸ infDist_le_dist_of_mem hx0
    calc dist (x' n) x0 ≤ dist (x' n) (y n) + dist (y n) x0 := dist_triangle _ _ _
      _ ≤ 2 * dist (y n) x0 := by rw [dist_comm (x' n)]; linarith
  -- a small ball around `x0` of small mass
  have hmass : Tendsto (fun k : ℕ => ν.real (ball x0 (1 / (k + 1))) * Real.log 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ν (ball x0 (1 / (k + 1)))) atTop (𝓝 (ν (⋂ k : ℕ, ball x0 (1 / (k + 1))))) := by
      refine tendsto_measure_iInter_atTop (fun k => measurableSet_ball.nullMeasurableSet)
        (fun a b hab => ball_subset_ball ?_) ⟨0, measure_ne_top _ _⟩
      exact Nat.one_div_le_one_div hab
    have h2 : (⋂ k : ℕ, ball x0 (1 / (k + 1))) = {x0} := by
      refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.2 (mem_iInter.2 fun k =>
        mem_ball_self Nat.one_div_pos_of_nat))
      rw [mem_singleton_iff, ← dist_le_zero]
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      rw [zero_add]
      exact lt_trans (mem_ball.1 (mem_iInter.1 hz k)) hk
    rw [h2, hat] at h1
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [measureReal_def] using h3.mul_const (Real.log 2)
  obtain ⟨k, hk⟩ := (hmass.eventually (gt_mem_nhds hε)).exists
  set r : ℝ := 1 / (k + 1) with hr
  have hr0 : 0 < r := Nat.one_div_pos_of_nat
  set B := ball x0 r with hB
  obtain ⟨z1, hz1, hmax⟩ := hS.exists_isMaxOn hne continuous_norm.continuousOn
  set m := ‖z1‖ with hm
  have hm1 : m < 1 := mem_ball_zero_iff.1 (hD hz1)
  set L := |Real.log (1 - m)| + |Real.log (r / 2)| + |Real.log 2| with hL
  classical
  have hlog : ∀ a b t : ℝ, 0 < a → a ≤ t → t ≤ b → |Real.log t| ≤ |Real.log a| + |Real.log b| := by
    intro a b t ha hat htb
    have h1 := Real.log_le_log ha hat
    have h2 := Real.log_le_log (ha.trans_le hat) htb
    have h3 := neg_abs_le (Real.log a)
    have h4 := le_abs_self (Real.log b)
    have h5 := abs_nonneg (Real.log a)
    have h6 := abs_nonneg (Real.log b)
    rw [abs_le]; constructor <;> linarith
  set H : ℕ → ℂ → ℝ := fun n => B.piecewise
    (fun x => Real.log 2 + (Real.log ‖1 - y n * conj x‖ - Real.log ‖1 - x' n * conj x‖))
    (fun x => gk (y n) x - gk (x' n) x) with hH
  have hgood : ∀ᶠ n in atTop, N0 ≤ n ∧ dist (y n) x0 < r / 4 := by
    exact (eventually_ge_atTop N0).and (Metric.tendsto_nhds.1 hyx (r / 4) (by positivity))
  have hfar : ∀ n, dist (y n) x0 < r / 4 → dist (x' n) x0 < r / 2 := by
    intro n hn
    have h1 : dist (y n) (x' n) ≤ dist (y n) x0 := (hx'd n) ▸ infDist_le_dist_of_mem hx0
    have h2 := dist_triangle (x' n) (y n) x0
    rw [dist_comm (x' n) (y n)] at h2
    linarith
  have h1m : ∀ w : ℂ, ‖w‖ < 1 → ∀ x ∈ S, |Real.log ‖1 - w * conj x‖| ≤ L := by
    intro w hw x hx
    have hxm : ‖x‖ ≤ m := hmax hx
    have h2 : ‖w * conj x‖ ≤ ‖x‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) hw.le
    have h3 : 1 - m ≤ ‖1 - w * conj x‖ := by
      have := norm_sub_norm_le (1 : ℂ) (w * conj x)
      rw [norm_one] at this
      linarith
    have h4 : ‖1 - w * conj x‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) (w * conj x)
      rw [norm_one] at this
      have : ‖x‖ < 1 := mem_ball_zero_iff.1 (hD hx)
      linarith
    have := hlog (1 - m) 2 _ (by linarith) h3 h4
    have := abs_nonneg (Real.log (r / 2))
    linarith
  have hlim : Tendsto (fun n => ∫ x, H n x ∂ν) atTop (𝓝 (∫ x, B.indicator (fun _ => Real.log 2) x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.log 2 + 2 * L + 2 * L)
      ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
      refine Measurable.piecewise measurableSet_ball ?_ ?_
      · fun_prop
      · unfold gk
        fun_prop
    · filter_upwards [hgood] with n hn
      filter_upwards [ae_S ν hν] with x hx
      have hyn : ‖y n‖ < 1 := mem_ball_zero_iff.1 (hN0 n hn.1).1
      have hxn : ‖x' n‖ < 1 := mem_ball_zero_iff.1 (hD (hx'S n))
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hD hx)
      have hL0 : 0 ≤ L := by positivity
      have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
      have a1 := abs_le.1 (h1m (y n) hyn x hx)
      have a2 := abs_le.1 (h1m (x' n) hxn x hx)
      rw [Real.norm_eq_abs, abs_le, hH]
      by_cases hxB : x ∈ B
      · simp only [piecewise_eq_of_mem _ _ _ hxB]
        constructor <;> linarith
      · simp only [piecewise_eq_of_notMem _ _ _ hxB]
        have hxr : r ≤ dist x x0 := not_lt.1 hxB
        have hfarx : ∀ w : ℂ, ‖w‖ < 1 → dist w x0 < r / 2 → |Real.log ‖w - x‖| ≤ L := by
          intro w hw hwx
          have h3 : r / 2 ≤ ‖w - x‖ := by
            rw [← dist_eq_norm]
            have := dist_triangle x w x0
            rw [dist_comm x w] at this
            linarith
          have h4 : ‖w - x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
          have := hlog (r / 2) 2 _ (by positivity) h3 h4
          have := abs_nonneg (Real.log (1 - m))
          linarith
        have b1 := abs_le.1 (hfarx (y n) hyn (lt_of_lt_of_le hn.2 (by linarith)))
        have b2 := abs_le.1 (hfarx (x' n) hxn (hfar n hn.2))
        have c1 : y n ≠ x := fun h => (hN0 n hn.1).2 (h ▸ hx)
        have c2 : x' n ≠ x := fun h => by
          have h3 := hfar n hn.2
          rw [h] at h3
          linarith
        rw [gk_eq_sub hyn hx1 c1, gk_eq_sub hxn hx1 c2]
        constructor <;> linarith
    · have hne0 : ∀ᵐ x ∂ν, x ≠ x0 := by
        rw [ae_iff]; simpa only [not_not, setOf_eq_eq_singleton] using hat x0
      filter_upwards [ae_S ν hν, hne0] with x hx hxx
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hD hx)
      have hx01 : ‖x0‖ < 1 := mem_ball_zero_iff.1 (hD hx0)
      by_cases hxB : x ∈ B
      · simp only [hH, piecewise_eq_of_mem _ _ _ hxB, indicator_of_mem hxB]
        have hc : ContinuousAt (fun w : ℂ => Real.log ‖1 - w * conj x‖) x0 :=
          ContinuousAt.log (Continuous.continuousAt (by fun_prop)) (one_sub_pos hx01 hx1).ne'
        have := (hc.tendsto.comp hyx).sub (hc.tendsto.comp hx'x)
        simpa using this.const_add (Real.log 2)
      · simp only [hH, piecewise_eq_of_notMem _ _ _ hxB, indicator_of_notMem hxB]
        have hc : ContinuousAt (fun w : ℂ => gk w x) x0 :=
          (gk_contAt (p := (x0, x)) hx01 hx1 (Ne.symm hxx)).comp (f := fun w => (w, x)) (by fun_prop)
        have := (hc.tendsto.comp hyx).sub (hc.tendsto.comp hx'x)
        simpa using this
  rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul] at hlim
  have hbig : ∀ᶠ n in atTop, ∫ x, H n x ∂ν < ε := hlim.eventually (gt_mem_nhds hk)
  obtain ⟨n, hn, hnH⟩ := (hgood.and hbig).exists
  apply hpy n
  have hyn := hN0 n hn.1
  have hxn : x' n ∈ ball (0 : ℂ) 1 := hD (hx'S n)
  obtain ⟨hix, hux⟩ := up_le_on ν hD hν hI hat hxn (hle _ (hx'S n))
  have hiy := gk_int_off ν hS hD hν hyn.1 hyn.2
  have hHi : Integrable (H n) ν := by
    refine Integrable.of_bound ?_ (Real.log 2 + 2 * L + 2 * L) ?_
    · refine Measurable.aestronglyMeasurable (Measurable.piecewise measurableSet_ball ?_ ?_)
      · fun_prop
      · unfold gk
        fun_prop
    · filter_upwards [ae_S ν hν] with x hx
      have hyn1 : ‖y n‖ < 1 := mem_ball_zero_iff.1 hyn.1
      have hxn1 : ‖x' n‖ < 1 := mem_ball_zero_iff.1 hxn
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hD hx)
      have hL0 : 0 ≤ L := by positivity
      have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
      have a1 := abs_le.1 (h1m (y n) hyn1 x hx)
      have a2 := abs_le.1 (h1m (x' n) hxn1 x hx)
      rw [Real.norm_eq_abs, abs_le, hH]
      by_cases hxB : x ∈ B
      · simp only [piecewise_eq_of_mem _ _ _ hxB]
        constructor <;> linarith
      · simp only [piecewise_eq_of_notMem _ _ _ hxB]
        have hxr : r ≤ dist x x0 := not_lt.1 hxB
        have hfarx : ∀ w : ℂ, ‖w‖ < 1 → dist w x0 < r / 2 → |Real.log ‖w - x‖| ≤ L := by
          intro w hw hwx
          have h3 : r / 2 ≤ ‖w - x‖ := by
            rw [← dist_eq_norm]
            have := dist_triangle x w x0
            rw [dist_comm x w] at this
            linarith
          have h4 : ‖w - x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
          have := hlog (r / 2) 2 _ (by positivity) h3 h4
          have := abs_nonneg (Real.log (1 - m))
          linarith
        have b1 := abs_le.1 (hfarx (y n) hyn1 (lt_of_lt_of_le hn.2 (by linarith)))
        have b2 := abs_le.1 (hfarx (x' n) hxn1 (hfar n hn.2))
        have c1 : y n ≠ x := fun h => hyn.2 (h ▸ hx)
        have c2 : x' n ≠ x := fun h => by
          have h3 := hfar n hn.2
          rw [h] at h3
          linarith
        rw [gk_eq_sub hyn1 hx1 c1, gk_eq_sub hxn1 hx1 c2]
        constructor <;> linarith
  have hpt : ∀ᵐ x ∂ν, gk (y n) x - gk (x' n) x ≤ H n x := by
    have hne' : ∀ᵐ x ∂ν, x ≠ x' n := by
      rw [ae_iff]; simpa only [not_not, setOf_eq_eq_singleton] using hat (x' n)
    filter_upwards [ae_S ν hν, hne'] with x hx hxx
    rw [hH]
    by_cases hxB : x ∈ B
    · simp only [piecewise_eq_of_mem _ _ _ hxB]
      have hyn1 : ‖y n‖ < 1 := mem_ball_zero_iff.1 hyn.1
      have hxn1 : ‖x' n‖ < 1 := mem_ball_zero_iff.1 hxn
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hD hx)
      have c1 : y n ≠ x := fun h => hyn.2 (h ▸ hx)
      rw [gk_eq_sub hyn1 hx1 c1, gk_eq_sub hxn1 hx1 (Ne.symm hxx)]
      have h2 : ‖x' n - x‖ ≤ 2 * ‖y n - x‖ := by
        have h3 : dist (y n) (x' n) ≤ dist (y n) x := (hx'd n) ▸ infDist_le_dist_of_mem hx
        have h4 := dist_triangle (x' n) (y n) x
        rw [dist_comm (x' n) (y n)] at h4
        rw [← dist_eq_norm, ← dist_eq_norm]
        linarith
      have h5 := Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxx))) h2
      rw [Real.log_mul two_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 c1))] at h5
      linarith
    · simp only [piecewise_eq_of_notMem _ _ _ hxB, le_refl]
  have h8 := integral_mono_ae (hiy.sub hix) hHi hpt
  rw [integral_sub' hiy hix] at h8
  unfold up at hux ⊢
  linarith

/-- The maximum principle of Frostman for this carrier. -/
lemma pot_le_all (hS : IsCompact S) (hD : S ⊆ ball 0 1) (hν : ν Sᶜ = 0) {I : ℝ≥0∞} (hI : I ≠ ⊤)
    (hat : ∀ a : ℂ, ν {a} = 0) (hle : ∀ x ∈ S, pot ν x ≤ I) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) :
    pot ν y ≤ I := by
  by_cases hyS : y ∈ S
  · exact hle y hyS
  rw [pot_eq_off ν hS hD hν hy hyS]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  by_contra hcon
  rw [not_le] at hcon
  set i := I.toReal with hi
  have hi0 : 0 ≤ i := ENNReal.toReal_nonneg
  set T := {z | z ∈ ball (0 : ℂ) 1 \ S ∧ up ν y ≤ up ν z} with hT
  have hu := up_cont ν hS hD hν
  have hyT : y ∈ T := ⟨⟨hy, hyS⟩, le_rfl⟩
  have hTcl : IsClosed T := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hne : (𝓝[T] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    have hz1 : ‖z‖ ≤ 1 := by
      have : closure T ⊆ closedBall 0 1 :=
        closure_minimal (fun w hw => ball_subset_closedBall hw.1.1) isClosed_closedBall
      exact mem_closedBall_zero_iff.1 (this hz)
    have hzlt : ‖z‖ < 1 := by
      refine lt_of_le_of_ne hz1 fun h1 => ?_
      obtain ⟨t, ht, hdec⟩ := up_decay ν hS hD hν (c := (i + up ν y) / 2) (by linarith)
      have h2 : ∀ᶠ w in 𝓝[T] z, t < ‖w‖ :=
        nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (lt_mem_nhds (show t < ‖z‖ by rw [h1]; exact ht)))
      obtain ⟨w, hw1, hw2⟩ := (h2.and self_mem_nhdsWithin).exists
      have := hdec w hw1 (mem_ball_zero_iff.1 hw2.1.1)
      linarith [hw2.2]
    have hzS : z ∉ S := fun h => by
      have h2 := up_maria ν hS hD hν hI hat hle h (ε := (up ν y - i) / 2) (by linarith)
      have h3 : ∀ᶠ w in 𝓝[T] z, up ν w ≤ i + (up ν y - i) / 2 :=
        nhdsWithin_mono z (fun w hw => hw.1) h2
      obtain ⟨w, hw1, hw2⟩ := (h3.and self_mem_nhdsWithin).exists
      linarith [hw2.2]
    have hzW : z ∈ ball (0 : ℂ) 1 \ S := ⟨mem_ball_zero_iff.2 hzlt, hzS⟩
    refine ⟨hzW, ?_⟩
    have ho : IsOpen (ball (0 : ℂ) 1 \ S) := isOpen_ball.sdiff hS.isClosed
    have h4 : Tendsto (up ν) (𝓝[T] z) (𝓝 (up ν z)) :=
      (hu.continuousAt (ho.mem_nhds hzW)).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h4 (eventually_nhdsWithin_of_forall fun w hw => hw.2)
  have hTc : IsCompact T :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hTcl fun w hw => ball_subset_closedBall hw.1.1
  have huT : ContinuousOn (up ν) T := hu.mono fun w hw => hw.1
  obtain ⟨z0, hz0, hz0max⟩ := hTc.exists_isMaxOn ⟨y, hyT⟩ huT
  set M := up ν z0 with hM
  set Tm := T ∩ up ν ⁻¹' {M} with hTm
  have hTmc : IsCompact Tm :=
    hTc.of_isClosed_subset (huT.preimage_isClosed_of_isClosed hTcl isClosed_singleton) inter_subset_left
  obtain ⟨z, hz, hzre⟩ := hTmc.exists_isMaxOn ⟨z0, hz0, rfl⟩ Complex.continuous_re.continuousOn
  have hzW := hz.1.1
  have hzM : up ν z = M := hz.2
  have ho : IsOpen (ball (0 : ℂ) 1 \ S) := isOpen_ball.sdiff hS.isClosed
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hzW)
  have hmem : ∀ θ, circleMap z r θ ∈ closedBall z r := fun θ => circleMap_mem_closedBall _ hr.le _
  have hbd : ∀ w ∈ closedBall z r, up ν w ≤ M := by
    intro w hw
    by_contra h
    rw [not_le] at h
    have h1 : w ∈ T := ⟨hrW hw, le_trans (hz0max hyT) h.le⟩
    exact absurd (hz0max h1) (not_le.2 h)
  have hright : up ν (z + r) = M := by
    have h0 : circleMap z r 0 = z + r := by simp [circleMap]
    refine le_antisymm (hbd _ (h0 ▸ hmem 0)) (not_lt.1 fun hlt => ?_)
    have hc : ContinuousOn (fun θ => up ν (circleMap z r θ)) (Icc 0 (2 * π)) :=
      (hu.comp_continuous (continuous_circleMap z r) fun θ => hrW (hmem θ)).continuousOn
    have h2 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g := fun _ => M) Real.two_pi_pos hc continuousOn_const (fun θ _ => hbd _ (hmem θ))
      ⟨0, left_mem_Icc.2 Real.two_pi_pos.le, by rw [h0]; exact hlt⟩
    rw [up_mean ν hS hD hν hr hrW, intervalIntegral.integral_const, smul_eq_mul, sub_zero, hzM] at h2
    exact lt_irrefl _ h2
  have h3 : (z + r : ℂ) ∈ closedBall z r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h4 : (z + r : ℂ) ∈ Tm :=
    ⟨⟨hrW h3, by rw [hright]; exact hz0max hyT⟩, hright⟩
  have h5 : (z + r : ℂ).re ≤ z.re := hzre h4
  rw [Complex.add_re, Complex.ofReal_re] at h5
  linarith

end Max

/-! ### The ring -/

def ann (b c : ℝ) : Set ℂ := {z | b < ‖z‖ ∧ ‖z‖ < c}

lemma isOpen_ann (b c : ℝ) : IsOpen (ann b c) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma ann_eq_image {b c : ℝ} (hb : 0 ≤ b) :
    ann b c = (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo b c ×ˢ univ) := by
  ext z
  constructor
  · intro hz
    refine ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, ?_⟩
    simp only [circleMap, zero_add]
    exact Complex.norm_mul_exp_arg_mul_I z
  · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    have h0 : 0 < r := lt_of_le_of_lt hb hr.1
    simp only [ann, mem_setOf_eq, norm_circleMap_zero, abs_of_pos h0]
    exact hr

lemma preconnected_ann {b c : ℝ} (hb : 0 ≤ b) : IsPreconnected (ann b c) := by
  rw [ann_eq_image hb]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  unfold circleMap
  fun_prop

lemma preconnected_outside {t : ℝ} (ht : 0 ≤ t) : IsPreconnected {w : ℂ | t < ‖w‖} := by
  have : {w : ℂ | t < ‖w‖} = (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioi t ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, ?_⟩
      simp only [circleMap, zero_add]
      exact Complex.norm_mul_exp_arg_mul_I z
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have h0 : 0 < r := lt_of_le_of_lt ht hr
      simp only [mem_setOf_eq, norm_circleMap_zero, abs_of_pos h0]
      exact hr
  rw [this]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  unfold circleMap
  fun_prop

section Ring
variable {a : ℝ} {K : Set ℂ} {h : ℂ → ℂ} (ha : 0 < a) (ha1 : a < 1) (hK : IsCompact K)
  (hd : DifferentiableOn ℂ h (ann a 1)) (hb : BijOn h (ann a 1) (ball 0 1 \ K))

lemma sphere_sub {r : ℝ} (h1 : a < r) (h2 : r < 1) : sphere (0 : ℂ) r ⊆ ann a 1 := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  exact ⟨hz ▸ h1, hz ▸ h2⟩

/-- `2πi` times the winding number of the image of the circle of radius `r` about `w`. -/
noncomputable def wind (h : ℂ → ℂ) (w : ℂ) (r : ℝ) : ℂ := ∮ z in C(0, r), deriv h z / (h z - w)

include hd in
lemma deriv_cont : ContinuousOn (deriv h) (ann a 1) :=
  (hd.deriv (isOpen_ann _ _)).continuousOn

include hd in
lemma wind_int {w : ℂ} {s : Set ℂ} (hs : s ⊆ ann a 1) (hw : ∀ z ∈ s, h z ≠ w) :
    ContinuousOn (fun z => deriv h z / (h z - w)) s :=
  ((deriv_cont hd).mono hs).div ((hd.continuousOn.mono hs).sub continuousOn_const)
    fun z hz => sub_ne_zero.2 (hw z hz)

include hd in
lemma hasDerivAt_h {z : ℂ} (hz : z ∈ ann a 1) : HasDerivAt h (deriv h z) z :=
  ((hd z hz).differentiableAt ((isOpen_ann _ _).mem_nhds hz)).hasDerivAt

include ha hd in
lemma wind_locConst {r : ℝ} (h1 : a < r) (h2 : r < 1) {w0 : ℂ} (hw0 : w0 ∉ h '' sphere 0 r) :
    ∀ᶠ w in 𝓝 w0, wind h w r = wind h w0 r := by
  have hr : 0 ≤ r := (ha.trans h1).le
  have hsub := sphere_sub h1 h2
  have hcomp : IsCompact (h '' sphere 0 r) := (isCompact_sphere _ _).image_of_continuousOn (hd.continuousOn.mono hsub)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcomp.isClosed.isOpen_compl w0 hw0
  have hfar : ∀ z ∈ sphere (0 : ℂ) r, δ ≤ ‖h z - w0‖ := by
    intro z hz
    by_contra hcon
    exact hball (mem_ball_iff_norm.2 (not_le.1 hcon)) ⟨z, hz, rfl⟩
  filter_upwards [ball_mem_nhds w0 (half_pos hδ)] with w hw
  rw [mem_ball_iff_norm] at hw
  have hne0 : ∀ z ∈ sphere (0 : ℂ) r, h z - w0 ≠ 0 := fun z hz =>
    norm_pos_iff.1 (hδ.trans_le (hfar z hz))
  have hne : ∀ z ∈ sphere (0 : ℂ) r, h z - w ≠ 0 := by
    intro z hz h0
    have : h z = w := sub_eq_zero.1 h0
    have h3 := hfar z hz
    rw [this] at h3
    linarith
  have hd' : ∀ z ∈ sphere (0 : ℂ) r, HasDerivWithinAt
      (fun z => Complex.log (1 - (w - w0) / (h z - w0)))
      (deriv h z / (h z - w) - deriv h z / (h z - w0)) (sphere 0 r) z := by
    intro z hz
    have hq : HasDerivAt (fun z => 1 - (w - w0) / (h z - w0))
        (-((0 * (h z - w0) - (w - w0) * deriv h z) / (h z - w0) ^ 2)) z :=
      ((hasDerivAt_const z (w - w0)).div ((hasDerivAt_h hd (hsub hz)).sub_const w0) (hne0 z hz)).const_sub 1
    have hsl : 1 - (w - w0) / (h z - w0) ∈ slitPlane := by
      refine Or.inl ?_
      have h3 : ‖(w - w0) / (h z - w0)‖ < 1 := by
        rw [norm_div, div_lt_one (hδ.trans_le (hfar z hz))]
        linarith [hfar z hz]
      have h4 := (Complex.re_le_norm ((w - w0) / (h z - w0))).trans_lt h3
      rw [Complex.sub_re, Complex.one_re]
      linarith
    refine ((hq.clog hsl).congr_deriv ?_).hasDerivWithinAt
    have e1 : 1 - (w - w0) / (h z - w0) = (h z - w) / (h z - w0) := by
      rw [eq_div_iff (hne0 z hz), sub_mul, div_mul_cancel₀ _ (hne0 z hz)]
      ring
    have := hne0 z hz
    have := hne z hz
    rw [e1]
    field_simp
    ring
  have h0 := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr hd'
  have hi : ∀ v : ℂ, (∀ z ∈ sphere (0 : ℂ) r, h z - v ≠ 0) →
      CircleIntegrable (fun z => deriv h z / (h z - v)) 0 r := fun v hv =>
    (wind_int hd hsub fun z hz => sub_ne_zero.1 (hv z hz)).circleIntegrable hr
  rw [circleIntegral.integral_sub (hi w hne) (hi w0 hne0), sub_eq_zero] at h0
  exact h0

include ha hd hb in
lemma wind_two {r : ℝ} (h1 : a < r) (h2 : r < 1) : wind h 2 r = 0 := by
  have hr : 0 ≤ r := (ha.trans h1).le
  have hsub := sphere_sub h1 h2
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
    (f := fun z => Complex.log (1 - h z / 2)) hr fun z hz => ?_
  have hz1 : ‖h z‖ < 1 := mem_ball_zero_iff.1 (hb.mapsTo (hsub hz)).1
  have hsl : 1 - h z / 2 ∈ slitPlane := by
    refine Or.inl ?_
    have h3 := Complex.re_le_norm (h z)
    have h4 : (h z / 2).re = (h z).re / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    rw [Complex.sub_re, Complex.one_re, h4]
    linarith
  have hq : HasDerivAt (fun z => 1 - h z / 2) (-(deriv h z / 2)) z :=
    ((hasDerivAt_h hd (hsub hz)).div_const 2).const_sub 1
  refine ((hq.clog hsl).congr_deriv ?_).hasDerivWithinAt
  have h5 : h z - 2 ≠ 0 := by
    intro h6
    rw [sub_eq_zero] at h6
    rw [h6] at hz1
    norm_num at hz1
  have h7 : 2 - h z ≠ 0 := by
    intro h6
    exact h5 (by rw [← neg_sub, h6, neg_zero])
  have e : 1 - h z / 2 = (2 - h z) / 2 := by ring
  rw [e]
  field_simp
  ring

include ha hd hb in
lemma wind_jump {z : ℂ} (hz : z ∈ ann a 1) {r1 r2 : ℝ} (h1 : a < r1) (h2 : r1 < ‖z‖) (h3 : ‖z‖ < r2)
    (h4 : r2 < 1) : wind h (h z) r2 - wind h (h z) r1 = 2 * π * I := by
  have hr1 : 0 < r1 := ha.trans h1
  have h12 : r1 ≤ r2 := (h2.trans h3).le
  set q := dslope h z with hq
  have hzn : ann a 1 ∈ 𝓝 z := (isOpen_ann _ _).mem_nhds hz
  have hqd : DifferentiableOn ℂ q (ann a 1) := (Complex.differentiableOn_dslope hzn).2 hd
  have hq0 : ∀ v ∈ ann a 1, q v ≠ 0 := by
    intro v hv
    rcases eq_or_ne v z with rfl | hvz
    · rw [hq, dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_ann _ _) hd hb.injOn hv
    · rw [hq, dslope_of_ne _ hvz, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun e => hvz (hb.injOn hv hz e)) (sub_ne_zero.2 hvz)
  set G := fun v => deriv q v / q v with hG
  have hGd : DifferentiableOn ℂ G (ann a 1) := (hqd.deriv (isOpen_ann _ _)).div hqd hq0
  have hcl : closedBall (0 : ℂ) r2 \ ball 0 r1 ⊆ ann a 1 := by
    rintro v ⟨hv2, hv1⟩
    rw [mem_closedBall_zero_iff] at hv2
    rw [mem_ball_zero_iff, not_lt] at hv1
    exact ⟨h1.trans_le hv1, hv2.trans_lt h4⟩
  have hGeq : (∮ v in C(0, r2), G v) = ∮ v in C(0, r1), G v := by
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr1 h12 countable_empty
      (hGd.continuousOn.mono hcl) fun v hv => ?_
    exact (hGd v (hcl ⟨ball_subset_closedBall hv.1.1, fun hc => hv.1.2 (ball_subset_closedBall hc)⟩)).differentiableAt
      ((isOpen_ann _ _).mem_nhds (hcl ⟨ball_subset_closedBall hv.1.1,
        fun hc => hv.1.2 (ball_subset_closedBall hc)⟩))
  have hsplit : ∀ r, a < r → r < 1 → r ≠ ‖z‖ →
      wind h (h z) r = (∮ v in C(0, r), (v - z)⁻¹) + ∮ v in C(0, r), G v := by
    intro r hra hr1' hrz
    have hr : 0 ≤ r := (ha.trans hra).le
    have hsub := sphere_sub hra hr1'
    have hvz : ∀ v ∈ sphere (0 : ℂ) r, v ≠ z := by
      intro v hv e
      rw [mem_sphere_zero_iff_norm, e] at hv
      exact hrz hv.symm
    have i1 : CircleIntegrable (fun v => (v - z)⁻¹) 0 r :=
      ContinuousOn.circleIntegrable hr (ContinuousOn.inv₀ (by fun_prop) fun v hv => sub_ne_zero.2 (hvz v hv))
    have i2 : CircleIntegrable G 0 r := (hGd.continuousOn.mono hsub).circleIntegrable hr
    rw [wind, ← circleIntegral.integral_add i1 i2]
    refine circleIntegral.integral_congr hr fun v hv => ?_
    have hva := hsub hv
    have hv0 : v - z ≠ 0 := sub_ne_zero.2 (hvz v hv)
    have e1 : h v - h z = (v - z) * q v := by
      rw [hq]
      exact (sub_smul_dslope h z v).symm
    have e2 : deriv h v = q v + (v - z) * deriv q v := by
      have d1 : HasDerivAt q (deriv q v) v :=
        ((hqd v hva).differentiableAt ((isOpen_ann _ _).mem_nhds hva)).hasDerivAt
      have d2 : HasDerivAt (fun x => (x - z) * q x) (1 * q v + (v - z) * deriv q v) v :=
        ((hasDerivAt_id v).sub_const z).mul d1
      have d3 : HasDerivAt (fun x => h x - h z) (deriv h v) v := (hasDerivAt_h hd hva).sub_const _
      have d4 : (fun x => h x - h z) = fun x => (x - z) * q x := by
        funext x
        rw [hq]
        exact (sub_smul_dslope h z x).symm
      rw [d4] at d3
      rw [d3.unique d2, one_mul]
    have := hq0 v hva
    simp only [hG]
    rw [e1, e2]
    field_simp
  have c2 : (∮ v in C(0, r2), (v - z)⁻¹) = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 h3)
  have c1 : (∮ v in C(0, r1), (v - z)⁻¹) = 0 := by
    have hne : ∀ v ∈ closedBall (0 : ℂ) r1, v - z ≠ 0 := by
      intro v hv e
      rw [sub_eq_zero] at e
      rw [mem_closedBall_zero_iff, e] at hv
      exact absurd hv (not_le.2 h2)
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr1.le countable_empty
      (ContinuousOn.inv₀ (by fun_prop) hne) fun v hv => ?_
    exact DifferentiableAt.inv (by fun_prop) (hne v (ball_subset_closedBall hv.1))
  rw [hsplit r2 (h1.trans_le h12) h4 h3.ne', hsplit r1 h1 (h2.trans (h3.trans h4)) h2.ne, c1, c2, hGeq]
  ring

variable (hout : ∀ t < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t < ‖h z‖)

include hd hb in
lemma open_image {s : Set ℂ} (ha0 : 0 ≤ a) (hs : s ⊆ ann a 1) (ho : IsOpen s) : IsOpen (h '' s) := by
  rcases (hd.analyticOnNhd (isOpen_ann _ _)).is_constant_or_isOpen (preconnected_ann ha0) with ⟨c, hc⟩ | hop
  · rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    exfalso
    obtain ⟨w, hw, hwz⟩ : ∃ w ∈ s, w ≠ z := by
      obtain ⟨ε, hε, hb'⟩ := Metric.isOpen_iff.1 ho z hz
      refine ⟨z + (ε / 2 : ℝ), hb' ?_, fun e => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [add_eq_left, Complex.ofReal_eq_zero] at e
        linarith
    exact hwz (hb.injOn (hs hw) (hs hz) ((hc _ (hs hw)).trans (hc _ (hs hz)).symm))
  · exact hop s hs ho

include ha ha1 hd hb hout in
lemma wind_outer {r : ℝ} (h1 : a < r) (h2 : r < 1) {z : ℂ} (hz : z ∈ ann a 1) (hzr : r < ‖z‖) :
    wind h (h z) r = 0 := by
  have hr0 : 0 < r := ha.trans h1
  have hsub := sphere_sub h1 h2
  have hne : (sphere (0 : ℂ) r).Nonempty := NormedSpace.sphere_nonempty.2 hr0.le
  obtain ⟨v0, hv0, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hne
    ((hd.continuousOn.mono hsub).norm)
  set t := ‖h v0‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t < 1 := mem_ball_zero_iff.1 (hb.mapsTo (hsub hv0)).1
  have hosub : ann r 1 ⊆ ann a 1 := fun v hv => ⟨h1.trans hv.1, hv.2⟩
  set O := h '' ann r 1 ∪ {w : ℂ | t < ‖w‖} with hO
  have hOo : IsOpen O :=
    (open_image hd hb ha.le hosub (isOpen_ann _ _)).union (isOpen_lt continuous_const continuous_norm)
  have hOp : IsPreconnected O := by
    obtain ⟨ρ, hρ, hρt⟩ := hout t ht1
    obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt h2 (max_lt hρ h2))
    have hs0 : 0 < s := hr0.trans (lt_of_le_of_lt (le_max_left _ _) hs1)
    have hsmem : (s : ℂ) ∈ ann r 1 := by
      simp only [ann, mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hs1, hs2⟩
    have hsρ : ρ < ‖(s : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hs1
    refine IsPreconnected.union (h s) ⟨s, hsmem, rfl⟩ (hρt s (hosub hsmem) hsρ) ?_ (preconnected_outside ht0)
    exact (preconnected_ann hr0.le).image _ (hd.continuousOn.mono hosub)
  have hOΓ : ∀ w ∈ O, w ∉ h '' sphere 0 r := by
    rintro w (⟨v, hv, rfl⟩ | hw) ⟨u, hu, e⟩
    · have := hb.injOn (hsub hu) (hosub hv) e
      rw [mem_sphere_zero_iff_norm, this] at hu
      exact absurd hv.1 (by rw [hu]; exact lt_irrefl _)
    · have h3 : ‖h u‖ ≤ t := hmax hu
      rw [e] at h3
      exact absurd hw (not_lt.2 h3)
  have hder : ∀ w ∈ O, HasDerivAt (fun w => wind h w r) 0 w := fun w hw =>
    (hasDerivAt_const w (wind h w r)).congr_of_eventuallyEq (wind_locConst ha hd h1 h2 (hOΓ w hw))
  have h2O : (2 : ℂ) ∈ O := by
    refine Or.inr ?_
    show t < ‖(2 : ℂ)‖
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hzO : h z ∈ O := Or.inl ⟨z, ⟨hzr, hz.2⟩, rfl⟩
  have := hOo.is_const_of_deriv_eq_zero hOp
    (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hder w hw).deriv)
    hzO h2O
  rw [this]
  exact wind_two ha hd hb h1 h2

include ha ha1 hd hb hout in
lemma wind_inner {r : ℝ} (h1 : a < r) (h2 : r < 1) {z : ℂ} (hz : z ∈ ann a 1) (hzr : ‖z‖ < r) :
    wind h (h z) r = 2 * π * I := by
  obtain ⟨r1, hr1a, hr1z⟩ := exists_between hz.1
  have h3 := wind_jump ha hd hb hz hr1a hr1z hzr h2
  rw [wind_outer ha ha1 hd hb hout hr1a (hr1z.trans hz.2) hz hr1z, sub_zero] at h3
  exact h3

variable (hin : ∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (h z) K < ε)
  (hKne : K.Nonempty) (hKc : IsPreconnected K) (hKD : K ⊆ ball 0 1)

include ha ha1 hK hd hb hout hin hKne hKc in
lemma wind_hull {r : ℝ} (h1 : a < r) (h2 : r < 1) {k : ℂ} (hk : k ∈ K) :
    wind h k r = 2 * π * I := by
  have hr0 : 0 < r := ha.trans h1
  have hsub := sphere_sub h1 h2
  have hΓ : IsCompact (h '' sphere 0 r) := (isCompact_sphere _ _).image_of_continuousOn (hd.continuousOn.mono hsub)
  have hKΓ : K ⊆ (h '' sphere 0 r)ᶜ := by
    rintro x hx ⟨v, hv, e⟩
    exact (hb.mapsTo (hsub hv)).2 (e ▸ hx)
  have hisub : ann a r ⊆ ann a 1 := fun v hv => ⟨hv.1, hv.2.trans h2⟩
  have hiΓ : h '' ann a r ⊆ (h '' sphere 0 r)ᶜ := by
    rintro x ⟨v, hv, rfl⟩ ⟨u, hu, e⟩
    have := hb.injOn (hsub hu) (hisub hv) e
    rw [mem_sphere_zero_iff_norm, this] at hu
    exact absurd hv.2 (by rw [hu]; exact lt_irrefl _)
  -- a point of `K` that the inner ring accumulates at
  have hseq : ∀ n : ℕ, ∃ v ∈ ann a r, infDist (h v) K < 1 / (n + 1) := by
    intro n
    obtain ⟨ρ, hρ, hρd⟩ := hin (1 / (n + 1)) Nat.one_div_pos_of_nat
    obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min hρ (lt_min h1 ha1))
    have hs0 : 0 < s := ha.trans hs1
    have hn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have hsr : s < r := hs2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hmem : (s : ℂ) ∈ ann a r := by
      simp only [ann, mem_setOf_eq, hn]; exact ⟨hs1, hsr⟩
    exact ⟨s, hmem, hρd s (hisub hmem) (by rw [hn]; exact hs2.trans_le (min_le_left _ _))⟩
  choose v hv hvd using hseq
  obtain ⟨x, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n => h (v n))
    fun n => ball_subset_closedBall (hb.mapsTo (hisub (hv n))).1
  have hxK : x ∈ K := by
    have h3 : Tendsto (fun n => infDist (h (v (φ n))) K) atTop (𝓝 (infDist x K)) :=
      ((continuous_infDist_pt K).tendsto x).comp hlim
    have h4 : Tendsto (fun n => infDist (h (v (φ n))) K) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => infDist_nonneg) (fun n => (hvd (φ n)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
    exact (hK.isClosed.mem_iff_infDist_zero hKne).2 (tendsto_nhds_unique h3 h4)
  have hxcl : x ∈ closure (h '' ann a r) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨_, hv (φ n), rfl⟩)
  have hins : IsPreconnected (insert x (h '' ann a r)) :=
    ((preconnected_ann ha.le).image _ (hd.continuousOn.mono hisub)).subset_closure (subset_insert _ _)
      (insert_subset hxcl subset_closure)
  have hU : IsPreconnected (K ∪ insert x (h '' ann a r)) :=
    hKc.union x hxK (mem_insert _ _) hins
  have hUΓ : K ∪ insert x (h '' ann a r) ⊆ (h '' sphere 0 r)ᶜ :=
    union_subset hKΓ (insert_subset (hKΓ hxK) hiΓ)
  set C := connectedComponentIn (h '' sphere 0 r)ᶜ k with hC
  have hCo : IsOpen C := hΓ.isClosed.isOpen_compl.connectedComponentIn
  have hUC : K ∪ insert x (h '' ann a r) ⊆ C := hU.subset_connectedComponentIn (Or.inl hk) hUΓ
  have hder : ∀ w ∈ C, HasDerivAt (fun w => wind h w r) 0 w := fun w hw =>
    (hasDerivAt_const w (wind h w r)).congr_of_eventuallyEq
      (wind_locConst ha hd h1 h2 (connectedComponentIn_subset _ _ hw))
  have h5 := hCo.is_const_of_deriv_eq_zero isPreconnected_connectedComponentIn
    (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hder w hw).deriv)
    (hUC (Or.inl hk)) (hUC (Or.inr (mem_insert_of_mem _ ⟨v 0, hv 0, rfl⟩)))
  rw [h5]
  exact wind_inner ha ha1 hd hb hout h1 h2 (hisub (hv 0)) (hv 0).2

include ha hd in
lemma circle_cont {r : ℝ} (h1 : a < r) (h2 : r < 1) : Continuous (fun θ => h (circleMap 0 r θ)) :=
  hd.continuousOn.comp_continuous (continuous_circleMap _ _) fun θ =>
    sphere_sub h1 h2 (circleMap_mem_sphere _ (ha.trans h1).le _)

/-- Derivative of the logarithm of the modulus of a complex curve. -/
lemma hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun y => Real.log ‖f y‖) (f' / f x).re x := by
  have h1 := (hf.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).div_const 2
  have e : (fun y => Real.log (‖f y‖ ^ 2) / 2) = fun y => Real.log ‖f y‖ := by
    funext y
    rw [Real.log_pow]
    push_cast
    ring
  rw [e] at h1
  refine h1.congr_deriv ?_
  rw [Complex.inner, Complex.div_re, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

include ha hd hb hout in
/-- The mean of the kernel over the image circles is `-log r`. -/
lemma mean_eq {w : ℂ} (hw : ‖w‖ < 1) {r0 : ℝ} (hr0 : a ≤ r0)
    (hwind : ∀ r, r0 < r → r < 1 → wind h w r = 2 * π * I)
    (hmiss : ∀ r, r0 < r → r < 1 → w ∉ h '' sphere 0 r) {r : ℝ} (h1 : r0 < r) (h2 : r < 1) :
    ∫ θ in (0 : ℝ)..2 * π, gk w (h (circleMap 0 r θ)) = 2 * π * (-Real.log r) := by
  set F := fun r : ℝ => (∫ θ in (0 : ℝ)..2 * π, gk w (h (circleMap 0 r θ))) + 2 * π * Real.log r with hF
  have hmem : ∀ s, a < s → s < 1 → ∀ θ, circleMap 0 s θ ∈ sphere (0 : ℂ) s := fun s hs _ θ =>
    circleMap_mem_sphere _ (ha.trans hs).le _
  have hin1 : ∀ s, a < s → s < 1 → ∀ θ, ‖h (circleMap 0 s θ)‖ < 1 := fun s hs hs1 θ =>
    mem_ball_zero_iff.1 (hb.mapsTo (sphere_sub hs hs1 (hmem s hs hs1 θ))).1
  have hne : ∀ s, r0 < s → s < 1 → ∀ θ, h (circleMap 0 s θ) ≠ w := fun s hs hs1 θ e =>
    hmiss s hs hs1 ⟨_, hmem s (hr0.trans_lt hs) hs1 θ, e⟩
  have hn1 : ∀ x : ℂ, ‖x‖ < 1 → 1 - conj w * x ≠ 0 := by
    intro x hx e
    have := one_sub_pos hx hw
    rw [mul_comm] at e
    rw [e, norm_zero] at this
    exact lt_irrefl _ this
  have hgk : ∀ x : ℂ, ‖x‖ < 1 → x ≠ w → gk w x = Real.log ‖1 - conj w * x‖ - Real.log ‖x - w‖ := by
    intro x hx hxw
    rw [gk_eq_sub hw hx hxw.symm, norm_one_sub_comm w x, mul_comm x, norm_sub_rev w x]
  have hderiv : ∀ s ∈ Ioo r0 1, HasDerivAt F 0 s := by
    intro s hs
    have hsa : a < s := hr0.trans_lt hs.1
    have hs0 : 0 < s := ha.trans hsa
    obtain ⟨s1, hs1a, hs1b⟩ := exists_between hs.1
    obtain ⟨s2, hs2a, hs2b⟩ := exists_between hs.2
    have hs1r : a < s1 := hr0.trans_lt hs1a
    have hIcc : ∀ x ∈ Icc s1 s2, r0 < x ∧ x < 1 := fun x hx =>
      ⟨hs1a.trans_le hx.1, hx.2.trans_lt hs2b⟩
    set A := fun (x θ : ℝ) => -(conj w * (deriv h (circleMap 0 x θ) * circleMap 0 1 θ))
      / (1 - conj w * h (circleMap 0 x θ)) with hA
    set B := fun (x θ : ℝ) => (deriv h (circleMap 0 x θ) * circleMap 0 1 θ)
      / (h (circleMap 0 x θ) - w) with hB
    have hcirc : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
      unfold circleMap; fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) (ann a 1) := by
      rintro p ⟨hp, -⟩
      have h3 := hIcc p.1 hp
      exact sphere_sub (hr0.trans_lt h3.1) h3.2 (hmem _ (hr0.trans_lt h3.1) h3.2 _)
    have c1 : ContinuousOn (fun p : ℝ × ℝ => h (circleMap 0 p.1 p.2)) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      hd.continuousOn.comp hcirc.continuousOn hmaps
    have c2 : ContinuousOn (fun p : ℝ × ℝ => deriv h (circleMap 0 p.1 p.2)) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      (deriv_cont hd).comp hcirc.continuousOn hmaps
    have c3 : ContinuousOn (fun p : ℝ × ℝ => circleMap 0 1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      ((continuous_circleMap _ _).comp continuous_snd).continuousOn
    have cA : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      ((continuousOn_const.mul (c2.mul c3)).neg).div (continuousOn_const.sub (continuousOn_const.mul c1))
        fun p hp => hn1 _ (hin1 _ (hr0.trans_lt (hIcc p.1 hp.1).1) (hIcc p.1 hp.1).2 _)
    have cB : ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      (c2.mul c3).div (c1.sub continuousOn_const)
        fun p hp => sub_ne_zero.2 (hne _ (hIcc p.1 hp.1).1 (hIcc p.1 hp.1).2 _)
    have cD : ContinuousOn (fun p : ℝ × ℝ => (A p.1 p.2 - B p.1 p.2).re) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      Complex.continuous_re.comp_continuousOn (cA.sub cB)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn cD
    have hsl : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) →
        ∀ x ∈ Icc s1 s2, ContinuousOn (f x) (uIcc 0 (2 * π)) := fun hf x hx =>
      hf.comp (f := fun θ => (x, θ)) (by fun_prop) fun θ hθ => ⟨hx, hθ⟩
    have cG : ContinuousOn (fun p : ℝ × ℝ => gk w (h (circleMap 0 p.1 p.2))) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) := by
      intro p hp
      have h3 := hIcc p.1 hp.1
      have h4 : ContinuousAt (fun q : ℂ × ℂ => gk q.1 q.2) (w, h (circleMap 0 p.1 p.2)) :=
        gk_contAt hw (hin1 _ (hr0.trans_lt h3.1) h3.2 _) (Ne.symm (hne _ h3.1 h3.2 _))
      exact h4.comp_continuousWithinAt (f := fun p : ℝ × ℝ => (w, h (circleMap 0 p.1 p.2)))
        (continuousWithinAt_const.prodMk (c1 p hp))
    have hsIcc : s ∈ Icc s1 s2 := ⟨hs1b.le, hs2a.le⟩
    have hnbhd : Ioo s1 s2 ∈ 𝓝 s := Ioo_mem_nhds hs1b hs2a
    have hD1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x θ => gk w (h (circleMap 0 x θ))) (F' := fun x θ => (A x θ - B x θ).re)
      (bound := fun _ => C) (μ := volume) (a := 0) (b := 2 * π) hnbhd
      (by
        filter_upwards [hnbhd] with x hx
        exact ((hsl (f := fun x θ => gk w (h (circleMap 0 x θ))) cG x (Ioo_subset_Icc_self hx)).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
      ((hsl (f := fun x θ => gk w (h (circleMap 0 x θ))) cG s hsIcc).intervalIntegrable)
      (((hsl (f := fun x θ => (A x θ - B x θ).re) cD s hsIcc).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun θ hθ x hx => hC (x, θ) ⟨Ioo_subset_Icc_self hx, uIoc_subset_uIcc hθ⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ x hx => by
        have h3 := hIcc x (Ioo_subset_Icc_self hx)
        have hxa : a < x := hr0.trans_lt h3.1
        have hc : HasDerivAt (fun x : ℝ => circleMap 0 x θ) (circleMap 0 1 θ) x := by
          have : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.exp (θ * I)) (Complex.exp (θ * I)) x := by
            simpa using (hasDerivAt_id x).ofReal_comp.mul_const (Complex.exp (θ * I))
          simpa [circleMap] using this
        have hz := sphere_sub hxa h3.2 (hmem _ hxa h3.2 θ)
        have hf : HasDerivAt (fun x : ℝ => h (circleMap 0 x θ))
            (deriv h (circleMap 0 x θ) * circleMap 0 1 θ) x :=
          HasDerivAt.comp x (hasDerivAt_h hd hz) hc
        have hx1 := hin1 x hxa h3.2 θ
        have l1 : HasDerivAt (fun x : ℝ => Real.log ‖1 - conj w * h (circleMap 0 x θ)‖) (A x θ).re x := by
          have := ((hf.const_mul (conj w)).const_sub 1)
          exact hasDerivAt_log_norm this (hn1 _ hx1)
        have l2 : HasDerivAt (fun x : ℝ => Real.log ‖h (circleMap 0 x θ) - w‖) (B x θ).re x :=
          hasDerivAt_log_norm (hf.sub_const w) (sub_ne_zero.2 (hne _ h3.1 h3.2 _))
        rw [Complex.sub_re]
        refine (l1.sub l2).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have h5 := hIcc y (Ioo_subset_Icc_self hy)
        exact hgk _ (hin1 y (hr0.trans_lt h5.1) h5.2 θ) (hne _ h5.1 h5.2 θ))).2
    have hD2 : HasDerivAt (fun x => 2 * π * Real.log x) (2 * π * s⁻¹) s :=
      (Real.hasDerivAt_log hs0.ne').const_mul _
    refine (hD1.add hD2).congr_deriv ?_
    have iA : IntervalIntegrable (A s) volume 0 (2 * π) :=
      (cA.comp (f := fun θ => (s, θ)) (by fun_prop) fun θ hθ => ⟨hsIcc, hθ⟩).intervalIntegrable
    have iB : IntervalIntegrable (B s) volume 0 (2 * π) :=
      (cB.comp (f := fun θ => (s, θ)) (by fun_prop) fun θ hθ => ⟨hsIcc, hθ⟩).intervalIntegrable
    have hre : ∫ θ in (0 : ℝ)..2 * π, (A s θ - B s θ).re
        = ((∫ θ in (0 : ℝ)..2 * π, A s θ) - ∫ θ in (0 : ℝ)..2 * π, B s θ).re := by
      rw [← intervalIntegral.integral_sub iA iB]
      exact Complex.reCLM.intervalIntegral_comp_comm (iA.sub iB)
    have hcirc' : ∀ f : ℂ → ℂ, (∮ z in C(0, s), f z)
        = (s * I) * ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 s θ) * circleMap 0 1 θ := by
      intro f
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [deriv_circleMap, smul_eq_mul]
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
      ring
    have hsI : (s : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hs0.ne') Complex.I_ne_zero
    have IA : ∫ θ in (0 : ℝ)..2 * π, A s θ = 0 := by
      have h0 : (∮ z in C(0, s), -(conj w * deriv h z) / (1 - conj w * h z)) = 0 := by
        refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
          (f := fun z => Complex.log (1 - conj w * h z)) hs0.le fun z hz => ?_
        have hza := sphere_sub hsa hs.2 hz
        have hx1 : ‖h z‖ < 1 := mem_ball_zero_iff.1 (hb.mapsTo hza).1
        have hsl' : 1 - conj w * h z ∈ slitPlane := by
          refine Or.inl ?_
          have h3 : ‖conj w * h z‖ < 1 := by
            rw [norm_mul, Complex.norm_conj]
            exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hw hx1.le
          have h4 := (Complex.re_le_norm (conj w * h z)).trans_lt h3
          rw [Complex.sub_re, Complex.one_re]
          linarith
        have hq : HasDerivAt (fun z => 1 - conj w * h z) (-(conj w * deriv h z)) z :=
          ((hasDerivAt_h hd hza).const_mul (conj w)).const_sub 1
        exact (hq.clog hsl').hasDerivWithinAt
      rw [hcirc'] at h0
      have h1' := (mul_eq_zero.1 h0).resolve_left hsI
      rw [← h1']
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hA]
      ring
    have IB : ∫ θ in (0 : ℝ)..2 * π, B s θ = 2 * π * s⁻¹ := by
      have h0 := hwind s hs.1 hs.2
      rw [wind, hcirc'] at h0
      have h3 : (∫ θ in (0 : ℝ)..2 * π, deriv h (circleMap 0 s θ) / (h (circleMap 0 s θ) - w) * circleMap 0 1 θ)
          = ∫ θ in (0 : ℝ)..2 * π, B s θ := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [hB]
        ring
      rw [h3] at h0
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      refine mul_left_cancel₀ hsI (h0.trans ?_)
      push_cast
      field_simp
    rw [hre, IA, IB, zero_sub, Complex.neg_re,
      show (2 * (π : ℂ) * ((s⁻¹ : ℝ) : ℂ)) = ((2 * π * s⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    ring
  have hconst : ∀ x ∈ Ioo r0 1, F x = F r := fun x hx =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hderiv y hy).deriv)
      hx ⟨h1, h2⟩
  have hF0 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have l1 : Tendsto (fun x : ℝ => 2 * π * Real.log x) (𝓝[<] 1) (𝓝 0) := by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.const_mul (2 * π))
      rw [Real.log_one, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun x => ∫ θ in (0 : ℝ)..2 * π, gk w (h (circleMap 0 x θ))) (𝓝[<] 1) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set d := (1 - ‖w‖) / 2 with hd'
      have hd0 : 0 < d := by rw [hd']; linarith
      set c := ε / (4 * π) with hc
      have hc0 : 0 < c := by positivity
      have e1 : ∀ᶠ t : ℝ in 𝓝 1, (1 - t ^ 2) / (2 * d ^ 2) < c ∧ ‖w‖ + d < t := by
        have c4 : Continuous (fun t : ℝ => (1 - t ^ 2) / (2 * d ^ 2)) := by fun_prop
        exact (c4.continuousAt.eventually (gt_mem_nhds (by simpa using hc0))).and
          (lt_mem_nhds (by linarith [show ‖w‖ + d = (1 + ‖w‖) / 2 by rw [hd']; ring]))
      obtain ⟨t0, ht0, ht⟩ := Metric.eventually_nhds_iff.1 e1
      set t := max (1 - t0 / 2) 0 with htdef
      have ht1 : t < 1 := max_lt (by linarith) one_pos
      obtain ⟨ρ, hρ, hρt⟩ := hout t ht1
      have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (max ρ (max r0 0)) 1 := by
        have : max ρ (max r0 0) < 1 := max_lt hρ (max_lt (h1.trans h2) one_pos)
        exact Ioo_mem_nhdsLT this
      filter_upwards [hev] with x hx
      have hx0 : r0 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx.1
      have hxp : 0 < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx.1
      have hxa : a < x := hr0.trans_lt hx0
      have hb' : ∀ θ, ‖gk w (h (circleMap 0 x θ))‖ ≤ c := by
        intro θ
        set v := h (circleMap 0 x θ) with hv
        have hv1 : ‖v‖ < 1 := hin1 x hxa hx.2 θ
        have hvt : t < ‖v‖ := by
          refine hρt _ (sphere_sub hxa hx.2 (hmem x hxa hx.2 θ)) ?_
          rw [norm_circleMap_zero, abs_of_pos hxp]
          exact lt_of_le_of_lt (le_max_left _ _) hx.1
        have h3 := ht (y := ‖v‖) (by
          rw [Real.dist_eq, abs_lt]
          have := le_max_left (1 - t0 / 2) (0 : ℝ)
          constructor <;> linarith)
        have hwv : w ≠ v := Ne.symm (hne x hx0 hx.2 θ)
        have hdist : d ≤ ‖w - v‖ := by
          have := norm_sub_norm_le v w
          rw [norm_sub_rev]
          linarith [h3.2]
        rw [Real.norm_of_nonneg (gk_nonneg hw hv1)]
        refine (gk_le hw hv1 hwv).trans (le_of_lt (lt_of_le_of_lt ?_ h3.1))
        have h5 : 0 ≤ 1 - ‖v‖ ^ 2 := by
          have := pow_le_one₀ (n := 2) (norm_nonneg v) hv1.le
          linarith
        have h6 : 1 - ‖w‖ ^ 2 ≤ 1 := by
          have := sq_nonneg ‖w‖
          linarith
        exact div_le_div₀ h5 (mul_le_of_le_one_left h5 h6) (by positivity)
          (by have := pow_le_pow_left₀ hd0.le hdist 2; linarith)
      have h7 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
        (C := c) (f := fun θ => gk w (h (circleMap 0 x θ))) fun θ _ => hb' θ
      rw [dist_zero_right]
      refine h7.trans_lt ?_
      rw [sub_zero, abs_of_pos Real.two_pi_pos, hc]
      have h8 : ε / (4 * π) * (2 * π) = ε / 2 := by
        field_simp
        ring
      rw [h8]
      linarith
    simpa [hF] using l2.add l1
  have hF1 : Tendsto F (𝓝[<] 1) (𝓝 (F r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (h1.trans h2)] with x hx
    exact (hconst x hx).symm
  have h3 : F r = 0 := tendsto_nhds_unique hF1 hF0
  simp only [hF] at h3
  linarith

end Ring

/-! ### The image circles as measures -/

noncomputable def arc : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

instance : IsProbabilityMeasure arc := by
  constructor
  rw [arc, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top]

noncomputable def circ (h : ℂ → ℂ) (r : ℝ) : Measure ℂ := arc.map fun θ => h (circleMap 0 r θ)

lemma integral_arc (f : ℝ → ℝ) : ∫ θ, f θ ∂arc = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ := by
  rw [arc, integral_smul_measure, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]

section Main
variable {a : ℝ} {K : Set ℂ} {h : ℂ → ℂ} (ha : 0 < a) (ha1 : a < 1) (hK : IsCompact K)
  (hd : DifferentiableOn ℂ h (ann a 1)) (hb : BijOn h (ann a 1) (ball 0 1 \ K))
  (hout : ∀ t < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t < ‖h z‖)
  (hin : ∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (h z) K < ε)
  (hKne : K.Nonempty) (hKc : IsPreconnected K) (hKD : K ⊆ ball 0 1)

include ha hd in
lemma circ_prob {r : ℝ} (h1 : a < r) (h2 : r < 1) : IsProbabilityMeasure (circ h r) :=
  (Measure.isProbabilityMeasure_map_iff (circle_cont ha hd h1 h2).measurable.aemeasurable).2 inferInstance

include ha hd hb in
lemma circ_ae {r : ℝ} (h1 : a < r) (h2 : r < 1) {P : ℂ → Prop} (hP : MeasurableSet {x | P x})
    (hh : ∀ z ∈ sphere (0 : ℂ) r, P (h z)) : ∀ᵐ x ∂circ h r, P x := by
  rw [circ, ae_map_iff (circle_cont ha hd h1 h2).measurable.aemeasurable hP]
  exact ae_of_all _ fun θ => hh _ (circleMap_mem_sphere _ (ha.trans h1).le _)

include ha hd hb hout in
lemma pot_circ {w : ℂ} (hw : ‖w‖ < 1) {r0 : ℝ} (hr0 : a ≤ r0)
    (hwind : ∀ r, r0 < r → r < 1 → wind h w r = 2 * π * I)
    (hmiss : ∀ r, r0 < r → r < 1 → w ∉ h '' sphere 0 r) {r : ℝ} (h1 : r0 < r) (h2 : r < 1) :
    pot (circ h r) w = ENNReal.ofReal (-Real.log r) := by
  have hra : a < r := hr0.trans_lt h1
  have hmem : ∀ θ, circleMap 0 r θ ∈ sphere (0 : ℂ) r := fun θ => circleMap_mem_sphere _ (ha.trans hra).le _
  have hv1 : ∀ θ, ‖h (circleMap 0 r θ)‖ < 1 := fun θ =>
    mem_ball_zero_iff.1 (hb.mapsTo (sphere_sub hra h2 (hmem θ))).1
  have hvw : ∀ θ, w ≠ h (circleMap 0 r θ) := fun θ e => hmiss r h1 h2 ⟨_, hmem θ, e.symm⟩
  have hc : Continuous (fun θ => gk w (h (circleMap 0 r θ))) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have h4 : ContinuousAt (fun q : ℂ × ℂ => gk q.1 q.2) (w, h (circleMap 0 r θ)) :=
      gk_contAt hw (hv1 θ) (hvw θ)
    exact h4.comp (f := fun θ => (w, h (circleMap 0 r θ)))
      (continuousAt_const.prodMk (circle_cont ha hd hra h2).continuousAt)
  have hfin : IsFiniteMeasure arc := inferInstance
  have hi : Integrable (fun θ => gk w (h (circleMap 0 r θ))) arc := by
    rw [arc]
    exact Integrable.smul_measure (hc.integrableOn_Ioc) (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne')
  unfold pot circ
  rw [lintegral_map (f := fun y => kk w y) (kk_meas.comp measurable_prodMk_left)
    (circle_cont ha hd hra h2).measurable]
  have e : ∀ θ, kk w (h (circleMap 0 r θ)) = ENNReal.ofReal (gk w (h (circleMap 0 r θ))) := fun θ =>
    if_neg (hvw θ)
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun θ => gk_nonneg hw (hv1 θ)),
    integral_arc, mean_eq ha hd hb hout hw hr0 hwind hmiss h1 h2, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

include ha ha1 hK hd hb hout hin hKne hKc hKD in
lemma pot_circ_hull {r : ℝ} (h1 : a < r) (h2 : r < 1) {k : ℂ} (hk : k ∈ K) :
    pot (circ h r) k = ENNReal.ofReal (-Real.log r) := by
  refine pot_circ ha hd hb hout (mem_ball_zero_iff.1 (hKD hk)) le_rfl
    (fun s hs hs1 => wind_hull ha ha1 hK hd hb hout hin hKne hKc hs hs1 hk)
    (fun s hs hs1 => ?_) h1 h2
  rintro ⟨z, hz, e⟩
  exact (hb.mapsTo (sphere_sub hs hs1 hz)).2 (e ▸ hk)

include ha ha1 hd hb hout in
lemma pot_circ_inner {r : ℝ} (h2 : r < 1) {z : ℂ} (hz : z ∈ ann a 1) (hzr : ‖z‖ < r) :
    pot (circ h r) (h z) = ENNReal.ofReal (-Real.log r) := by
  refine pot_circ ha hd hb hout (mem_ball_zero_iff.1 (hb.mapsTo hz).1) hz.1.le
    (fun s hs hs1 => wind_inner ha ha1 hd hb hout (hz.1.trans hs) hs1 hz hs)
    (fun s hs hs1 => ?_) hzr h2
  rintro ⟨u, hu, e⟩
  have := hb.injOn (sphere_sub (hz.1.trans hs) hs1 hu) hz e
  rw [mem_sphere_zero_iff_norm, this] at hu
  exact absurd hs (by rw [hu]; exact lt_irrefl _)

include ha ha1 hd hb hout in
lemma en_circ {r : ℝ} (h1 : a < r) (h2 : r < 1) : en (circ h r) ≤ ENNReal.ofReal (-Real.log r) := by
  have hp := circ_prob (h := h) ha hd h1 h2
  have hsupp : ∀ᵐ y ∂circ h r, y ∈ ball (0 : ℂ) 1 :=
    circ_ae ha hd hb h1 h2 measurableSet_ball fun z hz => (hb.mapsTo (sphere_sub h1 h2 hz)).1
  have hbd : ∀ᵐ x ∂circ h r, pot (circ h r) x ≤ ENNReal.ofReal (-Real.log r) := by
    refine circ_ae ha hd hb h1 h2 (measurableSet_le (pot_meas _) measurable_const) fun z hz => ?_
    have hza := sphere_sub h1 h2 hz
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.1 hz
    by_contra hcon
    rw [not_le] at hcon
    have hev := pot_lsc _ hsupp (hb.mapsTo hza).1 hcon
    have hc : ContinuousAt (fun t : ℝ => h (t * z)) 1 := by
      have h3 : ContinuousAt h (((1 : ℝ) : ℂ) * z) := by
        rw [Complex.ofReal_one, one_mul]
        exact (hasDerivAt_h hd hza).continuousAt
      exact h3.comp (f := fun t : ℝ => (t : ℂ) * z) (by fun_prop)
    have h4 : ∀ᶠ t : ℝ in 𝓝 1, ENNReal.ofReal (-Real.log r) < pot (circ h r) (h (t * z)) := by
      have h5 : Tendsto (fun t : ℝ => h (t * z)) (𝓝 1) (𝓝 (h z)) := by
        have := hc.tendsto
        rwa [Complex.ofReal_one, one_mul] at this
      exact h5.eventually hev
    have h6 : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (a / r) 1 :=
      Ioo_mem_nhdsLT ((div_lt_one (ha.trans h1)).2 h1)
    obtain ⟨t, ht1, ht2⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and h6).exists
    have ht0 : 0 < t := lt_trans (div_pos ha (ha.trans h1)) ht2.1
    have hn : ‖(t : ℂ) * z‖ = t * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hzr]
    have htr : t * r < r := mul_lt_of_lt_one_left (ha.trans h1) ht2.2
    have hmem : (t : ℂ) * z ∈ ann a 1 := by
      refine ⟨?_, ?_⟩
      · rw [hn]; exact (div_lt_iff₀ (ha.trans h1)).1 ht2.1
      · rw [hn]; exact htr.trans h2
    rw [pot_circ_inner ha ha1 hd hb hout h2 hmem (hn ▸ htr)] at ht1
    exact lt_irrefl _ ht1
  unfold en
  refine (lintegral_mono_ae hbd).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

end Main

/-! ### Measures on a compact part of the disk -/

section Compact
variable {L : Set ℂ} (hL : IsCompact L) (hLD : L ⊆ ball 0 1)

lemma map_val_supp (l : Measure L) (hL : IsCompact L) : (l.map Subtype.val) Lᶜ = 0 := by
  rw [Measure.map_apply measurable_subtype_coe hL.measurableSet.compl]
  have : (Subtype.val : L → ℂ) ⁻¹' Lᶜ = ∅ := by
    ext x; simp [x.2]
  rw [this, measure_empty]

include hL hLD in
lemma en_lsc : LowerSemicontinuous fun l : ProbabilityMeasure L => en ((l : Measure L).map Subtype.val) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  set k : L × L → ℝ≥0∞ := fun p => kk p.1 p.2 with hk
  have hkc : Continuous k := by
    have h1 : Continuous (fun p : L × L => ((p.1 : ℂ), (p.2 : ℂ))) := by fun_prop
    exact kk_cont.comp_continuous h1 fun p => ⟨hLD p.1.2, hLD p.2.2⟩
  have hmin : ∀ n : ℕ, Continuous fun p => (min (k p) n).toNNReal := by
    intro n
    refine ENNReal.continuousOn_toNNReal.comp_continuous (hkc.min continuous_const) fun p => ?_
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  set f : ℕ → BoundedContinuousFunction (L × L) ℝ≥0 := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨_, hmin n⟩ with hf
  have hfk : ∀ n p, (f n p : ℝ≥0∞) = min (k p) n := fun n p =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
  have hcont : ∀ n, Continuous fun l : ProbabilityMeasure L =>
      ∫⁻ p, (f n p : ℝ≥0∞) ∂((l : Measure L).prod (l : Measure L)) := by
    intro n
    rw [continuous_iff_continuousAt]
    intro l
    have h1 : Continuous fun l : ProbabilityMeasure L => l.prod l :=
      ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
    have h2 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 (h1.tendsto l)) (f n)
    simp only [ProbabilityMeasure.toMeasure_prod] at h2
    exact h2
  have heq : (fun l : ProbabilityMeasure L => en ((l : Measure L).map Subtype.val))
      = fun l : ProbabilityMeasure L => ⨆ n : ℕ, ∫⁻ p, (f n p : ℝ≥0∞) ∂((l : Measure L).prod (l : Measure L)) := by
    funext l
    have h1 : en ((l : Measure L).map Subtype.val) = ∫⁻ p, k p ∂((l : Measure L).prod (l : Measure L)) := by
      rw [lintegral_prod _ hkc.measurable.aemeasurable]
      unfold en
      rw [lintegral_map (pot_meas _) measurable_subtype_coe]
      refine lintegral_congr fun x => ?_
      unfold pot
      rw [lintegral_map (f := fun y => kk x y) (kk_meas.comp measurable_prodMk_left) measurable_subtype_coe]
    have h2 : ∀ p, k p = ⨆ n : ℕ, (f n p : ℝ≥0∞) := by
      intro p
      simp only [hfk]
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [h1]
    simp only [h2]
    refine lintegral_iSup (fun n => ((f n).continuous.measurable).coe_nnreal_ennreal) fun m n hmn p => ?_
    simp only [hfk]
    exact min_le_min le_rfl (Nat.cast_le.2 hmn)
  rw [heq]
  exact lowerSemicontinuous_iSup fun n => (hcont n).lowerSemicontinuous

end Compact

/-! ### The least energy of a hull in a ring domain of the disk -/

lemma exists_lift {L : Set ℂ} (hL : MeasurableSet L) (l : Measure ℂ) [IsProbabilityMeasure l]
    (hl : ∀ᵐ x ∂l, x ∈ L) : ∃ m : ProbabilityMeasure L, (m : Measure L).map Subtype.val = l := by
  have hmap : (l.comap (Subtype.val : L → ℂ)).map Subtype.val = l := by
    rw [map_comap_subtype_coe hL]
    exact Measure.restrict_eq_self_of_ae_mem hl
  have hcp : IsProbabilityMeasure (l.comap (Subtype.val : L → ℂ)) := by
    constructor
    have h1 := congrArg (fun m : Measure ℂ => m univ) hmap
    simp only [measure_univ] at h1
    rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h1
  exact ⟨⟨_, hcp⟩, hmap⟩

section Final
variable {a : ℝ} {K : Set ℂ} {h : ℂ → ℂ} (ha : 0 < a) (ha1 : a < 1) (hK : IsCompact K)
  (hd : DifferentiableOn ℂ h (ann a 1)) (hb : BijOn h (ann a 1) (ball 0 1 \ K))
  (hout : ∀ t < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t < ‖h z‖)
  (hin : ∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (h z) K < ε)
  (hKne : K.Nonempty) (hKc : IsPreconnected K) (hKD : K ⊆ ball 0 1)

include ha ha1 hK hd hb hout hin hKne hKc hKD in
lemma energy_ge (l : Measure ℂ) (hl : IsProbabilityMeasure l) (hlK : l Kᶜ = 0) :
    ENNReal.ofReal (-Real.log a) ≤ en l := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := hKne.to_subtype
  have : Nonempty (ProbabilityMeasure K) :=
    ⟨⟨Measure.dirac (Classical.arbitrary K), inferInstance⟩⟩
  obtain ⟨m, -, hm⟩ := LowerSemicontinuousOn.exists_isMinOn (s := univ) univ_nonempty isCompact_univ
    ((en_lsc hK hKD).lowerSemicontinuousOn univ)
  set ν := (m : Measure K).map Subtype.val with hν
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  have hνK : ν Kᶜ = 0 := map_val_supp _ hK
  have hmin : ∀ l : Measure ℂ, IsProbabilityMeasure l → l Kᶜ = 0 → en ν ≤ en l := by
    intro l hl hlK
    obtain ⟨m', hm'⟩ := exists_lift hK.measurableSet l (by rw [ae_iff]; exact hlK)
    have h2 : en ν ≤ en ((m' : Measure K).map Subtype.val) := hm (mem_univ m')
    rwa [hm'] at h2
  refine le_trans ?_ (hmin l hl hlK)
  by_cases htop : en ν = ⊤
  · rw [htop]; exact le_top
  have hνae : ∀ᵐ y ∂ν, y ∈ K := by rw [ae_iff]; exact hνK
  have hνD : ∀ᵐ y ∂ν, y ∈ ball (0 : ℂ) 1 := hνae.mono fun y hy => hKD hy
  have hat := no_atom ν htop
  have hge := pot_ge ν hνK hmin htop
  have heq : (fun _ => en ν) =ᵐ[ν] pot ν := by
    refine ae_eq_of_ae_le_of_lintegral_le hge ?_ (pot_meas ν).aemeasurable ?_
    · rw [lintegral_const, measure_univ, mul_one]; exact htop
    · rw [lintegral_const, measure_univ, mul_one]; rfl
  set S := {x | x ∈ K ∧ pot ν x ≤ en ν} with hS
  have hSc : IsCompact S := by
    refine hK.of_isClosed_subset ?_ fun x hx => hx.1
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxK : x ∈ K := closure_minimal (fun y hy => hy.1) hK.isClosed hx
    refine ⟨hxK, not_lt.1 fun hcon => ?_⟩
    have hev := pot_lsc ν hνD (hKD hxK) hcon
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hx _ hev
    exact absurd hy2.2 (not_le.2 hy1)
  have hSD : S ⊆ ball 0 1 := fun x hx => hKD hx.1
  have hνS : ν Sᶜ = 0 := by
    have : ∀ᵐ x ∂ν, x ∈ S := by
      filter_upwards [hνae, heq] with x h1 h2
      exact ⟨h1, h2.symm.le⟩
    exact this
  have hall : ∀ y ∈ ball (0 : ℂ) 1, pot ν y ≤ en ν := fun y hy =>
    pot_le_all ν hSc hSD hνS htop hat (fun x hx => hx.2) hy
  have hr : ∀ r, a < r → r < 1 → ENNReal.ofReal (-Real.log r) ≤ en ν := by
    intro r h1 h2
    have hp := circ_prob (h := h) ha hd h1 h2
    have hsupp : ∀ᵐ y ∂circ h r, y ∈ ball (0 : ℂ) 1 :=
      circ_ae ha hd hb h1 h2 measurableSet_ball fun z hz => (hb.mapsTo (sphere_sub h1 h2 hz)).1
    have e1 : ∫⁻ x, pot ν x ∂circ h r = ENNReal.ofReal (-Real.log r) := by
      rw [mutual_comm]
      have : ∀ᵐ y ∂ν, pot (circ h r) y = ENNReal.ofReal (-Real.log r) :=
        hνae.mono fun y hy => pot_circ_hull ha ha1 hK hd hb hout hin hKne hKc hKD h1 h2 hy
      rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
    rw [← e1]
    refine (lintegral_mono_ae (hsupp.mono fun y hy => hall y hy)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hlim : Tendsto (fun r => ENNReal.ofReal (-Real.log r)) (𝓝[>] a) (𝓝 (ENNReal.ofReal (-Real.log a))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((Real.continuousAt_log ha.ne').tendsto.neg).mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ha1] with r hr'
  exact hr r hr'.1 hr'.2

include ha ha1 hK hd hb hout hin hKne hKD in
lemma energy_attained :
    ∃ l : Measure ℂ, IsProbabilityMeasure l ∧ l Kᶜ = 0 ∧ en l ≤ ENNReal.ofReal (-Real.log a) := by
  obtain ⟨r0, hr0a, hr01⟩ := exists_between ha1
  obtain ⟨k0, hk0, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hk1 : ‖k0‖ < 1 := mem_ball_zero_iff.1 (hKD hk0)
  set ε := (1 - ‖k0‖) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨ρ, hρa, hρ⟩ := hin ε hε0
  obtain ⟨s1, hs1a, hs1⟩ := exists_between (lt_min hρa hr0a)
  set A := closedBall (0 : ℂ) r0 \ ball 0 s1 with hA
  have hs10 : 0 < s1 := ha.trans hs1a
  have hAsub : A ⊆ ann a 1 := by
    rintro z ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff, not_lt] at h2
    exact ⟨hs1a.trans_le h2, h1.trans_lt hr01⟩
  have hAc : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hAne : A.Nonempty := by
    have hn : ‖(s1 : ℂ)‖ = s1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs10.le]
    refine ⟨s1, mem_closedBall_zero_iff.2 ?_, fun h => ?_⟩
    · rw [hn]; exact (hs1.trans_le (min_le_right _ _)).le
    · rw [mem_ball_zero_iff, hn] at h; exact lt_irrefl _ h
  obtain ⟨z1, hz1, hmax1⟩ := hAc.exists_isMaxOn hAne ((hd.continuousOn.mono hAsub).norm)
  set m := max (‖k0‖ + ε) ‖h z1‖ with hm
  have hm1 : m < 1 :=
    max_lt (by rw [hε]; linarith) (mem_ball_zero_iff.1 (hb.mapsTo (hAsub hz1)).1)
  have hmem : ∀ z : ℂ, a < ‖z‖ → ‖z‖ ≤ r0 → ‖h z‖ ≤ m := by
    intro z h1 h2
    have hza : z ∈ ann a 1 := ⟨h1, h2.trans_lt hr01⟩
    by_cases h3 : ‖z‖ < s1
    · have h4 := hρ z hza (h3.trans (hs1.trans_le (min_le_left _ _)))
      obtain ⟨k, hk, hkd⟩ := (infDist_lt_iff hKne).1 h4
      refine le_trans ?_ (le_max_left _ _)
      have h5 : ‖k‖ ≤ ‖k0‖ := hmax hk
      have h6 := norm_sub_norm_le (h z) k
      rw [dist_eq_norm] at hkd
      linarith
    · exact le_trans (hmax1 ⟨mem_closedBall_zero_iff.2 h2, fun h => h3 (mem_ball_zero_iff.1 h)⟩)
        (le_max_right _ _)
  set L := closedBall (0 : ℂ) m with hLdef
  have hL : IsCompact L := isCompact_closedBall _ _
  have hLD : L ⊆ ball 0 1 := closedBall_subset_ball hm1
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  set r : ℕ → ℝ := fun n => a + (r0 - a) / (n + 2) with hrdef
  have hr : ∀ n, a < r n ∧ r n < r0 ∧ r n < 1 := by
    intro n
    have h1 : 0 < r0 - a := by linarith
    have h2 : (0 : ℝ) < n + 2 := by positivity
    have h3 : 0 < (r0 - a) / (n + 2) := div_pos h1 h2
    have h4 : (r0 - a) / (n + 2) < r0 - a :=
      div_lt_self h1 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    simp only [hrdef]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hr_lim : Tendsto r atTop (𝓝 a) := by
    have h1 : Tendsto (fun n : ℕ => (r0 - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [hrdef] using h1.const_add a
  have hμL : ∀ n, ∀ᵐ x ∂circ h (r n), x ∈ L := fun n =>
    circ_ae ha hd hb (hr n).1 (hr n).2.2 (P := fun x => x ∈ L) measurableSet_closedBall fun z hz => by
      have hz' : ‖z‖ = r n := mem_sphere_zero_iff_norm.1 hz
      exact mem_closedBall_zero_iff.2 (hmem z (hz' ▸ (hr n).1) (hz' ▸ (hr n).2.1.le))
  have hlift : ∀ n, ∃ m' : ProbabilityMeasure L, (m' : Measure L).map Subtype.val = circ h (r n) := by
    intro n
    have := circ_prob (h := h) ha hd (hr n).1 (hr n).2.2
    exact exists_lift hL.measurableSet _ (hμL n)
  choose lam hlam using hlift
  obtain ⟨lam0, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq lam
  have hcl : IsClosed {l : ProbabilityMeasure L |
      en ((l : Measure L).map Subtype.val) ≤ ENNReal.ofReal (-Real.log a)} :=
    (en_lsc hL hLD).isClosed_preimage _
  have hen : en ((lam0 : Measure L).map Subtype.val) ≤ ENNReal.ofReal (-Real.log a) := by
    refine hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    show en ((lam (φ n) : Measure L).map Subtype.val) ≤ _
    rw [hlam]
    refine (en_circ ha ha1 hd hb hout (hr _).1 (hr _).2.2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact neg_le_neg (Real.log_le_log ha (hr _).1.le)
  set f : BoundedContinuousFunction L ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (infDist (x : ℂ) K).toNNReal,
      continuous_real_toNNReal.comp ((continuous_infDist_pt K).comp continuous_subtype_val)⟩ with hf
  have h1 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hlim f
  have h2 : Tendsto (fun n => ∫⁻ x, (f x : ℝ≥0∞) ∂(lam (φ n) : Measure L)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨d, -, hd0, hdδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    obtain ⟨ρ', hρ'a, hρ'⟩ := hin d (ENNReal.ofReal_pos.1 hd0)
    have hev : ∀ᶠ n in atTop, r (φ n) < ρ' :=
      (hr_lim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hρ'a)
    filter_upwards [hev] with n hn
    have e : ∫⁻ x, (f x : ℝ≥0∞) ∂(lam (φ n) : Measure L)
        = ∫⁻ y, ENNReal.ofReal (infDist y K) ∂circ h (r (φ n)) := by
      rw [← hlam (φ n), lintegral_map ((continuous_infDist_pt K).measurable.ennreal_ofReal)
        measurable_subtype_coe]
      rfl
    rw [e]
    have hbd : ∀ᵐ y ∂circ h (r (φ n)), ENNReal.ofReal (infDist y K) ≤ ENNReal.ofReal d :=
      circ_ae ha hd hb (hr _).1 (hr _).2.2
        (measurableSet_le (continuous_infDist_pt K).measurable.ennreal_ofReal measurable_const)
        fun z hz => ENNReal.ofReal_le_ofReal (hρ' z (sphere_sub (hr _).1 (hr _).2.2 hz)
          (by rw [mem_sphere_zero_iff_norm.1 hz]; exact hn)).le
    have := circ_prob (h := h) ha hd (hr (φ n)).1 (hr (φ n)).2.2
    refine (lintegral_mono_ae hbd).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact hdδ.le
  have h3 : ∫⁻ x, (f x : ℝ≥0∞) ∂(lam0 : Measure L) = 0 := tendsto_nhds_unique h1 h2
  rw [lintegral_eq_zero_iff f.continuous.measurable.coe_nnreal_ennreal] at h3
  refine ⟨(lam0 : Measure L).map Subtype.val,
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance, ?_, hen⟩
  rw [Measure.map_apply measurable_subtype_coe hK.measurableSet.compl]
  have h6 := ae_iff.1 (show ∀ᵐ x ∂(lam0 : Measure L), (f x : ℝ≥0∞) = 0 from h3)
  refine measure_mono_null (t := {a | ¬((f a : ℝ≥0∞) = 0)}) (fun x hx h4 => hx ?_) h6
  have h5 : (infDist (x : ℂ) K).toNNReal = 0 := ENNReal.coe_eq_zero.1 h4
  exact (hK.isClosed.mem_iff_infDist_zero hKne).2
    (le_antisymm (Real.toNNReal_eq_zero.1 h5) infDist_nonneg)

end Final

/-! ### The two ends of the ring -/

section Ends
variable {a : ℝ} {K : Set ℂ} {h : ℂ → ℂ}

lemma compact_pre (ha : 0 ≤ a) (hd : DifferentiableOn ℂ h (ann a 1))
    (hb : BijOn h (ann a 1) (ball 0 1 \ K)) {C : Set ℂ} (hC : IsCompact C) (hCs : C ⊆ ball 0 1 \ K) :
    IsCompact (ann a 1 ∩ h ⁻¹' C) := by
  set g : ann a 1 → ℂ := fun z => h z with hg
  have hemb : Topology.IsOpenEmbedding g := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hd.continuousOn.restrict
      hb.injOn.injective fun U hU => ?_
    have e : g '' U = h '' (Subtype.val '' U) := (image_image h Subtype.val U).symm
    rw [e]
    exact open_image hd hb ha (Subtype.coe_image_subset _ _) ((isOpen_ann _ _).isOpenMap_subtype_val U hU)
  have h1 : IsCompact (g ⁻¹' C) := by
    rw [hemb.isInducing.isCompact_iff, image_preimage_eq_of_subset]
    · exact hC
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hb.surjOn (hCs hw)
    exact ⟨⟨z, hz⟩, rfl⟩
  have h2 := h1.image continuous_subtype_val
  have e : Subtype.val '' (g ⁻¹' C) = ann a 1 ∩ h ⁻¹' C := Subtype.image_preimage_coe _ (h ⁻¹' C)
  rwa [e] at h2

lemma norm_bounds (ha1 : a < 1) {P : Set ℂ} (hP : IsCompact P) (hPs : P ⊆ ann a 1) :
    ∃ r1 r2 : ℝ, a < r1 ∧ r1 ≤ r2 ∧ r2 < 1 ∧ ∀ z ∈ P, r1 ≤ ‖z‖ ∧ ‖z‖ ≤ r2 := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨(a + 1) / 2, (a + 1) / 2, by linarith, le_rfl, by linarith, fun z hz => hz.elim⟩
  obtain ⟨z1, h1, hmin⟩ := hP.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨z2, h2, hmax⟩ := hP.exists_isMaxOn hne continuous_norm.continuousOn
  exact ⟨‖z1‖, ‖z2‖, (hPs h1).1, hmin h2, (hPs h2).2, fun z hz => ⟨hmin hz, hmax hz⟩⟩

lemma ends_sign (ha : 0 ≤ a) (hd : DifferentiableOn ℂ h (ann a 1)) {t b c : ℝ} (hab : a ≤ b)
    (hc : c ≤ 1) (hne : ∀ z ∈ ann b c, ‖h z‖ ≠ t) :
    (∀ z ∈ ann b c, t < ‖h z‖) ∨ (∀ z ∈ ann b c, ‖h z‖ < t) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push_neg at h1 h2
  obtain ⟨z1, hz1, e1⟩ := h1
  obtain ⟨z2, hz2, e2⟩ := h2
  have hsub : ann b c ⊆ ann a 1 := fun z hz => ⟨hab.trans_lt hz.1, hz.2.trans_le hc⟩
  obtain ⟨z, hz, e⟩ := (preconnected_ann (ha.trans hab)).intermediate_value hz1 hz2
    (hd.continuousOn.mono hsub).norm ⟨e1, e2⟩
  exact hne z hz e

lemma ends_good (ha : 0 ≤ a) (ha1 : a < 1) (hd : DifferentiableOn ℂ h (ann a 1))
    (hb : BijOn h (ann a 1) (ball 0 1 \ K)) {t : ℝ} (ht : ∀ k ∈ K, ‖k‖ < t) (ht1 : t < 1)
    {r1 r2 : ℝ} (h1a : a < r1) (h11 : r1 ≤ 1) (h2a : a ≤ r2) (h21 : r2 < 1)
    (s1 : ∀ z ∈ ann a r1, ‖h z‖ < t) (s2 : ∀ z ∈ ann r2 1, t < ‖h z‖) :
    (∀ t' < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t' < ‖h z‖) ∧
      ∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (h z) K < ε := by
  constructor
  · intro t' ht'
    set T := max t' t with hT
    have hT1 : T < 1 := max_lt ht' ht1
    set C := closedBall (0 : ℂ) T \ ball 0 t with hC
    have hCc : IsCompact C := (isCompact_closedBall _ _).diff isOpen_ball
    have hCs : C ⊆ ball 0 1 \ K := by
      rintro w ⟨w1, w2⟩
      refine ⟨closedBall_subset_ball hT1 w1, fun hk => w2 (mem_ball_zero_iff.2 (ht w hk))⟩
    obtain ⟨q1, q2, -, -, q21, hq⟩ := norm_bounds ha1 (compact_pre ha hd hb hCc hCs) inter_subset_left
    refine ⟨max q2 r2, max_lt q21 h21, fun z hz hρ => ?_⟩
    have h3 := s2 z ⟨lt_of_le_of_lt (le_max_right _ _) hρ, hz.2⟩
    by_contra hcon
    rw [not_lt] at hcon
    have h4 : h z ∈ C := ⟨mem_closedBall_zero_iff.2 (hcon.trans (le_max_left _ _)),
      fun h5 => (not_lt.2 h3.le) (mem_ball_zero_iff.1 h5)⟩
    exact absurd ((hq z ⟨hz, h4⟩).2) (not_le.2 (lt_of_le_of_lt (le_max_left _ _) hρ))
  · intro ε hε
    set C := closedBall (0 : ℂ) t ∩ {w | ε ≤ infDist w K} with hC
    have hCc : IsCompact C :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_infDist_pt K))
    have hCs : C ⊆ ball 0 1 \ K := by
      rintro w ⟨w1, w2⟩
      refine ⟨closedBall_subset_ball ht1 w1, fun hk => ?_⟩
      have w3 : ε ≤ infDist w K := w2
      rw [infDist_zero_of_mem hk] at w3
      exact absurd hε (not_lt.2 w3)
    obtain ⟨q1, q2, q1a, -, -, hq⟩ := norm_bounds ha1 (compact_pre ha hd hb hCc hCs) inter_subset_left
    refine ⟨min q1 r1, lt_min q1a h1a, fun z hz hρ => ?_⟩
    have h3 := s1 z ⟨hz.1, hρ.trans_le (min_le_right _ _)⟩
    by_contra hcon
    rw [not_lt] at hcon
    have h4 : h z ∈ C := ⟨mem_closedBall_zero_iff.2 h3.le, hcon⟩
    exact absurd ((hq z ⟨hz, h4⟩).1) (not_le.2 (hρ.trans_le (min_le_left _ _)))

end Ends

/-- The modulus of the ring between a hull and the circle is the least Green energy on the hull. -/
theorem core {s : ℝ} (hs : 0 < s) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKc : IsPreconnected K) (hKD : K ⊆ ball 0 1) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ann (Real.exp (-s)) 1))
    (hb : BijOn h (ann (Real.exp (-s)) 1) (ball 0 1 \ K)) :
    (∀ l : Measure ℂ, IsProbabilityMeasure l → l Kᶜ = 0 → ENNReal.ofReal s ≤ en l) ∧
      ∃ l : Measure ℂ, IsProbabilityMeasure l ∧ l Kᶜ = 0 ∧ en l ≤ ENNReal.ofReal s := by
  set a := Real.exp (-s) with hadef
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hlog : -Real.log a = s := by rw [hadef, Real.log_exp, neg_neg]
  obtain ⟨k0, hk0, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hk1 : ‖k0‖ < 1 := mem_ball_zero_iff.1 (hKD hk0)
  obtain ⟨t, ht1, ht2⟩ := exists_between hk1
  have htK : ∀ k ∈ K, ‖k‖ < t := fun k hk => lt_of_le_of_lt (hmax hk) ht1
  have ht0 : 0 < t := (norm_nonneg _).trans_lt ht1
  suffices hg : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ann a 1) ∧ BijOn g (ann a 1) (ball 0 1 \ K) ∧
      (∀ t' < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t' < ‖g z‖) ∧
      (∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (g z) K < ε) by
    obtain ⟨g, g1, g2, g3, g4⟩ := hg
    rw [← hlog]
    exact ⟨fun l hl hlK => energy_ge ha ha1 hK g1 g2 g3 g4 hKne hKc hKD l hl hlK,
      energy_attained ha ha1 hK g1 g2 g3 g4 hKne hKD⟩
  have hCs : sphere (0 : ℂ) t ⊆ ball 0 1 \ K := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨mem_ball_zero_iff.2 (hw ▸ ht2), fun hk => ?_⟩
    exact absurd (htK w hk) (by rw [hw]; exact lt_irrefl _)
  obtain ⟨r1, r2, h1a, h12, h21, hPb⟩ :=
    norm_bounds ha1 (compact_pre ha.le hd hb (isCompact_sphere 0 t) hCs) inter_subset_left
  have h11 : r1 < 1 := h12.trans_lt h21
  have h2a : a < r2 := h1a.trans_le h12
  have n1 : ∀ z ∈ ann a r1, ‖h z‖ ≠ t := fun z hz e =>
    absurd (hPb z ⟨⟨hz.1, hz.2.trans h11⟩, mem_sphere_zero_iff_norm.2 e⟩).1 (not_le.2 hz.2)
  have n2 : ∀ z ∈ ann r2 1, ‖h z‖ ≠ t := fun z hz e =>
    absurd (hPb z ⟨⟨h2a.trans hz.1, hz.2⟩, mem_sphere_zero_iff_norm.2 e⟩).2 (not_le.2 hz.1)
  set M := closedBall (0 : ℂ) r2 \ ball 0 r1 with hM
  have hMs : M ⊆ ann a 1 := by
    rintro z ⟨z1, z2⟩
    rw [mem_closedBall_zero_iff] at z1
    rw [mem_ball_zero_iff, not_lt] at z2
    exact ⟨h1a.trans_le z2, z1.trans_lt h21⟩
  have hMc : IsCompact M := (isCompact_closedBall _ _).diff isOpen_ball
  have hMi : IsCompact (h '' M) := hMc.image_of_continuousOn (hd.continuousOn.mono hMs)
  have hsplit : ∀ w ∈ ball (0 : ℂ) 1 \ K,
      (∃ z ∈ ann a r1, h z = w) ∨ (∃ z ∈ ann r2 1, h z = w) ∨ w ∈ h '' M := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
    by_cases c1 : ‖z‖ < r1
    · exact Or.inl ⟨z, ⟨hz.1, c1⟩, rfl⟩
    by_cases c2 : r2 < ‖z‖
    · exact Or.inr (Or.inl ⟨z, ⟨c2, hz.2⟩, rfl⟩)
    exact Or.inr (Or.inr ⟨z, ⟨mem_closedBall_zero_iff.2 (not_lt.1 c2),
      fun h => c1 (mem_ball_zero_iff.1 h)⟩, rfl⟩)
  rcases ends_sign ha.le hd le_rfl h11.le n1 with s1 | s1 <;>
    rcases ends_sign ha.le hd h2a.le le_rfl n2 with s2 | s2
  · exfalso
    set q := (‖k0‖ + t) / 2 with hq
    have hq0 : 0 ≤ q := by have := norm_nonneg k0; rw [hq]; linarith
    have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq0]
    have hqK : (q : ℂ) ∉ K := fun hk => by
      have h3 : ‖(q : ℂ)‖ ≤ ‖k0‖ := hmax hk
      rw [hqn, hq] at h3
      linarith
    have hcover : ball (0 : ℂ) t ⊆ K ∪ h '' M := by
      intro w hw
      by_cases hwK : w ∈ K
      · exact Or.inl hwK
      rw [mem_ball_zero_iff] at hw
      rcases hsplit w ⟨mem_ball_zero_iff.2 (hw.trans ht2), hwK⟩ with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | h3
      · exact absurd (s1 z hz) (by rw [e]; exact not_lt.2 hw.le)
      · exact absurd (s2 z hz) (by rw [e]; exact not_lt.2 hw.le)
      · exact Or.inr h3
    have hqt : (q : ℂ) ∈ ball (0 : ℂ) t := by
      rw [mem_ball_zero_iff, hqn, hq]; linarith
    obtain ⟨w, -, hwK, z, hz, e⟩ := isPreconnected_closed_iff.1 (convex_ball (0 : ℂ) t).isPreconnected
      K (h '' M) hK.isClosed hMi.isClosed hcover ⟨k0, mem_ball_zero_iff.2 ht1, hk0⟩
      ⟨q, hqt, (hcover hqt).resolve_left hqK⟩
    exact (hb.mapsTo (hMs hz)).2 (e ▸ hwK)
  · -- the inner end goes out and the outer end goes in: turn the ring inside out
    have hinv : ∀ z ∈ ann a 1, ‖(a : ℂ) / z‖ = a / ‖z‖ := fun z _ => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hmaps : MapsTo (fun z : ℂ => (a : ℂ) / z) (ann a 1) (ann a 1) := by
      intro z hz
      have z0 : 0 < ‖z‖ := ha.trans hz.1
      refine ⟨?_, ?_⟩
      · rw [hinv z hz, lt_div_iff₀ z0]; exact mul_lt_of_lt_one_right ha hz.2
      · rw [hinv z hz, div_lt_one z0]; exact hz.1
    have hne0 : ∀ z ∈ ann a 1, z ≠ 0 := fun z hz => norm_pos_iff.1 (ha.trans hz.1)
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hinvol : ∀ z ∈ ann a 1, (a : ℂ) / ((a : ℂ) / z) = z := fun z _ => div_div_cancel₀ haC
    have hbij : BijOn (fun z : ℂ => (a : ℂ) / z) (ann a 1) (ann a 1) :=
      InvOn.bijOn ⟨hinvol, hinvol⟩ hmaps hmaps
    have g1 : DifferentiableOn ℂ (fun z => h (a / z)) (ann a 1) :=
      hd.comp ((differentiableOn_const _).div differentiableOn_id hne0) hmaps
    have g2 : BijOn (fun z => h (a / z)) (ann a 1) (ball 0 1 \ K) := hb.comp hbij
    have r20 : 0 < r2 := ha.trans h2a
    have r10 : 0 < r1 := ha.trans h1a
    refine ⟨_, g1, g2, ends_good ha.le ha1 g1 g2 htK ht2 (r1 := a / r2) (r2 := a / r1) ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [lt_div_iff₀ r20]; exact mul_lt_of_lt_one_right ha h21
    · rw [div_le_one r20]; exact h2a.le
    · rw [le_div_iff₀ r10]; exact mul_le_of_le_one_right ha.le h11.le
    · rw [div_lt_one r10]; exact h1a
    · intro z hz
      have z0 : 0 < ‖z‖ := ha.trans hz.1
      have hz1 : z ∈ ann a 1 := ⟨hz.1, hz.2.trans_le ((div_le_one r20).2 h2a.le)⟩
      refine s2 _ ⟨?_, (hmaps hz1).2⟩
      rw [hinv z hz1, lt_div_iff₀ z0, mul_comm]
      exact (lt_div_iff₀ r20).1 hz.2
    · intro z hz
      have z0 : 0 < ‖z‖ := (div_pos ha r10).trans hz.1
      have hz1 : z ∈ ann a 1 := ⟨lt_of_le_of_lt (by
        rw [le_div_iff₀ r10]; exact mul_le_of_le_one_right ha.le h11.le) hz.1, hz.2⟩
      refine s1 _ ⟨(hmaps hz1).1, ?_⟩
      rw [hinv z hz1, div_lt_iff₀ z0, mul_comm]
      exact (div_lt_iff₀ r10).1 hz.1
  · exact ⟨h, hd, hb, ends_good ha.le ha1 hd hb htK ht2 h1a h11.le h2a.le h21 s1 s2⟩
  · exfalso
    have hMne : M.Nonempty := by
      have r10 : 0 < r1 := ha.trans h1a
      have hn : ‖(r1 : ℂ)‖ = r1 := by rw [Complex.norm_real, Real.norm_of_nonneg r10.le]
      refine ⟨r1, mem_closedBall_zero_iff.2 (by rw [hn]; exact h12), fun h => ?_⟩
      rw [mem_ball_zero_iff, hn] at h
      exact lt_irrefl _ h
    obtain ⟨v, hv, hvmax⟩ := hMc.exists_isMaxOn hMne (hd.continuousOn.mono hMs).norm
    have hv1 : ‖h v‖ < 1 := mem_ball_zero_iff.1 (hb.mapsTo (hMs hv)).1
    obtain ⟨q, hq1, hq2⟩ := exists_between (max_lt ht2 hv1)
    have hq0 : 0 ≤ q := (ht0.trans (lt_of_le_of_lt (le_max_left _ _) hq1)).le
    have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq0]
    have htq : t < q := lt_of_le_of_lt (le_max_left _ _) hq1
    have hqK : (q : ℂ) ∉ K := fun hk => by
      have h3 := htK _ hk
      rw [hqn] at h3
      linarith
    rcases hsplit q ⟨mem_ball_zero_iff.2 (by rw [hqn]; exact hq2), hqK⟩ with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · have h3 := s1 z hz
      rw [e, hqn] at h3
      linarith
    · have h3 := s2 z hz
      rw [e, hqn] at h3
      linarith
    · have h3 : ‖h z‖ ≤ ‖h v‖ := hvmax hz
      rw [e, hqn] at h3
      exact absurd (lt_of_le_of_lt (le_max_right _ _) hq1) (not_lt.2 h3)

end IGBlueprint.PieceE
end PieceCore

section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.PieceE
open IGBlueprint

/-! ### Reading the charts of the statement in the plane -/

lemma chart_plane {f : SphereMap} {U W : Set ℂ} (hf : IsUniformization f (pt '' U) (pt '' W)) :
    DifferentiableOn ℂ (localCoord f) U ∧ BijOn (localCoord f) U W := by
  obtain ⟨-, -, hbij, -, hder⟩ := hf
  have hpt : Function.Injective pt := OnePoint.coe_injective
  have key : ∀ z ∈ U, ∃ w ∈ W, f (pt z) = pt w ∧ localCoord f z = w := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hbij.mapsTo (mem_image_of_mem pt hz)
    refine ⟨w, hw, e.symm, ?_⟩
    show value (f (pt z)) = w
    rw [← e]; rfl
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, -, e, -⟩ := key z hz
    refine (hder z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
    rw [e]; exact OnePoint.coe_ne_infty w
  · intro z hz
    obtain ⟨w, hw, -, e⟩ := key z hz
    rw [e]; exact hw
  · intro z hz z' hz' h
    obtain ⟨w, -, e1, e2⟩ := key z hz
    obtain ⟨w', -, e1', e2'⟩ := key z' hz'
    have : w = w' := by rw [← e2, ← e2']; exact h
    exact hpt (hbij.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') (by rw [e1, e1', this]))
  · intro w hw
    obtain ⟨x, ⟨z, hz, rfl⟩, e⟩ := hbij.surjOn (mem_image_of_mem pt hw)
    refine ⟨z, hz, ?_⟩
    show value (f (pt z)) = w
    rw [e]; rfl

/-- The disk chart has a finite limit on a whole arc of the circle. -/
lemma chart_arc {f : SphereMap} {V : Set ℂ} (hf : ContinuousOn f (closure disc))
    (hfV : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (pt z) = pt (localCoord f z))
    (hb : BijOn (localCoord f) (Metric.ball 0 1) V) (hVo : IsOpen V) (hVne : V ≠ univ) :
    ∃ ζ0 : ℂ, ‖ζ0‖ = 1 ∧ ∃ δ > (0 : ℝ), ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - ζ0‖ < δ →
      ∃ w, Tendsto (localCoord f) (𝓝[Metric.ball 0 1] ζ) (𝓝 w) := by
  set φ := localCoord f with hφ
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hsub : MapsTo pt (Metric.closedBall (0 : ℂ) 1) (closure disc) := by
    intro z hz
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
    exact image_closure_subset_closure_image hptc (mem_image_of_mem pt hz)
  have hF : ContinuousOn (fun z => f (pt z)) (Metric.closedBall (0 : ℂ) 1) :=
    hf.comp hptc.continuousOn hsub
  have hne : V.Nonempty :=
    ⟨φ 0, hb.mapsTo (Metric.mem_ball_self one_pos)⟩
  obtain ⟨w0, hw0⟩ := nonempty_frontier_iff.2 ⟨hne, hVne⟩
  have hw0V : w0 ∉ V := fun h => hw0.2 (by rwa [hVo.interior_eq])
  obtain ⟨v, hvV, hvlim⟩ := mem_closure_iff_seq_limit.1 hw0.1
  choose x hx hxv using fun n => hb.surjOn (hvV n)
  obtain ⟨ζ0, hζ0, ν, hν, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := x)
    fun n => Metric.ball_subset_closedBall (hx n)
  have h1 : Tendsto (fun n => f (pt (x (ν n)))) atTop (𝓝 (f (pt ζ0))) := by
    refine (hF ζ0 hζ0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
    exact Eventually.of_forall fun n => Metric.ball_subset_closedBall (hx (ν n))
  have h2 : Tendsto (fun n => f (pt (x (ν n)))) atTop (𝓝 (pt w0)) := by
    have e : (fun n => f (pt (x (ν n)))) = fun n => pt (v (ν n)) := by
      funext n
      rw [hfV _ (hx _), hxv]
    rw [e]
    exact (hptc.tendsto w0).comp (hvlim.comp hν.tendsto_atTop)
  have h3 : f (pt ζ0) = pt w0 := tendsto_nhds_unique h1 h2
  have hζ1 : ‖ζ0‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hζ0) (not_lt.1 fun hlt => hw0V ?_)
    have hz : ζ0 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hlt
    rw [hfV _ hz] at h3
    have : φ ζ0 = w0 := OnePoint.coe_injective h3
    exact this ▸ hb.mapsTo hz
  have hev : ∀ᶠ z in 𝓝[Metric.closedBall (0 : ℂ) 1] ζ0, f (pt z) ≠ pole := by
    have : f (pt ζ0) ≠ pole := by rw [h3]; exact OnePoint.coe_ne_infty w0
    exact (hF ζ0 hζ0).eventually (isOpen_ne.mem_nhds this)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨ζ0, hζ1, δ, hδ, fun ζ hζ hd => ?_⟩
  have hζc : ζ ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have h4 : f (pt ζ) ≠ pole := hball ⟨by rwa [Metric.mem_ball, dist_eq_norm], hζc⟩
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h4
  refine ⟨w, ?_⟩
  have h5 : Tendsto (fun z => f (pt z)) (𝓝[Metric.ball 0 1] ζ) (𝓝 (pt w)) := by
    have := (hF ζ hζc).tendsto
    rw [show f (pt ζ) = pt w from hw.symm] at this
    exact this.mono_left (nhdsWithin_mono _ Metric.ball_subset_closedBall)
  have hval : ContinuousAt value (pt w) := OnePoint.continuousAt_coe.2 continuousAt_id
  exact hval.tendsto.comp h5

/-- The same energy, computed in the disk. -/
lemma energy_plane {V K : Set ℂ} {φ h : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hb : BijOn φ (Metric.ball 0 1) V) (hVo : IsOpen V)
    (hG : ∀ a ∈ Metric.ball (0 : ℂ) 1, ∀ b ∈ Metric.ball (0 : ℂ) 1, a ≠ b →
      GreenKernel (win V) (φ a) (φ b) = gk a b)
    {ψ : ℂ → ℂ} (hψd : DifferentiableOn ℂ ψ V) (hψm : MapsTo ψ V (Metric.ball 0 1))
    (hψr : ∀ w ∈ V, φ (ψ w) = w) (hψl : ∀ a ∈ Metric.ball (0 : ℂ) 1, ψ (φ a) = a)
    (hK : IsCompact K) (hKne : K.Nonempty) (hKc : IsPreconnected K) (hKV : K ⊆ V)
    (hhd : DifferentiableOn ℂ h (ann (Real.exp (-s)) 1))
    (hhb : BijOn h (ann (Real.exp (-s)) 1) (V \ K)) :
    ENNReal.ofReal s = sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
      v = greenEnergy (win V) ν} := by
  classical
  set L := ψ '' K with hLdef
  have hψc : ContinuousOn ψ V := hψd.continuousOn
  have hL : IsCompact L := hK.image_of_continuousOn (hψc.mono hKV)
  have hLne : L.Nonempty := hKne.image ψ
  have hLc : IsPreconnected L := hKc.image ψ (hψc.mono hKV)
  have hLD : L ⊆ Metric.ball 0 1 := by
    rintro y ⟨k, hk, rfl⟩
    exact hψm (hKV hk)
  have hψinj : InjOn ψ V := fun a ha b hb' e => by rw [← hψr a ha, ← hψr b hb', e]
  have hcd : DifferentiableOn ℂ (ψ ∘ h) (ann (Real.exp (-s)) 1) :=
    hψd.comp hhd fun z hz => (hhb.mapsTo hz).1
  have hcb : BijOn (ψ ∘ h) (ann (Real.exp (-s)) 1) (Metric.ball 0 1 \ L) := by
    have h1 : BijOn ψ (V \ K) (Metric.ball 0 1 \ L) := by
      refine ⟨fun w hw => ⟨hψm hw.1, ?_⟩, hψinj.mono sdiff_subset, fun y hy => ?_⟩
      · rintro ⟨k, hk, e⟩
        exact hw.2 (hψinj (hKV hk) hw.1 e ▸ hk)
      · have h2 : φ y ∈ V := hb.mapsTo hy.1
        exact ⟨φ y, ⟨h2, fun hk => hy.2 ⟨φ y, hk, hψl y hy.1⟩⟩, hψl y hy.1⟩
    exact h1.comp hhb
  obtain ⟨hlow, l, hl, hlL, hlle⟩ := core hs hL hLne hLc hLD hcd hcb
  set Ψ := V.piecewise ψ 0 with hΨ
  have hΨm : Measurable Ψ := hψc.measurable_piecewise continuousOn_const hVo.measurableSet
  set Φ := (Metric.ball (0 : ℂ) 1).piecewise φ 0 with hΦ
  have hΦm : Measurable Φ := hφ.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have hgreen : ∀ ν : Measure ℂ, IsProbabilityMeasure ν → ν Kᶜ = 0 →
      greenEnergy (win V) ν = en (ν.map Ψ) := by
    intro ν hν hνK
    have hae : ∀ᵐ x ∂ν, x ∈ K := by rw [ae_iff]; exact hνK
    have e1 : en (ν.map Ψ) = ∫⁻ z, ∫⁻ w, kk (Ψ z) (Ψ w) ∂ν ∂ν := by
      unfold en
      rw [lintegral_map (pot_meas _) hΨm]
      refine lintegral_congr fun z => ?_
      unfold pot
      rw [lintegral_map (f := fun y => kk (Ψ z) y) (kk_meas.comp measurable_prodMk_left) hΨm]
    rw [e1]
    unfold greenEnergy
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with w hw
    have ez : Ψ z = ψ z := piecewise_eq_of_mem _ _ _ (hKV hz)
    have ew : Ψ w = ψ w := piecewise_eq_of_mem _ _ _ (hKV hw)
    rw [ez, ew]
    unfold kk
    by_cases hzw : z = w
    · rw [if_pos hzw, if_pos (congrArg ψ hzw)]
    · have hne : ψ z ≠ ψ w := fun e => hzw (hψinj (hKV hz) (hKV hw) e)
      have h3 := hG (ψ z) (hψm (hKV hz)) (ψ w) (hψm (hKV hw)) hne
      rw [hψr z (hKV hz), hψr w (hKV hw)] at h3
      rw [if_neg hzw, if_neg hne, h3]
  apply le_antisymm
  · refine le_sInf ?_
    rintro v ⟨ν, hν, hνK, rfl⟩
    rw [hgreen ν hν hνK]
    refine hlow _ ((Measure.isProbabilityMeasure_map_iff hΨm.aemeasurable).2 inferInstance) ?_
    rw [Measure.map_apply hΨm hL.measurableSet.compl]
    refine measure_mono_null (t := Kᶜ) (fun x hx hxK => hx ?_) hνK
    have ex : Ψ x = ψ x := piecewise_eq_of_mem _ _ _ (hKV hxK)
    rw [ex]
    exact mem_image_of_mem ψ hxK
  · have hback : ∀ y ∈ L, Φ y ∈ K ∧ Ψ (Φ y) = y := by
      rintro y ⟨k, hk, rfl⟩
      have h1 : Φ (ψ k) = φ (ψ k) := piecewise_eq_of_mem _ _ _ (hψm (hKV hk))
      rw [h1, hψr k (hKV hk)]
      exact ⟨hk, piecewise_eq_of_mem _ _ _ (hKV hk)⟩
    have hlae : ∀ᵐ y ∂l, y ∈ L := by rw [ae_iff]; exact hlL
    have hp : IsProbabilityMeasure (l.map Φ) := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 inferInstance
    have hK' : (l.map Φ) Kᶜ = 0 := by
      rw [Measure.map_apply hΦm hK.measurableSet.compl]
      refine measure_mono_null (t := Lᶜ) (fun y hy hyL => hy ?_) hlL
      exact (hback y hyL).1
    have hmm : (l.map Φ).map Ψ = l := by
      rw [Measure.map_map hΨm hΦm]
      have : Ψ ∘ Φ =ᵐ[l] id := hlae.mono fun y hy => (hback y hy).2
      rw [Measure.map_congr this, Measure.map_id]
    refine le_trans (sInf_le ⟨l.map Φ, hp, hK', rfl⟩) ?_
    rw [hgreen _ hp hK', hmm]
    exact hlle

/-- G3 of 80.1. The modulus is the least Green energy on the hull. -/
def Energy (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.outer = M →
    ENNReal.ofReal I.modulus =
      sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν (pt ⁻¹' I.fill)ᶜ = 0 ∧
        v = greenEnergy (win (pt ⁻¹' M.region)) ν}

theorem energy_of_good {M : OuterObservation} (hM : M.good) : Energy M := by
  intro I hI hIM
  obtain ⟨-, hfill, hcomp, hmod, hext, -⟩ := hI
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hptinj : Function.Injective pt := OnePoint.coe_injective
  have hptemb : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set V := pt ⁻¹' M.region with hVdef
  -- the region misses the point at infinity
  have hpole : pole ∉ M.region := by
    intro h
    have h1 : pole ∈ (M.paths.1.trace ∪ M.paths.2.trace)ᶜ := connectedComponentIn_subset _ _ h
    refine h1 (Or.inl ?_)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, hM.1⟩
  have hreg : M.region = pt '' V := by
    refine (image_preimage_eq_of_subset fun x hx => ?_).symm
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole (by rw [show pole = x from h.symm]; exact hx)
  -- the disk chart
  have hext0 : Extended M.diskChart disc M.region := hM.2.2.2.1
  have hu : IsUniformization M.diskChart (pt '' Metric.ball (0 : ℂ) 1) (pt '' V) := hreg ▸ hext0.1
  obtain ⟨hφd, hφb⟩ := chart_plane hu
  set φ := localCoord M.diskChart with hφdef
  have hfV : ∀ z ∈ Metric.ball (0 : ℂ) 1, M.diskChart (pt z) = pt (φ z) := by
    intro z hz
    obtain ⟨w, -, e⟩ := hu.2.2.1.mapsTo (mem_image_of_mem pt hz)
    show _ = pt (value (M.diskChart (pt z)))
    rw [← e]; rfl
  obtain ⟨ψ, hψd, hψm, hψr, hψl, hVo⟩ := IGBlueprint.Lib.N80GreenDisk.inverse hφd hφb
  have hVne : V ≠ univ := by
    intro h
    have h1 : Differentiable ℂ ψ := fun z => (hψd z (h ▸ mem_univ z)).differentiableAt (by
      rw [h]; exact univ_mem)
    have h2 : Bornology.IsBounded (range ψ) := by
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (range_subset_iff.2 fun z => ?_)
      exact hψm (h ▸ mem_univ z)
    have h3 := h1.apply_eq_apply_of_bounded h2 (φ 0) (φ (1 / 2))
    have m0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have m1 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    rw [hψl 0 m0, hψl _ m1] at h3
    norm_num at h3
  obtain ⟨ζ0, hζ0, δ, hδ, harc⟩ := chart_arc hext0.2 hfV hφb hVo hVne
  have hGK : GreenKernel (win V) = Classical.epsilon (IGBlueprint.Lib.N80GreenDisk.IsGreen V) := by
    have e : points (win V) = V := hVo.interior_eq
    unfold GreenKernel
    rw [e]
    rfl
  have hG : ∀ a ∈ Metric.ball (0 : ℂ) 1, ∀ b ∈ Metric.ball (0 : ℂ) 1, a ≠ b →
      GreenKernel (win V) (φ a) (φ b) = gk a b := by
    intro a ha b hb hab
    rw [hGK]
    exact IGBlueprint.Lib.N80GreenDisk.green_eq hφd hφb hζ0 hδ harc a ha b hb hab
  -- the hull
  set X := pt ⁻¹' I.stub.trace with hXdef
  have hfillreg : I.fill ⊆ M.region := hIM ▸ hfill
  have hstubpole : pole ∉ I.stub.trace := by
    intro h
    refine hpole (hfillreg ?_)
    intro h1
    exact connectedComponentIn_subset _ _ h1 h
  have htr : pt '' X = I.stub.trace := by
    refine image_preimage_eq_of_subset fun x hx => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hstubpole (by rw [show pole = x from h.symm]; exact hx)
  have hXc : IsCompact X := by
    rw [hptemb.isInducing.isCompact_iff, htr]
    exact IGBlueprint.Lib.N19_2.isCompact_trace _
  have hXp : IsPreconnected X := by
    rw [← hptemb.isInducing.isPreconnected_image, htr]
    exact IGBlueprint.Lib.N80Hull.isPreconnected_trace _
  have hXne : X.Nonempty := by
    obtain ⟨x, hx⟩ := IGBlueprint.Lib.N80Hull.nonempty_trace I.stub
    rw [← htr] at hx
    exact image_nonempty.1 ⟨x, hx⟩
  obtain ⟨p, hp⟩ := IGBlueprint.Lib.N80Hull.preimage_unbounded hXc
  set K := pt ⁻¹' I.fill with hKdef
  have hKeq : K = (connectedComponentIn Xᶜ p)ᶜ := by
    rw [← hp, htr]
    rfl
  have hfillK : I.fill = pt '' K := by
    refine (image_preimage_eq_of_subset fun x hx => ?_).symm
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole (by rw [show pole = x from h.symm]; exact hfillreg hx)
  have hKc : IsCompact K := by
    rw [hptemb.isInducing.isCompact_iff, ← hfillK]
    exact hcomp
  have hKp : IsPreconnected K := by
    rw [hKeq]
    exact IGBlueprint.Lib.N80Hull.preconnected_compl_of_component hXc.isClosed hXp hXne p
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    refine ⟨x, ?_⟩
    rw [hKeq]
    intro h
    exact connectedComponentIn_subset _ _ h hx
  have hKV : K ⊆ V := fun x hx => hfillreg hx
  -- the chart of the ring
  have hIreg : I.region = pt '' (V \ K) := by
    show I.outer.region \ I.fill = _
    rw [hIM, image_sdiff hptinj, ← hreg, ← hfillK]
  have hu2 : IsUniformization I.map (pt '' AnnularCut.ring I.modulus) (pt '' (V \ K)) := hIreg ▸ hext.1
  obtain ⟨hgd, hgb⟩ := chart_plane hu2
  exact energy_plane hmod hφd hφb hVo hG hψd hψm hψr hψl hKc hKne hKp hKV hgd hgb

end IGBlueprint.PieceE
end Piece

#print axioms IGBlueprint.PieceE.energy_of_good
