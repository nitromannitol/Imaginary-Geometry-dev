import IGBlueprint.S81EndsData
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N19_2Geo
import InteractingSLE.Frozen.Spec.IsConformalRadius
import IGBlueprint.Lib.N80_1GreenUnique
import IGBlueprint.Lib.N80_1GreenDisk
import IGBlueprint.Lib.N80_1Hull

/-! Taken over from the other group (`80.1/Energy80, first part.lean`, commit 2e96c945), texts and names unchanged. -/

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

end IGBlueprint.PieceE
end PieceCore
