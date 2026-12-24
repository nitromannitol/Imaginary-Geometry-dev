import IGBlueprint.Lib.N12_2FinEnt

/-!
# Node 12.2: from an almost symmetric density to an almost symmetric law

`law_diff`: laws which are close on all sets have close integrals of bounded functions.
`lv M x`: the logarithm of `x`, clipped to `[-M, M]`.
`symStep`: the step `SymStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

variable {Z E : Type} [MeasurableSpace Z] [MeasurableSpace E]

theorem law_diff {α : Measure Z} [IsProbabilityMeasure α] {u u' : Z → ℝ} (hu : Measurable u) (hu' : Measurable u') {ε : ℝ}
    (h : ∀ B, MeasurableSet B → |α.real (u ⁻¹' B) - α.real (u' ⁻¹' B)| ≤ ε) {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hgM : ∀ x, |g x| ≤ M) : |∫ z, g (u z) ∂α - ∫ z, g (u' z) ∂α| ≤ ε * (2 * M) := by
  have key : ∀ {v : Z → ℝ}, Measurable v → ∫ z, g (v z) ∂α + M = ∫ t in Ioc 0 (2 * M), α.real {z | t ≤ g (v z) + M} ∧
      IntegrableOn (fun t => α.real {z | t ≤ g (v z) + M}) (Ioc 0 (2 * M)) := fun {v} hv => by
    have i1 : Integrable (fun z => g (v z)) α := Integrable.of_bound (hg.comp hv).aestronglyMeasurable M (.of_forall fun z => hgM _)
    have i2 : Integrable (fun z => g (v z) + M) α := i1.add (integrable_const _)
    constructor
    · rw [← i2.integral_eq_integral_Ioc_meas_le (.of_forall fun z => ?_) (.of_forall fun z => ?_), integral_add i1 (integrable_const _)]
      · simp
      · have := (abs_le.1 (hgM (v z))).1; show 0 ≤ g (v z) + M; linarith
      · have := (abs_le.1 (hgM (v z))).2; show g (v z) + M ≤ 2 * M; linarith
    · have ha : Antitone fun t => α.real {z | t ≤ g (v z) + M} := fun s t hst =>
        measureReal_mono fun z (hz : t ≤ _) => hst.trans hz
      exact Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ha.measurable.aestronglyMeasurable
        (.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  obtain ⟨a1, a2⟩ := key hu
  obtain ⟨b1, b2⟩ := key hu'
  have e : ∫ z, g (u z) ∂α - ∫ z, g (u' z) ∂α =
      ∫ t in Ioc 0 (2 * M), (α.real {z | t ≤ g (u z) + M} - α.real {z | t ≤ g (u' z) + M}) := by
    rw [integral_sub a2 b2, ← a1, ← b1]; ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε) measure_Ioc_lt_top fun t _ => ?_).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    exact h {x | t ≤ g x + M} (measurableSet_le measurable_const (hg.add_const _))
  · rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by linarith)]

/-- The clipped logarithm. -/
def lv (M : ℕ) (x : ℝ) : ℝ := Real.log (max (Real.exp (-M)) (min x (Real.exp M)))

def cl (M : ℕ) (x : ℝ) : ℝ := max (Real.exp (-M)) (min x (Real.exp M))

theorem measurable_lv (M : ℕ) : Measurable (lv M) := by unfold lv; fun_prop

theorem clip_pos (M : ℕ) (x : ℝ) : 0 < cl M x := lt_max_of_lt_left (Real.exp_pos _)

theorem lv_abs (M : ℕ) (x : ℝ) : |lv M x| ≤ M := by
  have h0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have h1 : Real.exp (-M) ≤ cl M x := le_max_left _ _
  have h2 : cl M x ≤ Real.exp M := max_le (Real.exp_le_exp.2 (by linarith)) (min_le_right _ _)
  refine abs_le.2 ⟨?_, ?_⟩
  · have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  · have := Real.log_le_log (clip_pos M x) h2; rwa [Real.log_exp] at this

theorem lv_sub (M : ℕ) (x y : ℝ) : |lv M x - lv M y| ≤ Real.exp M * |x - y| := by
  have key : ∀ x y : ℝ, lv M x - lv M y ≤ Real.exp M * |x - y| := fun x y => by
    have h1 : cl M x - cl M y ≤ |x - y| := by
      refine sub_le_iff_le_add.2 (max_le ?_ ?_)
      · have := abs_nonneg (x - y); have : Real.exp (-M) ≤ cl M y := le_max_left _ _; linarith
      · have h2 : min y (Real.exp M) ≤ cl M y := le_max_right _ _
        have h3 := le_abs_self (x - y)
        have h4 := abs_nonneg (x - y)
        rcases le_total y (Real.exp M) with h | h
        · rw [min_eq_left h] at h2
          exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h] at h2
          exact (min_le_right _ _).trans (by linarith)
    have h5 : lv M x - lv M y ≤ cl M x / cl M y - 1 := by
      show Real.log (cl M x) - Real.log (cl M y) ≤ _
      rw [← Real.log_div (clip_pos M x).ne' (clip_pos M y).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (clip_pos M x) (clip_pos M y))
    refine h5.trans ?_
    have h6 : (cl M y)⁻¹ ≤ Real.exp M := by
      have : Real.exp (-M) ≤ cl M y := le_max_left _ _
      have := inv_anti₀ (Real.exp_pos _) this
      rwa [← Real.exp_neg, neg_neg] at this
    calc cl M x / cl M y - 1 = (cl M x - cl M y) * (cl M y)⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ (clip_pos M y).ne', div_eq_mul_inv]
      _ ≤ |x - y| * (cl M y)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (clip_pos M y).le)
      _ ≤ |x - y| * Real.exp M := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
      _ = _ := mul_comm _ _
  refine abs_le.2 ⟨?_, key x y⟩
  have := key y x
  rw [abs_sub_comm] at this; linarith

theorem log_lv (M : ℕ) {x : ℝ} (hx : 0 < x) : Real.log x - lv M x ≤ max (Real.log x - M) 0 := by
  rcases le_total x (Real.exp M) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : x ≤ cl M x := by rw [cl, min_eq_left h]; exact le_max_right _ _
    exact sub_nonpos.2 (Real.log_le_log hx this)
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    have h0 : (0 : ℝ) ≤ M := M.cast_nonneg
    rw [lv, min_eq_right h, max_eq_right (Real.exp_le_exp.2 (by linarith)), Real.log_exp]

theorem lv_exp (M : ℕ) {x y : ℝ} (hy : 0 ≤ y) : Real.exp (lv M x) ≤ y + |x - y| + Real.exp (-M) := by
  show Real.exp (Real.log (cl M x)) ≤ _
  rw [Real.exp_log (clip_pos M x)]
  have h1 := le_abs_self (x - y)
  have h2 := abs_nonneg (x - y)
  have h3 := Real.exp_pos (-(M : ℝ))
  refine max_le (by linarith) ((min_le_left _ _).trans (by linarith))

namespace Ent

variable {α q : Measure Z} {σ : Z → Z} {r : Z → E} {w : Z → ℕ} {C c : ℝ} (h : Ent α q σ r w C c)
include h

/-- Integrals of errors for `q` against `α`. -/
theorem err (hC : 0 < C) (M N : ℕ) {u : Z → ℝ} (hu : Measurable u) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ∫⁻ z, ENNReal.ofReal |u z - (α.rnDeriv q z).toReal| ∂q ≤ ENNReal.ofReal ε) :
    ∫ z, |lv M (α.rnDeriv q z).toReal - lv M (u z)| ∂α ≤
      C * Real.exp N * Real.exp M * ε + 2 * M * (C * Real.exp (-c * N)) := by
  have := h.fin; have := h.prob
  have mρ : Measurable (α.rnDeriv q) := Measure.measurable_rnDeriv _ _
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  set d : Z → ℝ := fun z => |u z - (α.rnDeriv q z).toReal|
  have md : Measurable d := (hu.sub mρ.ennreal_toReal).norm
  have mS : MeasurableSet {z | N ≤ w z} := h.mw (measurableSet_Ici (a := N))
  have a1 : ∀ z, ENNReal.ofReal |lv M (α.rnDeriv q z).toReal - lv M (u z)| ≤
      {z | N ≤ w z}ᶜ.indicator (fun z => ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (d z)) z +
        {z | N ≤ w z}.indicator (fun _ => ENNReal.ofReal (2 * M)) z := fun z => by
    by_cases hz : N ≤ w z
    · have hz' : z ∈ {z | N ≤ w z} := hz
      rw [indicator_of_notMem (by simpa using hz), indicator_of_mem hz', zero_add]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
      have := lv_abs M (α.rnDeriv q z).toReal; have := lv_abs M (u z); linarith
    · have hz' : z ∈ {z | N ≤ w z}ᶜ := hz
      rw [indicator_of_mem hz', indicator_of_notMem (show z ∉ {z | N ≤ w z} from hz), add_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ((lv_sub M _ _).trans (le_of_eq ?_))
      rw [abs_sub_comm]
  have a2 : ∫⁻ z, {z | N ≤ w z}ᶜ.indicator (fun z => ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (d z)) z ∂α ≤
      ENNReal.ofReal (C * Real.exp N * Real.exp M * ε) := by
    have m1 : Measurable ({z | N ≤ w z}ᶜ.indicator (fun z => ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (d z))) :=
      (measurable_const.mul md.ennreal_ofReal).indicator mS.compl
    have e : ∫⁻ z, {z | N ≤ w z}ᶜ.indicator (fun z => ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (d z)) z ∂α =
        ∫⁻ z, α.rnDeriv q z * {z | N ≤ w z}ᶜ.indicator (fun z => ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (d z)) z ∂q := by
      calc _ = ∫⁻ z, {z | N ≤ w z}ᶜ.indicator (fun z => ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (d z)) z
            ∂(q.withDensity (α.rnDeriv q)) := by rw [h.dens]
        _ = _ := lintegral_withDensity_eq_lintegral_mul _ mρ m1
    rw [e]
    have b1 : ∀ᵐ z ∂q, α.rnDeriv q z * {z | N ≤ w z}ᶜ.indicator (fun z => ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (d z)) z ≤
        ENNReal.ofReal (C * Real.exp N * Real.exp M) * ENNReal.ofReal (d z) := by
      filter_upwards [h.rn_le hC] with z hz
      by_cases h2 : N ≤ w z
      · rw [indicator_of_notMem (by simpa using h2), mul_zero]; exact zero_le
      · have hz' : z ∈ {z | N ≤ w z}ᶜ := h2
        rw [indicator_of_mem hz', ENNReal.ofReal_mul (by positivity : 0 ≤ C * Real.exp N), mul_assoc]
        gcongr
        refine hz.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le))
        exact_mod_cast (not_le.1 h2).le
    refine (lintegral_mono_ae b1).trans ?_
    rw [lintegral_const_mul _ md.ennreal_ofReal, ENNReal.ofReal_mul (q := ε) (by positivity)]
    exact mul_le_mul_right h1 _
  have a3 : ∫⁻ z, {z | N ≤ w z}.indicator (fun _ => ENNReal.ofReal (2 * M)) z ∂α ≤
      ENNReal.ofReal (2 * M * (C * Real.exp (-c * N))) := by
    rw [lintegral_indicator_const mS, ENNReal.ofReal_mul (q := C * Real.exp (-c * N)) (by positivity)]
    exact mul_le_mul_right (h.tail N) _
  have mf : Measurable fun z => |lv M (α.rnDeriv q z).toReal - lv M (u z)| :=
    (((measurable_lv M).comp mρ.ennreal_toReal).sub ((measurable_lv M).comp hu)).norm
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => abs_nonneg _) mf.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (lintegral_mono a1).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator mS), ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add a2 a3

/-- The positive tail of the logarithm. -/
theorem up_tail (hC : 0 < C) (hc : 0 < c) {m : ℕ} (hm : |Real.log C| ≤ m) (N : ℕ) :
    ∫ z, (ell α q z - lv (m + N) (α.rnDeriv q z).toReal) ∂α ≤ C * Real.exp (-c * N) / (1 - Real.exp (-c)) := by
  have := h.fin; have := h.prob
  have he : Real.exp (-c) < 1 := exp_small (by linarith)
  have mw : Measurable fun z => ((w z - N : ℕ) : ℝ) := (measurable_of_countable (fun n : ℕ => ((n - N : ℕ) : ℝ))).comp h.mw
  have h1 := h.w_tail hC hc N
  simp only [← ENNReal.ofReal_natCast] at h1
  have i1 : Integrable (fun z => ((w z - N : ℕ) : ℝ)) α := by
    refine ⟨mw.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => Nat.cast_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun z => Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (div_nonneg (by positivity) (by linarith))] at h1
  refine le_trans (integral_mono_ae ((h.ell_int hC hc).sub (Integrable.of_bound
    ((measurable_lv _).comp (Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable ((m + N : ℕ) : ℝ)
      (.of_forall fun z => lv_abs _ _))) i1 ?_) h1
  filter_upwards [h.ell_le hC, h.rn_pos] with z h2 h3
  refine (log_lv (m + N) h3).trans (max_le ?_ (Nat.cast_nonneg _))
  have h4 : (w z : ℝ) ≤ ((w z - N : ℕ) : ℝ) + N := by exact_mod_cast le_tsub_add
  have h5 := le_abs_self (Real.log C)
  have h6 : Real.log (α.rnDeriv q z).toReal ≤ Real.log C + w z := h2
  push_cast; linarith

/-- The exponential moment of the test function. -/
theorem moment (hC : 0 < C) (M : ℕ) {u : Z → ℝ} (hu : Measurable u) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : ∫⁻ z, ENNReal.ofReal |u z - (α.rnDeriv q z).toReal| ∂q ≤ ENNReal.ofReal ε) {B : Set Z} (hB : MeasurableSet B) :
    ∫ z, Real.exp (B.indicator (fun _ => t) z + lv M (u z)) ∂q ≤
      1 + (t + t ^ 2) * α.real B + 3 * (ε + C * Real.exp (-M)) := by
  have := h.fin; have := h.prob
  have mρ : Measurable (α.rnDeriv q) := Measure.measurable_rnDeriv _ _
  have e3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have et : Real.exp t ≤ 3 := (Real.exp_le_exp.2 ht1).trans e3
  have et2 : Real.exp t ≤ 1 + t + t ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg ht]; exact ht1)
    have := (abs_le.1 this).2; linarith
  set d : Z → ℝ := fun z => |u z - (α.rnDeriv q z).toReal|
  have md : Measurable d := (hu.sub mρ.ennreal_toReal).norm
  have id : Integrable d q := by
    refine ⟨md.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => abs_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hd : ∫ z, d z ∂q ≤ ε := by
    rw [← ofReal_integral_eq_lintegral_ofReal id (.of_forall fun z => abs_nonneg _), ENNReal.ofReal_le_ofReal_iff hε] at h1
    exact h1
  have iρ : Integrable (fun z => (α.rnDeriv q z).toReal) q := Measure.integrable_toReal_rnDeriv
  have hs : ∀ S, MeasurableSet S → ∫ z, S.indicator (fun z => (α.rnDeriv q z).toReal) z ∂q = α.real S := fun S hS => by
    rw [integral_indicator hS]; exact Measure.setIntegral_toReal_rnDeriv h.ac S
  have h2 : ∀ z, Real.exp (B.indicator (fun _ => t) z + lv M (u z)) ≤
      (α.rnDeriv q z).toReal + (t + t ^ 2) * B.indicator (fun z => (α.rnDeriv q z).toReal) z + 3 * (d z + Real.exp (-M)) := fun z => by
    have a1 := lv_exp M (x := u z) (y := (α.rnDeriv q z).toReal) ENNReal.toReal_nonneg
    have a2 : 0 ≤ d z := abs_nonneg _
    have a3 := Real.exp_pos (-(M : ℝ))
    have a4 : (0 : ℝ) ≤ (α.rnDeriv q z).toReal := ENNReal.toReal_nonneg
    have a1' : Real.exp (lv M (u z)) ≤ (α.rnDeriv q z).toReal + d z + Real.exp (-M) := a1
    rw [Real.exp_add]
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      calc _ ≤ Real.exp t * ((α.rnDeriv q z).toReal + d z + Real.exp (-M)) := mul_le_mul_of_nonneg_left a1' (Real.exp_pos _).le
        _ = Real.exp t * (α.rnDeriv q z).toReal + Real.exp t * (d z + Real.exp (-M)) := by ring
        _ ≤ (1 + t + t ^ 2) * (α.rnDeriv q z).toReal + 3 * (d z + Real.exp (-M)) :=
          add_le_add (mul_le_mul_of_nonneg_right et2 a4) (mul_le_mul_of_nonneg_right et (by positivity))
        _ = _ := by ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, Real.exp_zero, one_mul]
      linarith
  have j1 : Integrable (fun z => (t + t ^ 2) * B.indicator (fun z => (α.rnDeriv q z).toReal) z) q := (iρ.indicator hB).const_mul _
  have j2 : Integrable (fun z => (α.rnDeriv q z).toReal + (t + t ^ 2) * B.indicator (fun z => (α.rnDeriv q z).toReal) z) q := iρ.add j1
  have j3 : Integrable (fun z => d z + Real.exp (-M)) q := id.add (integrable_const _)
  refine (integral_mono_of_nonneg (.of_forall fun z => (Real.exp_pos _).le) (j2.add (j3.const_mul 3)) (.of_forall h2)).trans ?_
  show ∫ z, ((α.rnDeriv q z).toReal + (t + t ^ 2) * B.indicator (fun z => (α.rnDeriv q z).toReal) z + 3 * (d z + Real.exp (-M))) ∂q ≤ _
  rw [integral_add j2 (j3.const_mul 3), integral_add iρ j1, integral_const_mul, integral_const_mul, hs B hB,
    integral_add id (integrable_const _), Measure.integral_toReal_rnDeriv h.ac, probReal_univ, integral_const, smul_eq_mul]
  have b1 : q.real univ ≤ C := ENNReal.toReal_le_of_le_ofReal hC.le h.mass
  have b2 := mul_le_mul_of_nonneg_right b1 (Real.exp_pos (-(M : ℝ))).le
  linarith

end Ent

/-- **An almost symmetric density gives an almost symmetric law.** -/
theorem symStep : SymStep := by
  intro C c hC hc η hη
  have he : Real.exp (-c) < 1 := exp_small (by linarith)
  set t := min (η / 2) 1 with ht
  have ht0 : 0 < t := lt_min (by positivity) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have ht2 : t ≤ η / 2 := min_le_left _ _
  set δ := t * η / 2 / 5 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge |Real.log C|
  have lim : ∀ (a : ℝ) {b : ℝ}, 0 < b → Tendsto (fun N : ℕ => a * Real.exp (-b * N)) atTop (𝓝 0) := fun a b hb => by
    have h2 : Tendsto (fun N : ℕ => -b * (N : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul a
  obtain ⟨N₁, hN₁, hN₂⟩ := (((lim (C / (1 - Real.exp (-c))) hc).eventually (gt_mem_nhds hδ0)).and
    ((lim (3 * C) one_pos).eventually (gt_mem_nhds hδ0))).exists
  set M := m + N₁ with hM
  obtain ⟨N, hN⟩ := ((lim (2 * M * C) hc).eventually (gt_mem_nhds hδ0)).exists
  set R := C * Real.exp N * Real.exp M + 2 * M + 3 with hR
  have hR0 : 0 < R := by positivity
  refine ⟨δ / R, by positivity, ?_⟩
  intro Z E _ _ α q σ r w h u hu hu0 h1 h2 B hB
  have := h.fin; have := h.prob
  set ε := δ / R with hε
  have hε0 : 0 < ε := by positivity
  have hεR : ε * R = δ := div_mul_cancel₀ _ hR0.ne'
  have mg : Measurable fun z => B.indicator (fun _ => t) z + lv M (u z) :=
    (measurable_const.indicator hB).add ((measurable_lv M).comp hu)
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have bB : ∀ z, |B.indicator (fun _ => t) z| ≤ t := fun z => by
    by_cases hz : z ∈ B
    · simp [hz, abs_of_pos ht0]
    · simp [hz, ht0.le]
  have h3 := h.main hC hc mg (B := t + M) fun z => (abs_add_le _ _).trans (add_le_add (bB z) (lv_abs M _))
  have il : ∀ {v : Z → ℝ}, Measurable v → Integrable (fun z => lv M (v z)) α := fun hv =>
    Integrable.of_bound ((measurable_lv M).comp hv).aestronglyMeasurable M (.of_forall fun z => lv_abs _ _)
  have e1 : ∫ z, (B.indicator (fun _ => t) (σ z) + lv M (u (σ z))) ∂α = t * α.real (σ ⁻¹' B) + ∫ z, lv M (u (σ z)) ∂α := by
    have : (fun z => B.indicator (fun _ => t) (σ z)) = (σ ⁻¹' B).indicator fun _ => t := rfl
    have i1 : Integrable (fun z => B.indicator (fun _ => t) (σ z)) α := by
      rw [this]; exact (integrable_const _).indicator (h.mσ hB)
    have i2 : Integrable (fun z => lv M (u (σ z))) α := il (hu.comp h.mσ)
    rw [integral_add i1 i2, this,
      integral_indicator_const _ (h.mσ hB), smul_eq_mul, mul_comm t]
  have h4 := h.err hC M N hu hε0.le h1
  have h5 := h.up_tail hC hc hm N₁
  have h6 := h.moment hC M hu hε0.le ht0.le ht1 h1 hB
  have h7 := law_diff hu (hu.comp h.mσ) (ε := ε) (fun B hB => h2 B hB) (measurable_lv M) hM0 (lv_abs M)
  have mρ : Measurable fun z => (α.rnDeriv q z).toReal := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have iℓ := h.ell_int hC hc
  have h8 : ∫ z, (lv M (α.rnDeriv q z).toReal - lv M (u z)) ∂α ≤ ∫ z, |lv M (α.rnDeriv q z).toReal - lv M (u z)| ∂α :=
    integral_mono ((il mρ).sub (il hu)) ((il mρ).sub (il hu)).abs fun z => le_abs_self _
  rw [integral_sub (il mρ) (il hu)] at h8
  rw [integral_sub iℓ (il mρ)] at h5
  have h9 : Real.log (∫ z, Real.exp (B.indicator (fun _ => t) z + lv M (u z)) ∂q) ≤
      (t + t ^ 2) * α.real B + 3 * (ε + C * Real.exp (-M)) := by
    rcases eq_or_lt_of_le (integral_nonneg fun z => (Real.exp_pos _).le :
      0 ≤ ∫ z, Real.exp (B.indicator (fun _ => t) z + lv M (u z)) ∂q) with h0 | h0
    · rw [← h0, Real.log_zero]; positivity
    · have := Real.log_le_sub_one_of_pos h0; linarith
  have h10 : α.real B ≤ 1 := measureReal_le_one
  have h11 := (abs_le.1 h7).2
  have h11' : ∫ z, lv M (u z) ∂α - ∫ z, lv M (u (σ z)) ∂α ≤ ε * (2 * M) := h11
  rw [e1] at h3
  have k1 : C * Real.exp (-c * N₁) / (1 - Real.exp (-c)) < δ := by rw [mul_div_right_comm]; exact hN₁
  have k2 : 3 * C * Real.exp (-M) < δ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hN₂
    have : (N₁ : ℝ) ≤ M := by exact_mod_cast Nat.le_add_left _ _
    linarith
  have k3 : ε * (C * Real.exp N * Real.exp M) + ε * (2 * M) + 3 * ε = δ := by rw [← hεR, hR]; ring
  have k4 : t ^ 2 * α.real B ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have h12 : t * α.real (σ ⁻¹' B) ≤ t * (α.real B + η) := by
    have q1 : C * Real.exp N * Real.exp M * ε = ε * (C * Real.exp N * Real.exp M) := by ring
    have q2 : 2 * (M : ℝ) * (C * Real.exp (-c * N)) = 2 * M * C * Real.exp (-c * N) := by ring
    have q3 : 5 * δ = t * η / 2 := by rw [hδ]; ring
    have q4 : t ^ 2 ≤ t * η / 2 := by
      have := mul_le_mul_of_nonneg_left ht2 ht0.le; rw [sq]; linarith
    have q5 : (t + t ^ 2) * α.real B + 3 * (ε + C * Real.exp (-M)) =
      t * α.real B + t ^ 2 * α.real B + 3 * ε + 3 * C * Real.exp (-M) := by ring
    rw [q5] at h9
    rw [q1, q2] at h4
    rw [mul_add]
    linarith
  have h13 : α.real (σ ⁻¹' B) ≤ α.real B + η := le_of_mul_le_mul_left h12 ht0
  rw [← ofReal_measureReal (measure_ne_top α (σ ⁻¹' B)), ← ofReal_measureReal (measure_ne_top α B),
    ← ENNReal.ofReal_add measureReal_nonneg hη.le]
  exact ENNReal.ofReal_le_ofReal h13

end IGBlueprint.Lib.N12_2Fin
