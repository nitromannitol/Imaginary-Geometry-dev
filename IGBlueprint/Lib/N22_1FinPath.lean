import IGBlueprint.CompactExits
import IGBlueprint.Lib.N21_3Rec

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 22.1: the separator of a ray that is coherent up to a time

Coherence with the old boundary points up to time `T` forces the separator to be continuous on
`(-∞, T]` (`continuousOn_X`). The flow estimates are those of `N21_3FinPath`, repeated for a ray
which is only coherent up to `T`. -/

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 GapPath

theorem fullTurn_eq : fullTurn = 2 * π := rfl

/-- The angle flow with the clamped drift from time `s`. -/
def flowAt (U : ℝ → ℝ) (ε s x t : ℝ) : ℝ :=
  pathSol (gDrift 1 0 ε) x (fun r => U (s + r) - U s) (t - s)

section Flow

variable {U : ℝ → ℝ} (hU : Continuous U) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
include hU hε hεπ

omit hε hεπ in
theorem continuous_incr (s : ℝ) : Continuous fun r => U (s + r) - U s := by fun_prop

omit hU in
theorem adm : Admissible (gDrift 1 0 ε) := admissible_gDrift zero_le_one hε hεπ

theorem flowAt_eq (s x : ℝ) {t : ℝ} (ht : s ≤ t) :
    flowAt U ε s x t = x + (U t - U s) +
      ∫ r in (0 : ℝ)..(t - s), gDrift 1 0 ε (flowAt U ε s x (s + r)) := by
  have h := pathSol_eq (x := x) (adm hε hεπ) (continuous_incr hU s) (sub_nonneg.2 ht)
  unfold flowAt
  rw [h]
  simp only [add_sub_cancel, add_sub_cancel_left]

theorem flowAt_self (s x : ℝ) : flowAt U ε s x s = x := by
  rw [flowAt_eq hU hε hεπ s x le_rfl]; simp

theorem abs_flowAt_sub_le (s x : ℝ) {t : ℝ} (ht : s ≤ t) :
    |flowAt U ε s x t - x| ≤ |U t - U s| + Real.cot (ε / 2) * (t - s) := by
  rw [flowAt_eq hU hε hεπ s x ht]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t - s)
    (f := fun r => gDrift 1 0 ε (flowAt U ε s x (s + r))) (C := Real.cot (ε / 2)) fun r _ => by
      have := abs_gDrift_le (a := 1) (m := 0) zero_le_one hε hεπ (flowAt U ε s x (s + r))
      simpa using this
  rw [sub_zero, abs_of_nonneg (sub_nonneg.2 ht), Real.norm_eq_abs] at h
  calc |x + (U t - U s) + _ - x| = |(U t - U s) +
        ∫ r in (0 : ℝ)..(t - s), gDrift 1 0 ε (flowAt U ε s x (s + r))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right h _)

theorem abs_flowAt_sub_flowAt_le (s x y : ℝ) {t : ℝ} (ht : s ≤ t) :
    |flowAt U ε s x t - flowAt U ε s y t| ≤ |x - y| := by
  have hw := continuous_incr hU s
  have hb := adm hε hεπ
  have h := abs_sub_le_exp (b := gDrift 1 0 ε) (continuous_gDrift zero_le_one hε hεπ) (κ := 0)
    (T := t - s) (x := x) (y := y) le_rfl
    (continuousOn_pathSol (x := x) hb hw (sub_nonneg.2 ht))
    (continuousOn_pathSol (x := y) hb hw (sub_nonneg.2 ht))
    (fun r hr => pathSol_eq hb hw hr.1) (fun r hr => pathSol_eq hb hw hr.1)
    (fun r _ => antitone_mul_le (antitone_gDrift zero_le_one hε hεπ.le) _ _) (t - s)
    ⟨sub_nonneg.2 ht, le_rfl⟩
  simpa [flowAt] using h

/-- The flow without the driver is differentiable. -/
theorem hasDerivWithinAt_flowAt (s x : ℝ) {t : ℝ} (hst : s ≤ t) {u : ℝ} (hu : u ∈ Icc s t) :
    HasDerivWithinAt (fun v => flowAt U ε s x v - U v) (gDrift 1 0 ε (flowAt U ε s x u))
      (Icc s t) u := by
  have hw := continuous_incr hU s
  have h := uncSol_hasDerivWithinAt (x := x) (adm hε hεπ) hw (sub_nonneg.2 hst) (u - s)
    ⟨sub_nonneg.2 hu.1, sub_le_sub_right hu.2 s⟩
  have h2 : HasDerivWithinAt (fun v : ℝ => v - s) 1 (Icc s t) u :=
    ((hasDerivAt_id u).sub_const s).hasDerivWithinAt
  have hm : MapsTo (fun v : ℝ => v - s) (Icc s t) (Icc 0 (t - s)) := fun v hv =>
    ⟨sub_nonneg.2 hv.1, sub_le_sub_right hv.2 s⟩
  have h3 := HasDerivWithinAt.comp u h h2 hm
  rw [mul_one] at h3
  refine (h3.sub_const (U s)).congr_of_mem (fun v _ => ?_) hu
  simp only [flowAt, pathSol, Function.comp, add_sub_cancel]
  ring

end Flow

/-- A flow line inside the clamp is an old point. -/
theorem oldPoint_flowAt {e : PlaneRay} (hU : Continuous e.U) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    {s t x : ℝ} (hst : s ≤ t) (hin : ∀ u ∈ Icc s t, flowAt e.U ε s x u ∈ Icc ε (2 * π - ε)) :
    e.oldPoint s t x (flowAt e.U ε s x t) := by
  refine ⟨fun v => flowAt e.U ε s x v - e.U v, ?_, by simp, fun u hu => ⟨?_, ?_⟩⟩
  · show flowAt e.U ε s x s - e.U s + e.U s = x
    rw [flowAt_self hU hε hεπ]; ring
  · show flowAt e.U ε s x u - e.U u + e.U u ∈ Ioo 0 fullTurn
    rw [sub_add_cancel, fullTurn_eq]
    exact ⟨hε.trans_le (hin u hu).1, by linarith [(hin u hu).2]⟩
  · show HasDerivWithinAt _ (Real.cot ((flowAt e.U ε s x u - e.U u + e.U u) / 2)) _ _
    rw [sub_add_cancel]
    have h := hasDerivWithinAt_flowAt hU hε hεπ s x hst hu
    rwa [gDrift_of_mem (hin u hu), one_mul, sub_zero] at h

/-- Uniform smallness of the flow displacement near a time. -/
theorem exists_disp {U : ℝ → ℝ} (hU : Continuous U) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) (τ : ℝ) :
    ∃ δ > 0, ∀ s ∈ Icc (τ - δ) (τ + δ), ∀ t ∈ Icc (τ - δ) (τ + δ), s ≤ t → ∀ x,
      |flowAt U ε s x t - x| < ε := by
  have hc0 : 0 ≤ Real.cot (ε / 2) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 (hU.continuousAt (x := τ)) (ε / 4)
    (by positivity)
  refine ⟨min (δ₁ / 2) (ε / (4 * (Real.cot (ε / 2) + 1))), by positivity, ?_⟩
  intro s hs t ht hst x
  set δ := min (δ₁ / 2) (ε / (4 * (Real.cot (ε / 2) + 1))) with hδ
  have hδa : δ ≤ δ₁ / 2 := min_le_left _ _
  have hδb : δ ≤ ε / (4 * (Real.cot (ε / 2) + 1)) := min_le_right _ _
  have hn : ∀ u ∈ Icc (τ - δ) (τ + δ), |U u - U τ| < ε / 4 := fun u hu => by
    have := h1 (x := u) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    rwa [Real.dist_eq] at this
  have h2 : |U t - U s| < ε / 2 := by
    have a := abs_lt.1 (hn s hs)
    have b := abs_lt.1 (hn t ht)
    rw [abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have h3 : Real.cot (ε / 2) * (t - s) ≤ ε / 2 := by
    have h4 : t - s ≤ 2 * δ := by linarith [hs.1, ht.2]
    have h5 : (Real.cot (ε / 2) + 1) * δ ≤ ε / 4 := by
      rw [le_div_iff₀ (by positivity)] at hδb
      linarith
    have h6 : 0 ≤ δ := by
      have := hs.1.trans hs.2; linarith
    nlinarith
  exact (abs_flowAt_sub_le hU hε hεπ s x hst).trans_lt (by linarith)

section Coherent

variable {e : PlaneRay} (hU : Continuous e.U) {ε : ℝ} (hε : 0 < ε) (hεπ : 4 * ε < π)
include hU hε hεπ

/-- Old points near a time are reached from both ends. -/
theorem old_near (τ : ℝ) : ∃ δ > 0, ∀ s ∈ Icc (τ - δ) (τ + δ), ∀ t ∈ Icc (τ - δ) (τ + δ), s ≤ t →
    (∀ x ∈ Icc (2 * ε) (2 * π - 2 * ε), e.oldPoint s t x (flowAt e.U ε s x t) ∧
      |flowAt e.U ε s x t - x| < ε) ∧
    ∀ y ∈ Icc (3 * ε) (2 * π - 3 * ε), ∃ x, e.oldPoint s t x y ∧ |x - y| < ε := by
  have hεπ' : ε < π := by linarith
  obtain ⟨δ, hδ, h⟩ := exists_disp hU hε hεπ' τ
  refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
  have hold : ∀ x ∈ Icc (2 * ε) (2 * π - 2 * ε), e.oldPoint s t x (flowAt e.U ε s x t) :=
    fun x hx => oldPoint_flowAt hU hε hεπ' hst fun u hu => by
      have := abs_lt.1 (h s hs u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ hu.1 x)
      constructor <;> linarith [hx.1, hx.2, this.1, this.2]
  refine ⟨fun x hx => ⟨hold x hx, h s hs t ht hst x⟩, fun y hy => ?_⟩
  have hc : ContinuousOn (fun x => flowAt e.U ε s x t) (Icc (y - ε) (y + ε)) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x x' => ?_).continuous.continuousOn
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact abs_flowAt_sub_flowAt_le hU hε hεπ' s x x' hst
  have h1 := abs_lt.1 (h s hs t ht hst (y - ε))
  have h2 := abs_lt.1 (h s hs t ht hst (y + ε))
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (by linarith) hc
    (show y ∈ Icc (flowAt e.U ε s (y - ε) t) (flowAt e.U ε s (y + ε) t) from
      ⟨by linarith [h1.2], by linarith [h2.1]⟩)
  have hx' : x ∈ Icc (2 * ε) (2 * π - 2 * ε) :=
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  refine ⟨x, hxy ▸ hold x hx', ?_⟩
  have := h s hs t ht hst x
  simp only at hxy
  rwa [hxy, abs_sub_comm] at this

end Coherent

section Cut

variable {e : PlaneRay} {T : ℝ} (hU : Continuous e.U) (hX : ∀ t ≤ T, e.X t ∈ Icc 0 fullTurn)
  (hco : e.coherentTo T)
include hU hX hco

omit hU hco in
theorem cut_mem {t : ℝ} (ht : t ≤ T) : e.cut t ∈ Icc 0 (2 * π) := by
  have := hX t ht
  rw [fullTurn_eq] at this
  unfold PlaneRay.cut
  rw [fullTurn_eq]
  constructor <;> linarith [this.1, this.2]

theorem continuousOn_cut : ContinuousOn e.cut (Iic T) := by
  refine Metric.continuousOn_iff.2 fun τ hτT η hη => ?_
  set ε := min (η / 8) (π / 5) with hεd
  have hε : 0 < ε := by positivity
  have hεπ : 4 * ε < π := by
    have : ε ≤ π / 5 := min_le_right _ _
    linarith [Real.pi_pos]
  have hεη : 8 * ε ≤ η := by
    have : ε ≤ η / 8 := min_le_left _ _
    linarith
  obtain ⟨δ, hδ, h⟩ := old_near hU hε hεπ τ
  have hτ : τ ∈ Icc (τ - δ) (τ + δ) := ⟨by linarith, by linarith⟩
  have h0 := cut_mem hX hτT
  refine ⟨δ, hδ, fun t htT ht => ?_⟩
  rw [Real.dist_eq] at ht
  have ht' := abs_lt.1 ht
  have htI : t ∈ Icc (τ - δ) (τ + δ) := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have h0t := cut_mem hX htT
  -- lower bound
  have low : e.cut τ - 4 * ε ≤ e.cut t := by
    by_cases hy : 4 * ε ≤ e.cut τ
    · set y := e.cut τ - ε with hyd
      have hyI : y ∈ Icc (3 * ε) (2 * π - 3 * ε) ∨ 2 * π - 3 * ε < y := by
        by_cases hh : y ≤ 2 * π - 3 * ε
        · exact Or.inl ⟨by linarith, hh⟩
        · exact Or.inr (not_le.1 hh)
      set y' := min y (2 * π - 3 * ε) with hy'
      have hy'I : y' ∈ Icc (3 * ε) (2 * π - 3 * ε) :=
        ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩
      have hy'l : e.cut τ - 3 * ε ≤ y' := le_min (by linarith) (by linarith [h0.2])
      have hy'u : y' < e.cut τ := (min_le_left _ _).trans_lt (by linarith)
      rcases lt_trichotomy t τ with hlt | heq | hgt
      · obtain ⟨x, hx, hxy⟩ := (h t htI τ hτ hlt.le).2 y' hy'I
        have hc := (hco t τ hlt hτT x y' hx).2
        have : ¬ e.cut t < x := fun hh => absurd (hc hh) (not_lt.2 hy'u.le)
        have := abs_lt.1 hxy
        linarith [not_lt.1 ‹¬ e.cut t < x›, this.1]
      · subst heq; linarith
      · have hy2 : y' ∈ Icc (2 * ε) (2 * π - 2 * ε) :=
          ⟨by linarith [hy'I.1], by linarith [hy'I.2]⟩
        obtain ⟨hx, hxy⟩ := (h τ hτ t htI hgt.le).1 y' hy2
        have hc := (hco τ t hgt htT _ _ hx).1 hy'u
        have := abs_lt.1 hxy
        linarith [this.1]
    · linarith [h0t.1]
  have up : e.cut t ≤ e.cut τ + 4 * ε := by
    by_cases hy : e.cut τ ≤ 2 * π - 4 * ε
    · set y' := max (e.cut τ + ε) (3 * ε) with hy'
      have hy'I : y' ∈ Icc (3 * ε) (2 * π - 3 * ε) :=
        ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
      have hy'l : y' ≤ e.cut τ + 3 * ε := max_le (by linarith) (by linarith [h0.1])
      have hy'u : e.cut τ < y' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      rcases lt_trichotomy t τ with hlt | heq | hgt
      · obtain ⟨x, hx, hxy⟩ := (h t htI τ hτ hlt.le).2 y' hy'I
        have hc := (hco t τ hlt hτT x y' hx).1
        have : ¬ x < e.cut t := fun hh => absurd (hc hh) (not_lt.2 hy'u.le)
        have := abs_lt.1 hxy
        linarith [not_lt.1 ‹¬ x < e.cut t›, this.2]
      · subst heq; linarith
      · have hy2 : y' ∈ Icc (2 * ε) (2 * π - 2 * ε) :=
          ⟨by linarith [hy'I.1], by linarith [hy'I.2]⟩
        obtain ⟨hx, hxy⟩ := (h τ hτ t htI hgt.le).1 y' hy2
        have hc := (hco τ t hgt htT _ _ hx).2 hy'u
        have := abs_lt.1 hxy
        linarith [this.2]
    · linarith [h0t.2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The separator of a coherent ray is continuous up to the coherence time.** -/
theorem continuousOn_X : ContinuousOn e.X (Iic T) := by
  have h := continuousOn_cut hU hX hco
  have : e.X = fun t => fullTurn - e.cut t := by funext t; simp [PlaneRay.cut]
  rw [this]; exact continuousOn_const.sub h

end Cut

end IGBlueprint.Lib.N22_1Fin
