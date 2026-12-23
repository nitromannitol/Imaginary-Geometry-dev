import IGBlueprint.Lib.N66_2FinDefs
import IGBlueprint.Lib.GapPath
import InteractingSLE.Stochastic.Bessel.Regularized

/-!
# Node 66.2: the chordal flow in the local capacity, run backward

`RFlow.sep`: two real solutions separate backward in time. `exists_rflow`: from a real point on the right of the driver the backward solution
exists until its distance to the driver is a given small number. `Flow.eq_end`: a solution is determined by its last value.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath

theorem cont_real {W : ℝ≥0 → ℝ} (hW : Continuous W) : Continuous fun u : ℝ => W u.toNNReal := hW.comp continuous_real_toNNReal

/-- A product with vanishing derivative is constant. -/
theorem const_of_deriv {s t : ℝ} {E : ℝ → ℂ} (h : ∀ r ∈ Icc s t, HasDerivWithinAt E 0 (Icc s t) r) :
    ∀ r ∈ Icc s t, E r = E t := fun r hr => by
  have h1 := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h (fun x _ => by simp) ⟨hr.1.trans hr.2, le_rfl⟩ hr
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  exact h1

/-- **The linear equation**, solved from its last value. -/
theorem lin {s t : ℝ} (hst : s ≤ t) {D k : ℝ → ℂ} (hk : ContinuousOn k (Icc s t))
    (hD : ∀ r ∈ Icc s t, HasDerivWithinAt D (k r * D r) (Icc s t) r) :
    ∃ k' : ℝ → ℂ, Continuous k' ∧ EqOn k' k (Icc s t) ∧ ∀ r ∈ Icc s t, D r = D t * Complex.exp (∫ u in t..r, k' u) := by
  let k' : ℝ → ℂ := IccExtend hst ((Icc s t).domRestrict k)
  have hk' : Continuous k' := (continuousOn_iff_continuous_domRestrict.1 hk).Icc_extend'
  have he : EqOn k' k (Icc s t) := fun r hr => by
    simp only [k', IccExtend_of_mem hst _ hr]; rfl
  refine ⟨k', hk', he, fun r hr => ?_⟩
  have h1 : ∀ r ∈ Icc s t, HasDerivWithinAt (fun r => D r * Complex.exp (-∫ u in t..r, k' u)) 0 (Icc s t) r := fun r hr => by
    have h2 : HasDerivAt (fun r => ∫ u in t..r, k' u) (k' r) r := intervalIntegral.integral_hasDerivAt_right
      (hk'.intervalIntegrable _ _) hk'.aestronglyMeasurable.stronglyMeasurableAtFilter hk'.continuousAt
    refine ((hD r hr).mul h2.neg.cexp.hasDerivWithinAt).congr_deriv ?_
    rw [he hr]; ring
  have h3 := const_of_deriv h1 r hr
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at h3
  rw [← h3, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

section
variable {W : ℝ≥0 → ℝ} {s t : ℝ≥0}

theorem Flow.contX {X : ℝ → ℂ} (h : Flow W s t X) : ContinuousOn X (Icc (s : ℝ) t) := fun r hr => (h r hr).2.continuousWithinAt

theorem Flow.mono {X : ℝ → ℂ} (h : Flow W s t X) {s' t' : ℝ≥0} (h1 : s ≤ s') (h2 : t' ≤ t) : Flow W s' t' X := fun r hr =>
  have hr' : r ∈ Icc (s : ℝ) t := ⟨(NNReal.coe_le_coe.2 h1).trans hr.1, hr.2.trans (NNReal.coe_le_coe.2 h2)⟩
  ⟨(h r hr').1, (h r hr').2.mono (Icc_subset_Icc (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 h2))⟩

theorem RFlow.mono {X : ℝ → ℝ} (h : RFlow W s t X) {s' t' : ℝ≥0} (h1 : s ≤ s') (h2 : t' ≤ t) : RFlow W s' t' X := fun r hr =>
  have hr' : r ∈ Icc (s : ℝ) t := ⟨(NNReal.coe_le_coe.2 h1).trans hr.1, hr.2.trans (NNReal.coe_le_coe.2 h2)⟩
  ⟨(h r hr').1, (h r hr').2.mono (Icc_subset_Icc (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 h2))⟩

theorem RFlow.contX {X : ℝ → ℝ} (h : RFlow W s t X) : ContinuousOn X (Icc (s : ℝ) t) := fun r hr => (h r hr).2.continuousWithinAt

theorem RFlow.flow {X : ℝ → ℝ} (h : RFlow W s t X) : Flow W s t fun r => (X r : ℂ) := fun r hr => by
  refine ⟨fun he => (h r hr).1.ne' (Complex.ofReal_injective he), (h r hr).2.ofReal_comp.congr_deriv ?_⟩
  push_cast; rfl

/-- The difference of two solutions. -/
theorem Flow.diff (hW : Continuous W) (hst : s ≤ t) {X Y : ℝ → ℂ} (hX : Flow W s t X) (hY : Flow W s t Y) :
    ∃ k : ℝ → ℂ, Continuous k ∧ (∀ r ∈ Icc (s : ℝ) t, k r = -(2 / ((X r - W r.toNNReal) * (Y r - W r.toNNReal)))) ∧
      ∀ r ∈ Icc (s : ℝ) t, Y r - X r = (Y t - X t) * Complex.exp (∫ u in (t : ℝ)..r, k u) := by
  have hc : ContinuousOn (fun r : ℝ => (W r.toNNReal : ℂ)) (Icc (s : ℝ) t) := (Complex.continuous_ofReal.comp (cont_real hW)).continuousOn
  have h0 : ∀ r ∈ Icc (s : ℝ) t, X r - W r.toNNReal ≠ 0 ∧ Y r - W r.toNNReal ≠ 0 := fun r hr =>
    ⟨sub_ne_zero.2 (hX r hr).1, sub_ne_zero.2 (hY r hr).1⟩
  refine lin (NNReal.coe_le_coe.2 hst) (D := fun r => Y r - X r) ((continuousOn_const.div ((hX.contX.sub hc).mul (hY.contX.sub hc)) fun r hr =>
    mul_ne_zero (h0 r hr).1 (h0 r hr).2).neg) fun r hr => ((hY r hr).2.sub (hX r hr).2).congr_deriv ?_
  obtain ⟨h1, h2⟩ := h0 r hr
  field_simp; ring

/-- **A solution is determined by its last value.** -/
theorem Flow.eq_end (hW : Continuous W) (hst : s ≤ t) {X Y : ℝ → ℂ} (hX : Flow W s t X) (hY : Flow W s t Y) (h : X t = Y t) :
    EqOn X Y (Icc (s : ℝ) t) := fun r hr => by
  obtain ⟨k, -, -, h1⟩ := hX.diff hW hst hY
  have := h1 r hr
  rw [h, sub_self, zero_mul, sub_eq_zero] at this
  exact this.symm

/-- **Two real solutions separate backward in time.** -/
theorem RFlow.sep (hW : Continuous W) (hst : s ≤ t) {X Y : ℝ → ℝ} (hX : RFlow W s t X) (hY : RFlow W s t Y) (h : X t ≤ Y t) :
    ∀ r ∈ Icc (s : ℝ) t, Y t - X t ≤ Y r - X r := fun r hr => by
  obtain ⟨k, hk, hke, h1⟩ := hX.flow.diff hW hst hY.flow
  have h2 := h1 r hr
  let q : ℝ → ℝ := fun u => (k u).re
  have hq : ∀ u ∈ Icc (s : ℝ) t, k u = (q u : ℂ) ∧ q u ≤ 0 := fun u hu => by
    have e : k u = ((-(2 / ((X u - W u.toNNReal) * (Y u - W u.toNNReal))) : ℝ) : ℂ) := by rw [hke u hu]; push_cast; rfl
    have e' : q u = -(2 / ((X u - W u.toNNReal) * (Y u - W u.toNNReal))) := by simp only [q]; rw [e, Complex.ofReal_re]
    refine ⟨by rw [e', e], ?_⟩
    rw [e', neg_nonpos]
    exact div_nonneg zero_le_two (mul_nonneg (sub_pos.2 (hX u hu).1).le (sub_pos.2 (hY u hu).1).le)
  have h3 : ∫ u in (t : ℝ)..r, k u = ((∫ u in (t : ℝ)..r, q u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => (hq u ?_).1
    rw [uIcc_of_ge hr.2] at hu
    exact ⟨hr.1.trans hu.1, hu.2⟩
  have h4 : 0 ≤ ∫ u in (t : ℝ)..r, q u := by
    rw [intervalIntegral.integral_symm, neg_nonneg]
    have h5 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := fun u => -q u) hr.2 fun u hu =>
      neg_nonneg.2 (hq u ⟨hr.1.trans hu.1, hu.2⟩).2
    rw [intervalIntegral.integral_neg] at h5; linarith
  rw [h3] at h2
  have h5 : Y r - X r = (Y t - X t) * Real.exp (∫ u in (t : ℝ)..r, q u) := by exact_mod_cast h2
  rw [h5]
  exact le_mul_of_one_le_right (sub_nonneg.2 h) (Real.one_le_exp h4)

/-- **The backward solution exists until it is near the driver.** -/
theorem exists_rflow (hW : Continuous W) (T : ℝ≥0) {x ε : ℝ} (hε : 0 < ε) (hx : ε ≤ x - W T) :
    ∃ s ≤ T, ∃ X : ℝ → ℝ, RFlow W s T X ∧ X T = x ∧ (∀ r ∈ Icc (s : ℝ) T, ε ≤ X r - W r.toNNReal) ∧ (s = 0 ∨ X s - W s = ε) := by
  have hT : (0 : ℝ) ≤ T := T.2
  let g : ℝ → ℝ := fun u => W u.toNNReal
  have hg : Continuous g := cont_real hW
  have hgT : g T = W T := by simp only [g, Real.toNNReal_coe]
  let y0 := x - W T
  let w : ℝ → ℝ := fun r => -(g (T - r) - g T)
  have hw : Continuous w := ((hg.comp (continuous_const.sub continuous_id)).sub continuous_const).neg
  let b : ℝ → ℝ := fun x => -InteractingSLE.Bessel.regDrift 2 ε x
  have hb : Admissible b := ⟨⟨_, (InteractingSLE.Bessel.lipschitzWith_regDrift zero_le_two hε).neg⟩, 2 / ε, fun y => by
    simpa only [b, abs_neg] using InteractingSLE.Bessel.abs_regDrift_le zero_le_two hε y⟩
  let X := pathSol b y0 w
  let U := uncSol b y0 w
  have hX0 : X 0 = y0 := by
    change uncSol b y0 w 0 + w 0 = y0
    rw [uncSol_zero hb hw]
    simp [w]
  have hXc : ContinuousOn X (Icc 0 (T : ℝ)) := continuousOn_pathSol hb hw hT
  have hU := uncSol_hasDerivWithinAt (x := y0) hb hw hT
  let Θ : ℝ → ℝ := fun u => U (T - u) + W T
  have hrel (u : ℝ) : Θ u - W u.toNNReal = X (T - u) := by
    change U (T - u) + W T - W u.toNNReal = U (T - u) + -(g (T - (T - u)) - g T)
    rw [hgT, sub_sub_cancel]
    ring
  have hΘT : Θ T = x := by
    change U (T - T) + W T = x
    rw [sub_self, show U 0 = y0 from uncSol_zero hb hw]
    simp only [y0]; ring
  have hchar : ∀ s : ℝ≥0, s ≤ T → (∀ r ∈ Icc (0 : ℝ) (T - s), ε ≤ X r) →
      RFlow W s T Θ ∧ ∀ r ∈ Icc (s : ℝ) T, ε ≤ Θ r - W r.toNNReal := by
    intro s hs hin
    have hr : ∀ u ∈ Icc (s : ℝ) T, (T : ℝ) - u ∈ Icc (0 : ℝ) (T - s) := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hs' : (T : ℝ) - s ≤ T := by linarith [s.2]
    refine ⟨fun u hu => ?_, fun u hu => by rw [hrel]; exact hin _ (hr u hu)⟩
    have h1 := hU (T - u) ⟨(hr u hu).1, (hr u hu).2.trans hs'⟩
    have h2 : HasDerivWithinAt (fun u : ℝ => (T : ℝ) - u) (-1) (Icc (s : ℝ) T) u :=
      ((hasDerivAt_id u).const_sub (T : ℝ)).hasDerivWithinAt
    have h3 := (h1.comp u h2 (fun c hc => ⟨(hr c hc).1, (hr c hc).2.trans hs'⟩)).add_const (W T)
    have h4 := hin _ (hr u hu)
    refine ⟨?_, h3.congr_deriv ?_⟩
    · have := hrel u; linarith
    · change -InteractingSLE.Bessel.regDrift 2 ε (X (T - u)) * (-1) = _
      rw [hrel, InteractingSLE.Bessel.regDrift, max_eq_left h4]
      ring
  by_cases hall : ∀ r ∈ Icc (0 : ℝ) T, ε ≤ X r
  · obtain ⟨h1, h2⟩ := hchar 0 zero_le (by simpa using hall)
    exact ⟨0, zero_le, Θ, h1, hΘT, h2, Or.inl rfl⟩
  · push Not at hall
    let S := {r ∈ Icc 0 (T : ℝ) | X r ∈ Iic ε}
    have hSc : IsCompact S := by
      have : S = Icc 0 (T : ℝ) ∩ X ⁻¹' (Iic ε) := rfl
      rw [this]
      exact isCompact_Icc.of_isClosed_subset (hXc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    have hSn : S.Nonempty := by obtain ⟨r, hr, h⟩ := hall; exact ⟨r, hr, h.le⟩
    have ha := hSc.sInf_mem hSn
    set a := sInf S
    have hbef : ∀ r ∈ Ico 0 a, ε < X r := by
      intro r hr
      by_contra h
      exact absurd (csInf_le hSc.bddBelow ⟨⟨hr.1, hr.2.le.trans ha.1.2⟩, not_lt.1 h⟩) (not_le_of_gt hr.2)
    have hXa : ε ≤ X a := by
      rcases ha.1.1.eq_or_lt with h | h
      · rw [← h, hX0]; exact hx
      · have hc : ContinuousWithinAt X (Ico 0 a) a := (hXc a ha.1).mono fun u hu => ⟨hu.1, hu.2.le.trans ha.1.2⟩
        have hcl : a ∈ closure (Ico 0 a) := by rw [closure_Ico h.ne]; exact ⟨h.le, le_rfl⟩
        exact closure_minimal (s := X '' Ico 0 a) (t := Ici ε) (by rintro _ ⟨u, hu, rfl⟩; exact (hbef u hu).le) isClosed_Ici
          (hc.mem_closure_image hcl)
    let s : ℝ≥0 := ⟨T - a, by linarith [ha.1.2]⟩
    have hsa : (T : ℝ) - s = a := by show (T : ℝ) - (T - a) = a; ring
    have hsT : s ≤ T := NNReal.coe_le_coe.1 (by show (T : ℝ) - a ≤ T; linarith [ha.1.1])
    obtain ⟨h1, h2⟩ := hchar s hsT fun r hr => by
      rw [hsa] at hr
      rcases hr.2.eq_or_lt with h | h
      · rw [h]; exact hXa
      · exact (hbef r ⟨hr.1, h⟩).le
    refine ⟨s, hsT, Θ, h1, hΘT, h2, Or.inr ?_⟩
    have := hrel s
    rw [hsa, Real.toNNReal_coe] at this
    rw [this]; exact le_antisymm ha.2 hXa

/-- A point beyond a solution has a solution too. -/
theorem RFlow.above (hW : Continuous W) {T : ℝ≥0} (hsT : s ≤ T) {X : ℝ → ℝ} (hX : RFlow W s T X) {y : ℝ} (hy : X T < y) :
    ∃ Y : ℝ → ℝ, RFlow W s T Y ∧ Y T = y := by
  have hsT' : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 hsT
  obtain ⟨r0, hr0, hmin⟩ := (isCompact_Icc (a := (s : ℝ)) (b := T)).exists_isMinOn ⟨s, le_rfl, hsT'⟩
    (hX.contX.sub (cont_real hW).continuousOn)
  set m := X r0 - W r0.toNNReal with hm
  have hm0 : 0 < m := sub_pos.2 (hX r0 hr0).1
  have hmin' : ∀ r ∈ Icc (s : ℝ) T, m ≤ X r - W r.toNNReal := fun r hr => hmin hr
  have h1 := hmin' T ⟨hsT', le_rfl⟩
  rw [Real.toNNReal_coe] at h1
  obtain ⟨s', hs', Y, h2, h3, h4, h5⟩ := exists_rflow hW T (x := y) (half_pos hm0) (by linarith)
  rcases le_or_gt s' s with h | h
  · exact ⟨Y, h2.mono h le_rfl, h3⟩
  · exfalso
    have h6 := (hX.mono h.le le_rfl).sep hW hs' h2 (by rw [h3]; exact hy.le) s' ⟨le_rfl, NNReal.coe_le_coe.2 hs'⟩
    have h7 := hmin' s' ⟨NNReal.coe_le_coe.2 h.le, NNReal.coe_le_coe.2 hs'⟩
    rw [Real.toNNReal_coe] at h7
    rcases h5 with h5 | h5
    · rw [h5] at h; exact absurd h (not_lt.2 zero_le)
    · rw [h3] at h6; linarith

end

end IGBlueprint.Lib.N66_2Fin
