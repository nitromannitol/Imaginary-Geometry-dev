import IGBlueprint.Lib.N49_2FinNstStp
import IGBlueprint.Lib.N49_1Fin

/-!
# Node 50.2, step `LastStep`: the first time of a given gap

`hits_bare`: the gap of the closing mark of the branch to `v` takes each value inside `(0, 2π)`. `hitB`: the first time of the value.
`hitB_stop`: it is a stop of the branch. `cut_ae`: so (49.1) the field in the half-plane of the cut at this time has the law of the plane field, and the
target there has a given argument.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_2Fin (cotInt_sub exists_cls life_eq_top)
open IGBlueprint.Lib.N36_2Fin (Open35_3 J)
open IGBlueprint.Lib.N36_2Fin.Rad (cw legal_cw)
open IGBlueprint.Lib.N49_1Fin
open IGBlueprint.Lib.N49_2Fin (ae_incr path_hits hitU hitU_mem hitU_le meas_hitU)

variable {K ℓ : ℝ} {v u : ℂ}

theorem sum_cw' (α K : ℝ) (f : ℕ → ℝ) : ∑ i : (cw α K).Idx, (cw α K).ρ i * f i = (K - 6) * f 1 := by
  have h : ∑ i : (cw α K).Idx, (cw α K).ρ i * f i = 0 * f 0 + (K - 6) * f 1 + 0 * f 2 := Fin.sum_univ_three (M := ℝ) _
  rw [h]; ring

theorem turn_cw (α K : ℝ) (i : (cw α K).Idx) : (cw α K).offset i = 0 := by
  have : (cw α K).turns i = 0 := by
    obtain ⟨i, hi⟩ := i
    simp only [cw, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  unfold CircleWord.offset; rw [this]; simp

/-- The noise of the branch, with large unit increments of both signs. -/
theorem noise_bare (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) (M : ℝ) : ∀ᵐ g ∂J K, ∃ B : Angle,
    (∀ t, (RT K v g).W t = 2 * v.arg + √K * B t - (K - 6) * cotInt (gp (RT K v g)) t / 2) ∧
      (∃ n : ℕ, M < -(√K * (B ((n:ℝ≥0)+1) - B n))) ∧ ∃ n : ℕ, M < √K * (B ((n:ℝ≥0)+1) - B n) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hq : 0 < √K := Real.sqrt_pos.2 hK0
  refine of_radial h35 hK.1 hv (p := fun r => ∃ B : Angle, (∀ t, r.W t = 2 * v.arg + √K * B t - (K - 6) * cotInt (gp r) t / 2) ∧
    (∃ n : ℕ, M < -(√K * (B ((n:ℝ≥0)+1) - B n))) ∧ ∃ n : ℕ, M < √K * (B ((n:ℝ≥0)+1) - B n)) ?_
  obtain ⟨ε, h0, hc⟩ := exists_cls (legal_cw hK.1 (arg_mem' hv))
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := N21_1Pair.exists_radialCode_experiment (μ := 0 / √K) hK0 hc.ord (hc.not_killed h0)
  rw [← hL]
  refine N21_1Pair.ae_radial_of_experiment hX.2.1 hXc ?_
  have i1 := ae_incr hX.2.2.1 (O := {x | M < -(√K * x)}) (isOpen_lt continuous_const (by fun_prop)) ⟨-((|M|+1)/√K), by
    show M < -(√K * -((|M|+1)/√K)); rw [mul_neg, neg_neg, mul_div_cancel₀ _ hq.ne']; linarith [le_abs_self M]⟩
  have i2 := ae_incr hX.2.2.1 (O := {x | M < √K * x}) (isOpen_lt continuous_const (by fun_prop)) ⟨(|M|+1)/√K, by
    show M < √K * ((|M|+1)/√K); rw [mul_div_cancel₀ _ hq.ne']; linarith [le_abs_self M]⟩
  filter_upwards [hX.2.2.2.2, i1, i2] with c hs j1 j2
  have hl := life_eq_top h0 hc hs (N21_1Pair.codeNoise_zero c)
  refine ⟨fun t => N21_1Pair.codeNoise t c, fun t => ?_, j1, j2⟩
  have h2 := (hs.2 t (by rw [hl]; exact le_top)).2.2.2
  have h3 : ∑ i : (cw v.arg K).Idx, (cw v.arg K).ρ i * cotInt ((X c).gap (cw v.arg K) i) t = (K - 6) * cotInt (gp (X c)) t := by
    rw [show gp (X c) = N49_2Fin.gq 1 (X c) from rfl, ← sum_cw' v.arg K fun i => cotInt (N49_2Fin.gq i (X c)) t]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (X c).gap (cw v.arg K) i = N49_2Fin.gq i (X c) := by
      funext t
      show (X c).V i t + (cw v.arg K).offset i - (X c).W t = _
      rw [turn_cw, add_zero]; rfl
    rw [this]
  rw [h3] at h2
  rw [h2, show (cw v.arg K).w = 2 * v.arg from rfl]
  ring

theorem gp_zero {r : Radial} (h : Fine v r) : gp r 0 = 2 * π - 2 * v.arg := by
  show r.V 1 0 - r.W 0 = _
  rw [h.mark, h.start, show cotInt (gp r) 0 = 0 from intervalIntegral.integral_same, add_zero]

/-- **The gap of the closing mark takes each value inside `(0, 2π)`**, almost surely. -/
theorem hits_bare (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) (hℓ : ℓ ∈ Ioo 0 (2*π)) : ∀ᵐ g ∂J K, ∃ t, gp (RT K v g) t = ℓ := by
  have hκ : 0 ≤ (K - 4) / 2 := by linarith [hK.1]
  filter_upwards [noise_bare h35 hK hv (2*π + (K - 4)/2 * |Real.cot (ℓ/2)|), fineStep h35 K hK v hv] with g ⟨B, h1, h2, h3⟩ hF
  have h4 : ∀ t, gp (RT K v g) t = 2 * π - 2 * v.arg - √K * B t + (K - 4)/2 * cotInt (gp (RT K v g)) t := fun t => by
    have h5 := hF.mark t
    have h6 := h1 t
    show (RT K v g).V 1 t - (RT K v g).W t = _
    rw [h5, h6]; ring
  have hB : B 0 = 0 := by
    have h5 := h1 0
    rw [hF.start, show cotInt (gp (RT K v g)) 0 = 0 from intervalIntegral.integral_same] at h5
    have : √K * B 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (Real.sqrt_pos.2 (by linarith [hK.1])).ne'
  refine path_hits (σ := √K) (B := B) hκ ((hF.cV _).sub hF.cW) hF.gap hF.free (fun t => ?_) hℓ h2 h3
  rw [h4 0, hB, show cotInt (gp (RT K v g)) 0 = 0 from intervalIntegral.integral_same]
  rw [h4 t]; ring

/-- The distance of the gap from its start, in the direction of `ℓ`. -/
def dgp (v : ℂ) (ℓ : ℝ) (r : Radial) (t : ℝ≥0) : ℝ := SignType.sign (ℓ - (2 * π - 2 * v.arg)) * (gp r t - (2 * π - 2 * v.arg))

/-- **The first time at which the gap is `ℓ`.** -/
def hitB (K : ℝ) (v : ℂ) (ℓ : ℝ) (g : HField) : ℝ≥0 := hitU (dgp v ℓ (RT K v g)) |ℓ - (2 * π - 2 * v.arg)|

theorem dgp_iff (h : ℓ ≠ 2 * π - 2 * v.arg) (r : Radial) (t : ℝ≥0) : dgp v ℓ r t = |ℓ - (2 * π - 2 * v.arg)| ↔ gp r t = ℓ := by
  have h0 : ℓ - (2 * π - 2 * v.arg) ≠ 0 := sub_ne_zero.2 h
  unfold dgp
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · rw [sign_neg h1, abs_of_neg h1]
    constructor
    · intro h2; simp only [SignType.coe_one, SignType.coe_neg] at h2; linarith
    · intro h2; simp only [SignType.coe_one, SignType.coe_neg]; linarith
  · rw [sign_pos h1, abs_of_pos h1]
    constructor
    · intro h2; simp only [SignType.coe_one] at h2; linarith
    · intro h2; simp only [SignType.coe_one]; linarith

theorem hitB_ae (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) (hℓ : ℓ ∈ Ioo 0 (2*π)) (h : ℓ ≠ 2 * π - 2 * v.arg) :
    ∀ᵐ g ∂J K, Fine v (RT K v g) ∧ (Continuous (dgp v ℓ (RT K v g)) ∧ dgp v ℓ (RT K v g) 0 = 0) ∧ ∃ t, dgp v ℓ (RT K v g) t = |ℓ - (2 * π - 2 * v.arg)| := by
  filter_upwards [fineStep h35 K hK v hv, hits_bare h35 hK hv hℓ] with g h1 ⟨t, h2⟩
  refine ⟨h1, ⟨continuous_const.mul ((((h1.cV _).sub h1.cW)).sub continuous_const), ?_⟩, t, (dgp_iff h _ t).2 h2⟩
  unfold dgp; rw [gp_zero h1, sub_self, mul_zero]

/-- **The first time of the value is a stop of the branch.** -/
theorem hitB_stop (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) (hℓ : ℓ ∈ Ioo 0 (2*π)) (h : ℓ ≠ 2 * π - 2 * v.arg) :
    radialStop (J K) (RT K v) 1 (hitB K v ℓ) := by
  have hF := hitB_ae h35 hK hv hℓ h
  have h0 : 0 < |ℓ - (2 * π - 2 * v.arg)| := abs_pos.2 (sub_ne_zero.2 h)
  have hm := measurable_RT (v := v) (show 0 < K by linarith [hK.1]) hv
  have hY : ∀ t, Measurable fun g => dgp v ℓ (RT K v g) t := fun t => by
    have h1 : Measurable fun g => gp (RT K v g) t := ((N35_2Fin.measurable_V _ t).comp hm).sub ((N35_2Fin.measurable_W t).comp hm)
    exact measurable_const.mul (h1.sub measurable_const)
  have hA : AEMeasurable (hitB K v ℓ) (J K) := meas_hitU (P := J K) hY (hF.mono fun g h => h.2) h0
  refine ⟨hA, fun t x htx => ?_⟩
  refine known_of (measurable_oneMark (wholeStep h35) hK hv x) (hA.nullMeasurable measurableSet_Iic)
    (G := fun g => Fine v (RT K v g) ∧ (Continuous (dgp v ℓ (RT K v g)) ∧ dgp v ℓ (RT K v g) 0 = 0) ∧
      ∃ t, dgp v ℓ (RT K v g) t = |ℓ - (2 * π - 2 * v.arg)|) hF (fun g hg => ?_) fun g g' hg hg' e h => ?_
  · have h1 : Continuous fun z : ℝ≥0 => min x z := continuous_const.min continuous_id
    exact (hg.1.cW.comp h1).prodMk ((hg.1.cV _).comp h1)
  · have h : hitB K v ℓ g ≤ t := h
    show hitB K v ℓ g' ≤ t
    unfold hitB at h ⊢
    rw [hitU_le hg.2.1.1 hg.2.1.2 h0 hg.2.2] at h
    rw [hitU_le hg'.2.1.1 hg'.2.1.2 h0 hg'.2.2]
    obtain ⟨z, hz, h2⟩ := h
    refine ⟨z, hz, ?_⟩
    have h1 := congrFun e z
    simp only [oneMark, min_eq_right (hz.trans htx.le), Prod.mk.injEq] at h1
    unfold dgp gp at h2 ⊢
    rwa [← h1.1, ← h1.2]

/-- **The cut at the first time of the gap `ℓ`** (49.1): the target has the argument `(2π - ℓ)/2`, and what holds there for almost every field holds
for the field of the cut. -/
theorem cut_ae (h49 : Stm49_1) (h35 : Open35_3) (hK : narrow K) (hu : u ∈ H) (hℓ : ℓ ∈ Ioo 0 (2*π)) (h : ℓ ≠ 2 * π - 2 * u.arg)
    {Φ : HField → Prop} (hΦ : ∀ᵐ g ∂J K, Φ g) :
    ∀ᵐ g ∂J K, let a := ct K u g (hitB K u ℓ g); a.v = cis ((2 * π - ℓ) / 2) ∧ N49_1Fin.resolves a K g (N36_2Fin.plainFill K g) ∧ Φ (a.field K g) := by
  obtain ⟨h1, h2⟩ := h49 K u _ hK hu (hitB_stop h35 hK hu hℓ h)
  have h3 := given_ac h1 hΦ
  have hg : ∀ᵐ g ∂J K, gp (RT K u g) (hitB K u ℓ g) = ℓ := by
    filter_upwards [hitB_ae h35 hK hu hℓ h] with g hg
    exact (dgp_iff h _ _).1 (hitU_mem hg.2.1.1 hg.2.2)
  have h4 := ae_imp_of_ae_restrict h2
  have h5 := ae_imp_of_ae_restrict h3
  filter_upwards [hg, h4, h5] with g g1 g2 g3
  have hs : (ct K u g (hitB K u ℓ g)).separated := by
    show gp (RT K u g) (hitB K u ℓ g) ∈ Ioo 0 fullTurn
    rw [g1]; exact hℓ
  refine ⟨?_, g2 hs, g3 hs⟩
  show cis ((fullTurn - gp (RT K u g) (hitB K u ℓ g)) / 2) = _
  rw [g1]; rfl

end IGBlueprint.Lib.N50_2Fin.LastZ
