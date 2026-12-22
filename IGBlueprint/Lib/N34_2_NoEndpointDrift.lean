import IGBlueprint.Lib.N34_2_Occupation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Card 34.2/25: the bounded variation separator has no singular part at the endpoints. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

/-- Left sums of a continuous weight against the increments of a primitive. -/
theorem dyT_primitive {T : ℝ} (hT : 0 ≤ T) {h c : ℝ → ℝ} (hh : Continuous h)
    (hc : IntervalIntegrable c volume 0 T) :
    Tendsto (fun m => ∑ j ∈ Finset.range (2^m),
      h (dyT T m j)*∫ u in dyT T m j..dyT T m (j+1), c u) atTop
      (𝓝 (∫ u in (0:ℝ)..T, h u*c u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set A : ℝ := ∫ u in (0:ℝ)..T, |c u| with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hT fun _ _ => abs_nonneg _
  have hε' : 0 < ε/(A+1) := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (dyT_osc (T := T) (h := h) hh.continuousOn hε')
  refine ⟨N, fun m hm => ?_⟩
  have hsub : ∀ j < 2^m, IntervalIntegrable c volume (dyT T m j) (dyT T m (j+1)) := by
    intro j hj
    refine hc.mono_set ?_
    rw [uIcc_of_le (dyT_mono hT m j.le_succ), uIcc_of_le hT]
    exact Icc_subset_Icc (dyT_mem hT hj.le).1 (dyT_mem hT (Nat.succ_le_of_lt hj)).2
  have h1 : ∀ j < 2^m, IntervalIntegrable (fun u => h u*c u) volume
      (dyT T m j) (dyT T m (j+1)) := fun j hj => (hsub j hj).continuousOn_mul hh.continuousOn
  have e1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) h1
  have e2 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun u => |c u|) (a := dyT T m) (n := 2^m) (fun j hj => (hsub j hj).abs)
  rw [dyT_zero, dyT_last] at e1 e2
  have hterm : ∀ j ∈ Finset.range (2^m),
      |h (dyT T m j)*(∫ u in dyT T m j..dyT T m (j+1), c u) -
        ∫ u in dyT T m j..dyT T m (j+1), h u*c u| ≤
      ε/(A+1)*∫ u in dyT T m j..dyT T m (j+1), |c u| := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hle := dyT_mono hT m j.le_succ
    have k1 : h (dyT T m j)*(∫ u in dyT T m j..dyT T m (j+1), c u) -
        ∫ u in dyT T m j..dyT T m (j+1), h u*c u =
        ∫ u in dyT T m j..dyT T m (j+1), (h (dyT T m j)*c u - h u*c u) := by
      rw [intervalIntegral.integral_sub ((hsub j hj').const_mul (h (dyT T m j))) (h1 j hj'),
        intervalIntegral.integral_const_mul]
    have k2 : ε/(A+1)*∫ u in dyT T m j..dyT T m (j+1), |c u| =
        ∫ u in dyT T m j..dyT T m (j+1), ε/(A+1)*|c u| :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [k1, k2, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun u hu => ?_) ((hsub j hj').abs.const_mul (ε/(A+1)))
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine hN m hm _ (dyT_mem hT hj'.le) u ⟨(dyT_mem hT hj'.le).1.trans hu.1.le,
      hu.2.trans (dyT_mem hT (Nat.succ_le_of_lt hj')).2⟩ ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.1.le), ← dyT_succ_sub T m j]
    exact sub_le_sub_right hu.2 _
  rw [Real.dist_eq, ← e1, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_lt ?_
  rw [← Finset.mul_sum, e2, ← hA, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

/-- The fixed bump behind the collar functions. -/
noncomputable def unitBump : ContDiffBump (0:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def collar (n : ℕ) (y : ℝ) : ℝ :=
  unitBump (2^n*y) + unitBump (2^n*(y - fullTurn))

theorem unitBump_zero {s : ℝ} (hs : 1 ≤ |s|) : unitBump s = 0 :=
  unitBump.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])

theorem unitBump_one {s : ℝ} (hs : |s| ≤ 1/2) : unitBump s = 1 :=
  unitBump.one_of_mem_closedBall (by
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])

theorem contDiff_unitBump : ContDiff ℝ 1 (unitBump : ℝ → ℝ) := unitBump.contDiff

theorem deriv_unitBump_zero {s : ℝ} (hs : 1 < |s|) : deriv (unitBump : ℝ → ℝ) s = 0 := by
  have h : (unitBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with t ht
    exact unitBump_zero (le_of_lt ht)
  rw [h.deriv_eq, deriv_const]

theorem deriv_unitBump_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ s, |deriv (unitBump : ℝ → ℝ) s| ≤ D := by
  have hc : Continuous (deriv (unitBump : ℝ → ℝ)) := contDiff_unitBump.continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := hc.bounded_above_of_compact_support unitBump.hasCompactSupport.deriv
  exact ⟨D, (norm_nonneg _).trans (hD 0), fun s => by rw [← Real.norm_eq_abs]; exact hD s⟩

theorem contDiff_collar (n : ℕ) : ContDiff ℝ 1 (collar n) :=
  (contDiff_unitBump.comp (contDiff_const.mul contDiff_id)).add
    (contDiff_unitBump.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem deriv_collar (n : ℕ) (y : ℝ) : deriv (collar n) y =
    2^n*deriv (unitBump : ℝ → ℝ) (2^n*y) +
      2^n*deriv (unitBump : ℝ → ℝ) (2^n*(y - fullTurn)) := by
  have hd : Differentiable ℝ (unitBump : ℝ → ℝ) := contDiff_unitBump.differentiable one_ne_zero
  have h1 : HasDerivAt (fun y => unitBump (2^n*y))
      (deriv (unitBump : ℝ → ℝ) (2^n*y)*(2^n*1)) y :=
    (hd _).hasDerivAt.comp y ((hasDerivAt_id y).const_mul _)
  have h2 : HasDerivAt (fun y => unitBump (2^n*(y - fullTurn)))
      (deriv (unitBump : ℝ → ℝ) (2^n*(y - fullTurn))*(2^n*1)) y :=
    (hd _).hasDerivAt.comp y (((hasDerivAt_id y).sub_const _).const_mul _)
  have h := (h1.add h2).deriv
  rw [mul_one, mul_comm (deriv _ _), mul_comm (deriv _ _)] at h
  exact h

theorem collar_nonneg (n : ℕ) (y : ℝ) : 0 ≤ collar n y :=
  add_nonneg unitBump.nonneg unitBump.nonneg

theorem collar_le (n : ℕ) (y : ℝ) : collar n y ≤ 2 := by
  have := add_le_add (unitBump.le_one (x := 2^n*y))
    (unitBump.le_one (x := 2^n*(y - fullTurn)))
  rw [one_add_one_eq_two] at this
  exact this

theorem collar_far (n : ℕ) {y : ℝ} (h1 : 1 < 2^n*y) (h2 : 1 < 2^n*(fullTurn - y)) :
    collar n y = 0 ∧ deriv (collar n) y = 0 := by
  have a1 : 1 < |2^n*y| := h1.trans_le (le_abs_self _)
  have a2 : 1 < |2^n*(y - fullTurn)| := by
    refine h2.trans_le ((le_abs_self _).trans_eq ?_)
    rw [← abs_neg]; ring_nf
  refine ⟨?_, ?_⟩
  · unfold collar
    rw [unitBump_zero a1.le, unitBump_zero a2.le, add_zero]
  · rw [deriv_collar, deriv_unitBump_zero a1, deriv_unitBump_zero a2, mul_zero, add_zero]

theorem collar_tendsto {y : ℝ} (hy : y ∈ Ioo 0 fullTurn) :
    Tendsto (fun n => collar n y) atTop (𝓝 0) ∧
      Tendsto (fun n => deriv (collar n) y) atTop (𝓝 0) := by
  have h : ∀ z : ℝ, 0 < z → ∀ᶠ n : ℕ in atTop, 1 < 2^n*z := fun z hz =>
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).atTop_mul_const hz).eventually_gt_atTop 1
  have he : ∀ᶠ n : ℕ in atTop, collar n y = 0 ∧ deriv (collar n) y = 0 := by
    filter_upwards [h y hy.1, h _ (sub_pos.2 hy.2)] with n h1 h2
    exact collar_far n h1 h2
  exact ⟨tendsto_const_nhds.congr' (he.mono fun n hn => hn.1.symm),
    tendsto_const_nhds.congr' (he.mono fun n hn => hn.2.symm)⟩

theorem collar_deriv_le {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ s, |deriv (unitBump : ℝ → ℝ) s| ≤ D)
    (n : ℕ) {y : ℝ} (hy : y ∈ Ioo 0 fullTurn) :
    |deriv (collar n) y| ≤ D*(y⁻¹ + (fullTurn - y)⁻¹) := by
  have key : ∀ (s z : ℝ), 0 < z → |s| = 2^n*z →
      |2^n*deriv (unitBump : ℝ → ℝ) s| ≤ D*z⁻¹ := by
    intro s z hz hs
    by_cases h : 1 < |s|
    · rw [deriv_unitBump_zero h, mul_zero, abs_zero]
      exact mul_nonneg hD0 (inv_nonneg.2 hz.le)
    · rw [not_lt, hs] at h
      have h2 : (2:ℝ)^n ≤ z⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hz]; exact h
      rw [abs_mul, abs_of_nonneg (pow_nonneg zero_le_two n), mul_comm D]
      exact mul_le_mul h2 (hD s) (abs_nonneg _) (inv_nonneg.2 hz.le)
  rw [deriv_collar, mul_add]
  refine (abs_add_le _ _).trans (add_le_add (key _ y hy.1 ?_) (key _ _ (sub_pos.2 hy.2) ?_))
  · exact abs_of_nonneg (mul_nonneg (pow_nonneg zero_le_two n) hy.1.le)
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg zero_le_two n)
      (sub_nonpos.2 hy.2.le))]
    ring

theorem collar_one {n : ℕ} {y : ℝ} (hy : y ∈ Icc 0 fullTurn)
    (h : y ≤ (1/2)^(n+1) ∨ fullTurn - y ≤ (1/2)^(n+1)) : collar n y = 1 := by
  have h2 : (2:ℝ)^n*(1/2)^(n+1) = 1/2 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have hbig : (2:ℝ) ≤ fullTurn := by
    unfold fullTurn; linarith [Real.two_le_pi]
  have hsm : ((1:ℝ)/2)^(n+1) ≤ 1/2 := by
    have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (Nat.succ_le_succ (Nat.zero_le n))
    simpa using this
  have hn1 : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  have far : ∀ z : ℝ, 1 ≤ z → 1 ≤ 2^n*z := fun z hz => one_le_mul_of_one_le_of_one_le hn1 hz
  unfold collar
  rcases h with h | h
  · have a : |2^n*y| ≤ 1/2 := by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg zero_le_two n) hy.1), ← h2]
      exact mul_le_mul_of_nonneg_left h (pow_nonneg zero_le_two n)
    have b : 1 ≤ |2^n*(y - fullTurn)| := by
      refine (far (fullTurn - y) (by linarith)).trans ((le_abs_self _).trans_eq ?_)
      rw [← abs_neg]; ring_nf
    rw [unitBump_one a, unitBump_zero b, add_zero]
  · have a : |2^n*(y - fullTurn)| ≤ 1/2 := by
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg zero_le_two n)
        (sub_nonpos.2 hy.2)), ← h2]
      have := mul_le_mul_of_nonneg_left h (pow_nonneg zero_le_two n : (0:ℝ) ≤ 2^n)
      linarith
    have b : 1 ≤ |2^n*y| := (far y (by linarith)).trans (le_abs_self _)
    rw [unitBump_one a, unitBump_zero b, zero_add]

theorem collar_primitive_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |∫ s in (0:ℝ)..y, collar n s| ≤ 4*(1/2)^n := by
  have h0 : 0 ≤ ∫ s in (0:ℝ)..y, collar n s :=
    intervalIntegral.integral_nonneg hy fun s _ => collar_nonneg n s
  rw [abs_of_nonneg h0, intervalIntegral.integral_of_le hy]
  set δ : ℝ := (1/2)^n with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have h2 : (2:ℝ)^n*δ = 1 := by rw [hδ, ← mul_pow]; norm_num
  have h2n : (0:ℝ) < 2^n := by positivity
  set J1 : Set ℝ := Icc (-δ) δ with hJ1
  set J2 : Set ℝ := Icc (fullTurn - δ) (fullTurn + δ) with hJ2
  have out : ∀ z : ℝ, δ < |z| → 1 ≤ |2^n*z| := by
    intro z hz
    rw [abs_mul, abs_of_pos h2n, ← h2]
    exact mul_le_mul_of_nonneg_left hz.le h2n.le
  have one : ∀ (J : Set ℝ) (c s : ℝ), J = Icc (c - δ) (c + δ) →
      unitBump (2^n*(s - c)) ≤ J.indicator (fun _ => (1:ℝ)) s := by
    intro J c s hJ
    by_cases hs : s ∈ J
    · rw [indicator_of_mem hs]; exact unitBump.le_one
    · rw [indicator_of_notMem hs, unitBump_zero (out _ ?_)]
      by_contra hcon
      rw [not_lt, abs_le] at hcon
      exact hs (hJ ▸ ⟨by linarith [hcon.1], by linarith [hcon.2]⟩)
  have hle : ∀ s, collar n s ≤
      J1.indicator (fun _ => (1:ℝ)) s + J2.indicator (fun _ => (1:ℝ)) s := by
    intro s
    refine add_le_add ?_ (one J2 fullTurn s rfl)
    have := one J1 0 s (by rw [hJ1, zero_sub, zero_add])
    rwa [sub_zero] at this
  have hi : ∀ a b : ℝ, Integrable ((Icc a b).indicator (fun _ => (1:ℝ))) volume := fun a b =>
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have hsum := (hi (-δ) δ).add (hi (fullTurn - δ) (fullTurn + δ))
  have hvol : ∀ a b : ℝ, a ≤ b → ∫ s, (Icc a b).indicator (fun _ => (1:ℝ)) s = b - a := by
    intro a b hab
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  calc ∫ s in Ioc 0 y, collar n s
      ≤ ∫ s in Ioc 0 y, (J1.indicator (fun _ => (1:ℝ)) s +
          J2.indicator (fun _ => (1:ℝ)) s) :=
        integral_mono (contDiff_collar n).continuous.integrableOn_Ioc hsum.integrableOn hle
    _ ≤ ∫ s, (J1.indicator (fun _ => (1:ℝ)) s + J2.indicator (fun _ => (1:ℝ)) s) :=
        setIntegral_le_integral hsum (Eventually.of_forall fun s =>
          add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) s)
            (indicator_nonneg (fun _ _ => zero_le_one) s))
    _ = 4*δ := by
        rw [integral_add (hi _ _) (hi _ _), hvol _ _ (by linarith),
          hvol _ _ (by linarith)]
        ring

variable {p : Seed}

set_option maxHeartbeats 1600000 in
theorem NoEndpointDrift (hp : p.good) (w : CircleWord) (M : Measure DiskPair) [IsProbabilityMeasure M]
    (hc : w.legal ∧
      (M).map Prod.snd = gffLaw dWin (w.harmonic p.q (p.C+p.P)) ∧
      ∀ᵐ x ∂(M), let r := x.1
        w = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ ∧
        r.frozen w ∧ r.life = ⊤ ∧
        separatorODE (Ici 0) (fun t : ℝ => r.W t.toNNReal) (fun t : ℝ => r.V 0 t.toNNReal) ∧
        LocallyBoundedVariationOn (fun t : ℝ => r.V 0 t.toNNReal) (Ici 0)) (hb : ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair),
      Adapted F (fun t x => x.1.past t) ∧
      InteractingSLE.IsFilteredBrownianReal F (fun t : ℝ≥0 => fun x : DiskPair =>
      (x.1.W t - x.1.W 0 + p.ρ/2*(x.1.V 0 t - x.1.V 0 0))/Real.sqrt p.q - p.b*t) M) :
    ∀ᵐ x ∂M, ∀ t : ℝ≥0, x.1.V 0 t = x.1.V 0 0 +
      cotInt (fun u => fullTurn - (x.1.W u - x.1.V 0 u)) t := by
  have hq : 0 < p.q := hp.1
  have hρ : (1+p.ρ/2) ≠ 0 := by
    have := hp.2
    exact (by linarith : (0:ℝ) < 1+p.ρ/2).ne'
  set X : ℝ → DiskPair → ℝ := fun u x => x.1.W u.toNNReal - x.1.V 0 u.toNNReal with hX
  set V : ℝ → DiskPair → ℝ := fun u x => Real.sqrt p.q*p.b*u -
    (1+p.ρ/2)*x.1.V 0 u.toNNReal with hV
  have hXm : ∀ u, Measurable (X u) := by
    intro u
    obtain ⟨F, hA, -⟩ := hb
    have h := (hA u.toNNReal).mono (F.le _) le_rfl
    have h1 : Measurable (fun x : DiskPair => (x.1.past u.toNNReal).1 u.toNNReal) :=
      (measurable_pi_apply _).comp h.fst
    have h3 : Measurable (fun x : DiskPair => (x.1.past u.toNNReal).2.1 0 u.toNNReal) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply 0).comp h.snd.fst)
    have e : X u = fun x => (x.1.past u.toNNReal).1 u.toNNReal -
        (x.1.past u.toNNReal).2.1 0 u.toNNReal := by
      funext x; simp [hX, Radial.past]
    rw [e]
    exact h1.sub h3
  have hrat : ∀ r : ℚ, ∀ᵐ x ∂M, x.1.V 0 (r:ℝ).toNNReal = x.1.V 0 0 +
      cotInt (fun u => fullTurn - (x.1.W u - x.1.V 0 u)) (r:ℝ).toNNReal := by
    intro r
    set T : ℝ≥0 := (r:ℝ).toNNReal with hTdef
    have hT : (0:ℝ) ≤ T := T.coe_nonneg
    set f : ℕ → ℝ → ℝ := fun n y => ∫ s in (0:ℝ)..y, collar n s with hf
    have hf1 : ∀ n, deriv (f n) = collar n :=
      fun n => (prim_deriv (contDiff_collar n).continuous).2
    have hfc : ∀ n, ContDiff ℝ 2 (f n) := by
      intro n
      rw [show (2 : WithTop ℕ∞) = 1+1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
      refine ⟨(prim_deriv (contDiff_collar n).continuous).1, fun h => absurd h (by decide), ?_⟩
      rw [hf1]; exact contDiff_collar n
    have hI : ∀ n, ∃ Z : DiskPair → ℝ, MemLp Z 2 M ∧
        (∫ x, (Z x)^2 ∂M) ≤ p.q * ∫ x, (∫ u in (0:ℝ)..T, (deriv (f n) (X u x))^2) ∂M ∧
        ∀ᵐ x ∂M, Tendsto (fun m : ℕ =>
          ∑ k ∈ Finset.range (2^m), deriv (f n) (X (dyT T m k) x) *
            (V (dyT T m (k+1)) x - V (dyT T m k) x))
          atTop (𝓝 (f n (X T x) - f n (X 0 x) - Z x -
            p.q/2 * ∫ u in (0:ℝ)..T, deriv (deriv (f n)) (X u x))) :=
      fun n => ItoBound hp w M hc hb T (f n) (hfc n)
    choose Z hZm hZb hZa using hI
    have hpaths := good_paths w M hc.2.2
    have hocc := Occupation hp w M hc hb
    -- the martingale part vanishes
    set J : ℕ → DiskPair → ℝ := fun n x => ∫ u in (0:ℝ)..T, (collar n (X u x))^2 with hJ
    have hJm : ∀ n, AEStronglyMeasurable (J n) M := by
      intro n
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun m x => ∑ j ∈ Finset.range (2^m), (collar n (X (dyT T m j) x))^2*(T/2^m))
        (fun m => ?_) ?_
      · refine (Finset.measurable_sum _ fun j _ => ?_).aestronglyMeasurable
        exact ((((contDiff_collar n).continuous.measurable).comp (hXm _)).pow_const 2).mul_const _
      · filter_upwards [hpaths] with x hx
        have hXc : Continuous (fun u => X u x) := hx.1.sub hx.2.1
        exact dyT_riemann hT (((contDiff_collar n).continuous.comp hXc).pow 2).continuousOn
    have hJb : ∀ n x, ‖J n x‖ ≤ 4*T := by
      intro n x
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (T:ℝ))
        (C := 4) (f := fun u => (collar n (X u x))^2) (fun u _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have := pow_le_pow_left₀ (collar_nonneg n (X u x)) (collar_le n (X u x)) 2
          norm_num at this ⊢; exact this)
      rwa [sub_zero, abs_of_nonneg hT] at h
    have hae : ∀ᵐ x ∂M, ∀ᵐ u ∂volume.restrict (Ioc 0 (T:ℝ)), X u x ∈ Ioo 0 fullTurn := by
      filter_upwards [hocc] with x hx
      have h := (hx T).1
      rw [restrict_Ioc_eq_restrict_Icc]
      filter_upwards [h] with u hu
      have h2 : (2:ℝ)*π = fullTurn := rfl
      change fullTurn - X u x ∈ Ioo 0 (2*π) at hu
      rw [h2] at hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hJ0 : Tendsto (fun n => ∫ x, J n x ∂M) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (μ := M) (F := J)
        (f := fun _ => (0:ℝ)) (fun _ => 4*(T:ℝ)) hJm (integrable_const _)
        (fun n => Eventually.of_forall (hJb n)) (by
          filter_upwards [hpaths, hae] with x hx hx2
          have hXc : Continuous (fun u => X u x) := hx.1.sub hx.2.1
          have h := tendsto_integral_of_dominated_convergence
            (μ := volume.restrict (Ioc 0 (T:ℝ)))
            (F := fun n u => (collar n (X u x))^2) (f := fun _ => (0:ℝ)) (fun _ => (4:ℝ))
            (fun n => (((contDiff_collar n).continuous.comp hXc).pow 2).aestronglyMeasurable)
            (integrable_const _)
            (fun n => Eventually.of_forall fun u => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have := pow_le_pow_left₀ (collar_nonneg n (X u x)) (collar_le n (X u x)) 2
              norm_num at this ⊢; exact this)
            (by
              filter_upwards [hx2] with u hu
              simpa using ((collar_tendsto hu).1.pow 2))
          rw [integral_zero] at h
          refine h.congr fun n => ?_
          exact (intervalIntegral.integral_of_le hT).symm)
      simpa using h
    have hZ0 : Tendsto (fun n => ∫ x, (Z n x)^2 ∂M) atTop (𝓝 0) := by
      have h := hJ0.const_mul p.q
      rw [mul_zero] at h
      refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) h
      have := hZb n
      rwa [hf1] at this
    obtain ⟨ns, hns, hZae⟩ := ae_subseq_of_integral_tendsto (H := fun n x => (Z n x)^2)
      (fun n => (hZm n).integrable_sq) (fun n x => sq_nonneg _) hZ0
    filter_upwards [hpaths, hocc, hae, hZae, ae_all_iff.2 hZa, hc.2.2] with x hx hxo hx2 hZx hA hr
    obtain ⟨hWc, hVc, hXI, hbv⟩ := hx
    obtain ⟨-, -, -, hsep, hlbv⟩ := hr
    have hXc : Continuous (fun u => X u x) := hWc.sub hVc
    set v : ℝ → ℝ := fun u => x.1.V 0 u.toNNReal with hv
    set c : ℝ → ℝ := fun u => Real.cot ((fullTurn - X u x)/2) with hcdef
    have hci : ∀ s : ℝ≥0, IntervalIntegrable c volume 0 s := fun s =>
      (InteriorBV x.1 s hsep hlbv).2
    set C : ℝ → ℝ := fun s => ∫ u in (0:ℝ)..s, c u with hC
    set H : ℝ → ℝ := fun s => v s - C s with hH
    have hcm : Measurable c := by
      have e : c = fun u => Real.cos ((fullTurn - X u x)/2) /
          Real.sin ((fullTurn - X u x)/2) := by
        funext u; exact Real.cot_eq_cos_div_sin _
      rw [e]
      have h1 : Continuous (fun u => (fullTurn - X u x)/2) :=
        (continuous_const.sub hXc).div_const _
      exact (Real.continuous_cos.comp h1).measurable.div
        (Real.continuous_sin.comp h1).measurable
    have hcc : ∀ u, X u x ∈ Ioo 0 fullTurn → ContinuousAt c u := by
      intro u hu
      have e : c = fun u => Real.cos ((fullTurn - X u x)/2) /
          Real.sin ((fullTurn - X u x)/2) := by
        funext u; exact Real.cot_eq_cos_div_sin _
      rw [e]
      have h1 : Continuous (fun u => (fullTurn - X u x)/2) :=
        (continuous_const.sub hXc).div_const _
      refine ((Real.continuous_cos.comp h1).continuousAt).div
        ((Real.continuous_sin.comp h1).continuousAt) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
      · exact div_pos (sub_pos.2 hu.2) two_pos
      · have := hu.1
        unfold fullTurn at hu ⊢
        linarith
    have hCc : ∀ N : ℝ≥0, ContinuousOn C (Icc 0 (N:ℝ)) := by
      intro N
      have h := intervalIntegral.continuousOn_primitive_interval (a := (0:ℝ)) (b := (N:ℝ))
        (f := c) (μ := volume) ((intervalIntegrable_iff' (by simp)).1 (hci N))
      rwa [uIcc_of_le N.coe_nonneg] at h
    have hflat : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → (∀ u ∈ Icc s s', X u x ∈ Ioo 0 fullTurn) →
        H s' = H s := by
      intro s s' hs hss hin
      have hcont : ContinuousOn H (Icc s s') := by
        refine hVc.continuousOn.sub ((hCc s'.toNNReal).mono ?_)
        rw [Real.coe_toNNReal _ (hs.trans hss)]
        exact Icc_subset_Icc_left hs
      refine constant_of_has_deriv_right_zero hcont (fun u hu => ?_) s' (right_mem_Icc.2 hss)
      have hu0 : 0 ≤ u := hs.trans hu.1
      have hui := hin u (Ico_subset_Icc_self hu)
      have h1 : HasDerivWithinAt v (-Real.cot (X u x/2)) (Ici u) u :=
        ((hsep.2.2 u hu0).2 hui).mono (Ici_subset_Ici.2 hu0)
      have h2 : HasDerivAt C (c u) u := by
        have hiu := hci u.toNNReal
        rw [Real.coe_toNNReal _ hu0] at hiu
        exact intervalIntegral.integral_hasDerivAt_right hiu
          hcm.stronglyMeasurable.stronglyMeasurableAtFilter (hcc u hui)
      have e : c u = -Real.cot (X u x/2) := by
        have e2 : (fullTurn - X u x)/2 = π - X u x/2 := by unfold fullTurn; ring
        simp only [hcdef, e2, cot_pi_sub']
      have h := h1.sub h2.hasDerivWithinAt
      rwa [e, sub_self] at h
    set vt : ℝ → ℝ := fun u => V u x with hvt
    set I0 : ℕ → ℝ := fun n => ∫ u in (0:ℝ)..T, collar n (X u x) with hI0
    set I1 : ℕ → ℝ := fun n => ∫ u in (0:ℝ)..T, collar n (X u x)*c u with hI1
    set I2 : ℕ → ℝ := fun n => ∫ u in (0:ℝ)..T, deriv (collar n) (X u x) with hI2
    have hkey : ∀ n, f n (X T x) - f n (X 0 x) - Z n x - p.q/2*I2 n =
        Real.sqrt p.q*p.b*I0 n - (1+p.ρ/2)*((H T - H 0) + I1 n) := by
      intro n
      have h := hA n
      rw [hf1] at h
      refine tendsto_nhds_unique h ?_
      have hkc : Continuous (fun u => collar n (X u x)) := (contDiff_collar n).continuous.comp hXc
      have t1 := dyT_riemann hT (h := fun u => collar n (X u x)) hkc.continuousOn
      have t2 := dyT_primitive hT hkc (hci T)
      have t3 : Tendsto (fun m => ∑ j ∈ Finset.range (2^m),
          collar n (X (dyT T m j) x)*(H (dyT T m (j+1)) - H (dyT T m j))) atTop
          (𝓝 (H T - H 0)) := by
        refine tendsto_const_nhds.congr' ?_
        have hε : (0:ℝ) < (1/2)^(n+1) := by positivity
        filter_upwards [dyT_osc (T := (T:ℝ)) (h := fun u => X u x) hXc.continuousOn hε] with m hm
        have hterm : ∀ j ∈ Finset.range (2^m),
            collar n (X (dyT T m j) x)*(H (dyT T m (j+1)) - H (dyT T m j)) =
              H (dyT T m (j+1)) - H (dyT T m j) := by
          intro j hj
          have hj' := Finset.mem_range.1 hj
          have h0 := dyT_mem hT (n := m) hj'.le
          have h1 := dyT_mem hT (n := m) (Nat.succ_le_of_lt hj')
          have hle := dyT_mono hT m j.le_succ
          have hXj := hXI _ h0.1
          by_cases hcase : X (dyT T m j) x ≤ (1/2)^(n+1) ∨
              fullTurn - X (dyT T m j) x ≤ (1/2)^(n+1)
          · rw [collar_one hXj hcase, one_mul]
          · rw [not_or, not_le, not_le] at hcase
            have hz : H (dyT T m (j+1)) = H (dyT T m j) := by
              refine hflat _ _ h0.1 hle fun u hu => ?_
              have h := hm (dyT T m j) h0 u ⟨h0.1.trans hu.1, hu.2.trans h1.2⟩ (by
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.1), ← dyT_succ_sub (T:ℝ) m j]
                exact sub_le_sub_right hu.2 _)
              rw [abs_le] at h
              simp only [hX] at h hcase ⊢
              exact ⟨by linarith [h.2, hcase.1], by linarith [h.1, hcase.2]⟩
            rw [hz, sub_self, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => H (dyT T m j)),
          dyT_last, dyT_zero]
      have h := (t1.const_mul (Real.sqrt p.q*p.b)).sub ((t3.add t2).const_mul (1+p.ρ/2))
      refine h.congr fun m => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have h0 := dyT_mem hT (n := m) hj'.le
      have h1 := dyT_mem hT (n := m) (Nat.succ_le_of_lt hj')
      have hia : ∀ s ∈ Icc 0 (T:ℝ), IntervalIntegrable c volume 0 s := by
        intro s hs
        refine (hci T).mono_set ?_
        rw [uIcc_of_le hs.1, uIcc_of_le hT]
        exact Icc_subset_Icc_right hs.2
      have hCd : ∫ u in dyT T m j..dyT T m (j+1), c u =
          C (dyT T m (j+1)) - C (dyT T m j) :=
        (intervalIntegral.integral_interval_sub_left (hia _ h1) (hia _ h0)).symm
      have hdt : dyT T m (j+1) = dyT T m j + T/2^m := by
        rw [← dyT_succ_sub (T:ℝ) m j]; ring
      rw [hCd]
      simp only [hH, hv, hV]
      rw [hdt]
      ring
    -- pass to the limit in the collar width
    have hf0 : ∀ u : ℝ, 0 ≤ u → Tendsto (fun n => f n (X u x)) atTop (𝓝 0) := by
      intro u hu
      have h : Tendsto (fun n : ℕ => 4*((1:ℝ)/2)^n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num)).const_mul 4
      exact squeeze_zero_norm (fun n => by
        rw [Real.norm_eq_abs]; exact collar_primitive_le n (hXI u hu).1) h
    have hZl : Tendsto (fun i => Z (ns i) x) atTop (𝓝 0) := by
      have h := hZx.sqrt
      simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 h
    have hint : ∀ (F : ℕ → ℝ → ℝ) (bound : ℝ → ℝ), (∀ n, Measurable (F n)) →
        IntegrableOn bound (Ioc 0 (T:ℝ)) →
        (∀ n, ∀ᵐ u ∂volume.restrict (Ioc 0 (T:ℝ)), ‖F n u‖ ≤ bound u) →
        (∀ᵐ u ∂volume.restrict (Ioc 0 (T:ℝ)), Tendsto (fun n => F n u) atTop (𝓝 0)) →
        Tendsto (fun n => ∫ u in (0:ℝ)..T, F n u) atTop (𝓝 0) := by
      intro F bound hF hbi hb' hlim
      have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 (T:ℝ)))
        (F := F) (f := fun _ => (0:ℝ)) bound (fun n => (hF n).aestronglyMeasurable) hbi hb' hlim
      rw [integral_zero] at h
      exact h.congr fun n => (intervalIntegral.integral_of_le hT).symm
    have hkm : ∀ n, Measurable (fun u => collar n (X u x)) := fun n =>
      ((contDiff_collar n).continuous.comp hXc).measurable
    have hkb : ∀ n u, ‖collar n (X u x)‖ ≤ 2 := fun n u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (collar_nonneg _ _)]; exact collar_le _ _
    have hI0l : Tendsto I0 atTop (𝓝 0) := by
      refine hint _ (fun _ => 2) hkm (integrable_const _)
        (fun n => Eventually.of_forall (hkb n)) ?_
      filter_upwards [hx2] with u hu
      exact (collar_tendsto hu).1
    have hcI : IntegrableOn c (Ioc 0 (T:ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (hci T)
    have hI1l : Tendsto I1 atTop (𝓝 0) := by
      refine hint _ (fun u => 2*‖c u‖) (fun n => (hkm n).mul hcm) (hcI.norm.const_mul 2)
        (fun n => Eventually.of_forall fun u => ?_) ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hkb n u) (norm_nonneg _)
      · filter_upwards [hx2] with u hu
        simpa using (collar_tendsto hu).1.mul_const (c u)
    have hI2l : Tendsto I2 atTop (𝓝 0) := by
      obtain ⟨D, hD0, hD⟩ := deriv_unitBump_bound
      have hno := hxo T
      have h2 : (2:ℝ)*π = fullTurn := rfl
      have hA' : IntegrableOn (fun u => (X u x)⁻¹) (Ioc 0 (T:ℝ)) := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1
          (hno.2.2.congr fun u _ => ?_)
        show (2*π - (fullTurn - X u x))⁻¹ = (X u x)⁻¹
        rw [h2, sub_sub_cancel]
      have hB' : IntegrableOn (fun u => (fullTurn - X u x)⁻¹) (Ioc 0 (T:ℝ)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hno.2.1
      refine hint _ (fun u => D*((X u x)⁻¹ + (fullTurn - X u x)⁻¹))
        (fun n => ?_) ((hA'.add hB').const_mul D) (fun n => ?_) ?_
      · exact (((contDiff_collar n).continuous_deriv le_rfl).comp hXc).measurable
      · filter_upwards [hx2] with u hu
        rw [Real.norm_eq_abs]
        exact collar_deriv_le hD0 hD n hu
      · filter_upwards [hx2] with u hu
        exact (collar_tendsto hu).2
    have hHeq : H T - H 0 = 0 := by
      have hl : Tendsto (fun i => f (ns i) (X T x) - f (ns i) (X 0 x) - Z (ns i) x -
          p.q/2*I2 (ns i)) atTop (𝓝 (0 - 0 - 0 - p.q/2*0)) :=
        ((((hf0 T hT).comp hns.tendsto_atTop).sub ((hf0 0 le_rfl).comp hns.tendsto_atTop)).sub
          hZl).sub ((hI2l.comp hns.tendsto_atTop).const_mul _)
      have hr' : Tendsto (fun i => Real.sqrt p.q*p.b*I0 (ns i) -
          (1+p.ρ/2)*((H T - H 0) + I1 (ns i))) atTop
          (𝓝 (Real.sqrt p.q*p.b*0 - (1+p.ρ/2)*((H T - H 0) + 0))) :=
        ((hI0l.comp hns.tendsto_atTop).const_mul _).sub
          (((hI1l.comp hns.tendsto_atTop).const_add _).const_mul _)
      have h := tendsto_nhds_unique (hl.congr fun i => hkey (ns i)) hr'
      simp only [sub_zero, mul_zero, add_zero, zero_sub] at h
      have h' : (1+p.ρ/2)*(H T - H 0) = 0 := by linarith
      exact (mul_eq_zero.1 h').resolve_left hρ
    have hH0 : H 0 = x.1.V 0 0 := by
      simp only [hH, hC, hv, intervalIntegral.integral_same, sub_zero, Real.toNNReal_zero]
    have hHT : H T = x.1.V 0 T - C T := by
      simp only [hH, hv, Real.toNNReal_coe]
    have hcot : cotInt (fun u => fullTurn - (x.1.W u - x.1.V 0 u)) T = C T := rfl
    rw [hcot]
    linarith
  filter_upwards [ae_all_iff.2 hrat, good_paths w M hc.2.2, hc.2.2] with x hx hpx hr t
  obtain ⟨-, hVc, -, -⟩ := hpx
  obtain ⟨-, -, -, hsep, hlbv⟩ := hr
  have h1 : Continuous (fun s : ℝ≥0 => x.1.V 0 s) := by
    have h := hVc.comp NNReal.continuous_coe
    simpa only [Function.comp_def, Real.toNNReal_coe] using h
  have h2 : Continuous (fun s : ℝ≥0 => x.1.V 0 0 +
      cotInt (fun u => fullTurn - (x.1.W u - x.1.V 0 u)) s) := by
    refine continuous_const.add (continuous_iff_continuousAt.2 fun s0 => ?_)
    have hci := (InteriorBV x.1 (s0+1) hsep hlbv).2
    have h := intervalIntegral.continuousOn_primitive_interval
      (a := (0:ℝ)) (b := ((s0+1 : ℝ≥0):ℝ)) (μ := volume) ((intervalIntegrable_iff' (by simp)).1 hci)
    have h' := h.comp (s := Iic (s0+1)) (f := fun s : ℝ≥0 => (s:ℝ))
      NNReal.continuous_coe.continuousOn (fun s hs => by
        rw [uIcc_of_le (NNReal.coe_nonneg _)]
        exact ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩)
    exact h'.continuousAt (Iic_mem_nhds (lt_add_one s0))
  have hd : DenseRange (fun r : ℚ => (r:ℝ).toNNReal) :=
    (Function.Surjective.denseRange
      (fun y : ℝ≥0 => ⟨(y:ℝ), Real.toNNReal_coe⟩ :
        Function.Surjective Real.toNNReal)).comp Rat.denseRange_cast
      continuous_real_toNNReal
  exact congr_fun (hd.equalizer h1 h2 (funext hx)) t

end IGBlueprint.Lib.N34_2
