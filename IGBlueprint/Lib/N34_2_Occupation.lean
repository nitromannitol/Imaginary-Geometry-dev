import IGBlueprint.Lib.N34_2_InteriorBV
import IGBlueprint.Lib.N34_2_ItoBound

/-! Card 34.2/24: the gap spends no time at the endpoints. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

theorem bv_sub {α : Type*} [LinearOrder α] {f g : α → ℝ} {s : Set α}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun u => f u - g u) s := by
  have h : eVariationOn (fun u => f u - g u) s ≤ eVariationOn f s + eVariationOn g s := by
    refine iSup_le fun P => ?_
    refine le_trans (Finset.sum_le_sum (g := fun i =>
      edist (f (P.2.1 (i+1))) (f (P.2.1 i)) + edist (g (P.2.1 (i+1))) (g (P.2.1 i)))
      fun i _ => ?_) ?_
    · show edist (f (P.2.1 (i+1)) - g (P.2.1 (i+1))) (f (P.2.1 i) - g (P.2.1 i)) ≤ _
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact (edist_add_add_le _ _ _ _).trans (by rw [edist_neg_neg])
    · rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le (f := f) P.2.2.1 P.2.2.2)
        (eVariationOn.sum_le (f := g) P.2.2.1 P.2.2.2)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) h

theorem drift_bv {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ} (hv : BoundedVariationOn v (Icc 0 T))
    (c d : ℝ) : BoundedVariationOn (fun u => c*u - d*v u) (Icc 0 T) := by
  have h1 : BoundedVariationOn (fun u => c*u) (Icc 0 T) := by
    have h := (LipschitzWith.locallyBoundedVariationOn
      (f := fun u : ℝ => c*u) (C := ‖c‖₊) (lipschitzWith_smul c) (Icc 0 T))
      0 T (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
    rwa [inter_self] at h
  have h3 : BoundedVariationOn (fun u => d*v u) (Icc 0 T) :=
    (lipschitzWith_smul d).comp_boundedVariationOn hv
  exact bv_sub h1 h3

theorem ae_zero_of_summable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hi : ∀ n, Integrable (f n) μ) (h0 : ∀ n x, 0 ≤ f n x) {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ n, ∫ x, f n x ∂μ ≤ b n) : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hm : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (f n x)) μ := fun n =>
    (hi n).aemeasurable.ennreal_ofReal
  have hsum : ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have hb0 : ∀ n, 0 ≤ b n := fun n => (integral_nonneg (h0 n)).trans (h n)
    have hle : ∀ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ ≤ ENNReal.ofReal (b n) := fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (h0 n))]
      exact ENNReal.ofReal_le_ofReal (h n)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hb]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hsum] with x hx
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simpa [Function.comp_def, ENNReal.toReal_ofReal (h0 _ x)] using h2

variable {p : Seed}

theorem good_paths (w : CircleWord) (M : Measure DiskPair)
    (hc : ∀ᵐ x ∂(M), let r := x.1
        w = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ ∧
        r.frozen w ∧ r.life = ⊤ ∧
        separatorODE (Ici 0) (fun t : ℝ => r.W t.toNNReal) (fun t : ℝ => r.V 0 t.toNNReal) ∧
        LocallyBoundedVariationOn (fun t : ℝ => r.V 0 t.toNNReal) (Ici 0)) :
    ∀ᵐ x ∂M,
      Continuous (fun u : ℝ => x.1.W u.toNNReal) ∧
      Continuous (fun u : ℝ => x.1.V 0 u.toNNReal) ∧
      (∀ u : ℝ, 0 ≤ u → x.1.W u.toNNReal - x.1.V 0 u.toNNReal ∈ Icc 0 fullTurn) ∧
      (∀ T : ℝ≥0, BoundedVariationOn (fun u : ℝ => x.1.V 0 u.toNNReal) (Icc 0 T)) := by
  filter_upwards [hc] with x hx
  obtain ⟨-, hfr, -, hsep, hbv⟩ := hx
  refine ⟨hfr.1.comp continuous_real_toNNReal, (hfr.2.1 0).comp continuous_real_toNNReal,
    fun u hu => (hsep.2.2 u hu).1, fun T => ?_⟩
  have h := hbv 0 T self_mem_Ici (mem_Ici.2 T.coe_nonneg)
  rwa [inter_eq_self_of_subset_right Icc_subset_Ici_self] at h

/-- The primitive of a continuous function. -/
theorem prim_deriv {g : ℝ → ℝ} (hg : Continuous g) :
    Differentiable ℝ (fun y => ∫ s in (0:ℝ)..y, g s) ∧
      deriv (fun y => ∫ s in (0:ℝ)..y, g s) = g := by
  have h : ∀ y, HasDerivAt (fun y => ∫ s in (0:ℝ)..y, g s) (g y) y := fun y =>
    (hg.integral_hasStrictDerivAt 0 y).hasDerivAt
  exact ⟨fun y => (h y).differentiableAt, funext fun y => (h y).deriv⟩

theorem prim_contDiff {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ 2 (fun y => ∫ s in (0:ℝ)..y, ∫ r in (0:ℝ)..s, g r) ∧
      deriv (fun y => ∫ s in (0:ℝ)..y, ∫ r in (0:ℝ)..s, g r) =
        (fun s => ∫ r in (0:ℝ)..s, g r) ∧
      deriv (deriv (fun y => ∫ s in (0:ℝ)..y, ∫ r in (0:ℝ)..s, g r)) = g := by
  obtain ⟨hd1, he1⟩ := prim_deriv hg
  obtain ⟨hd2, he2⟩ := prim_deriv hd1.continuous
  refine ⟨?_, he2, by rw [he2, he1]⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
  refine ⟨hd2, fun h => absurd h (by decide), ?_⟩
  rw [he2, contDiff_one_iff_deriv, he1]
  exact ⟨hd1, hg⟩

theorem occupation_point (hp : p.good) (w : CircleWord) (M : Measure DiskPair)
    [IsProbabilityMeasure M]
    (hc : w.legal ∧
      (M).map Prod.snd = gffLaw dWin (w.harmonic p.q (p.C+p.P)) ∧
      ∀ᵐ x ∂(M), let r := x.1
        w = CircleWord.reciprocal (r.W 0) (r.V 0 0) p.ρ ∧
        r.frozen w ∧ r.life = ⊤ ∧
        separatorODE (Ici 0) (fun t : ℝ => r.W t.toNNReal) (fun t : ℝ => r.V 0 t.toNNReal) ∧
        LocallyBoundedVariationOn (fun t : ℝ => r.V 0 t.toNNReal) (Ici 0))
    (hb : ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair),
      Adapted F (fun t x => x.1.past t) ∧
      InteractingSLE.IsFilteredBrownianReal F (fun t : ℝ≥0 => fun x : DiskPair =>
      (x.1.W t - x.1.W 0 + p.ρ/2*(x.1.V 0 t - x.1.V 0 0))/Real.sqrt p.q - p.b*t) M)
    (T : ℝ≥0) (a : ℝ) :
    ∀ᵐ x ∂M, ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),
      x.1.W u.toNNReal - x.1.V 0 u.toNNReal ≠ a := by
  have hT : (0:ℝ) ≤ T := T.coe_nonneg
  have hq : 0 < p.q := hp.1
  set X : ℝ → DiskPair → ℝ := fun u x => x.1.W u.toNNReal - x.1.V 0 u.toNNReal with hX
  set V : ℝ → DiskPair → ℝ := fun u x => Real.sqrt p.q*p.b*u -
    (1+p.ρ/2)*x.1.V 0 u.toNNReal with hV
  set g : ℕ → ℝ → ℝ := fun n y => max 0 (1 - 2^n*|y - a|) with hg
  have hgc : ∀ n, Continuous (g n) := fun n => by
    refine continuous_const.max (continuous_const.sub (continuous_const.mul ?_))
    exact (continuous_id.sub continuous_const).abs
  have hg0 : ∀ n y, 0 ≤ g n y := fun n y => le_max_left _ _
  have hg1 : ∀ n y, g n y ≤ 1 := fun n y => max_le zero_le_one
    (sub_le_self _ (mul_nonneg (pow_nonneg zero_le_two n) (abs_nonneg _)))
  set h2 : ℕ → ℝ := fun n => (1/2:ℝ)^n with hh2
  have hh0 : ∀ n, 0 ≤ h2 n := fun n => by simp only [hh2]; positivity
  set f : ℕ → ℝ → ℝ := fun n y => ∫ s in (0:ℝ)..y, ∫ r in (0:ℝ)..s, g n r with hf
  have hfc : ∀ n, ContDiff ℝ 2 (f n) := fun n => (prim_contDiff (hgc n)).1
  have hf1 : ∀ n, deriv (f n) = fun s => ∫ r in (0:ℝ)..s, g n r :=
    fun n => (prim_contDiff (hgc n)).2.1
  have hf2 : ∀ n, deriv (deriv (f n)) = g n := fun n => (prim_contDiff (hgc n)).2.2
  -- bounds
  have hGb : ∀ n s, 0 ≤ s → |∫ r in (0:ℝ)..s, g n r| ≤ 2*h2 n := by
    intro n s hs
    have h0 : 0 ≤ ∫ r in (0:ℝ)..s, g n r :=
      intervalIntegral.integral_nonneg hs fun r _ => hg0 n r
    rw [abs_of_nonneg h0, intervalIntegral.integral_of_le hs]
    set J : Set ℝ := Icc (a - h2 n) (a + h2 n) with hJ
    have hle : ∀ r, g n r ≤ J.indicator (fun _ => (1:ℝ)) r := by
      intro r
      by_cases hr : r ∈ J
      · rw [indicator_of_mem hr]; exact hg1 n r
      · rw [indicator_of_notMem hr]
        have h : h2 n < |r - a| := by
          by_contra hcon
          rw [not_lt, abs_le] at hcon
          exact hr ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
        have h' : 1 ≤ 2^n*|r - a| := by
          have e : (2:ℝ)^n*h2 n = 1 := by
            simp only [hh2]; rw [← mul_pow]; norm_num
          rw [← e]
          exact mul_le_mul_of_nonneg_left h.le (pow_nonneg zero_le_two n)
        exact max_le le_rfl (by linarith)
    have hJi : Integrable (J.indicator (fun _ => (1:ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (measure_Icc_lt_top.ne))
    calc ∫ r in Ioc 0 s, g n r ≤ ∫ r in Ioc 0 s, J.indicator (fun _ => (1:ℝ)) r :=
          integral_mono ((hgc n).integrableOn_Ioc) hJi.integrableOn hle
      _ ≤ ∫ r, J.indicator (fun _ => (1:ℝ)) r :=
          setIntegral_le_integral hJi (Eventually.of_forall fun r =>
            indicator_nonneg (fun _ _ => zero_le_one) r)
      _ = 2*h2 n := by
          rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one,
            measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hh0 n])]
          ring
  have hfb : ∀ n y, y ∈ Icc 0 fullTurn → |f n y| ≤ 2*h2 n*fullTurn := by
    intro n y hy
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := y)
      (C := 2*h2 n) (f := fun s => ∫ r in (0:ℝ)..s, g n r) (fun s hs => by
        rw [uIoc_of_le hy.1] at hs
        rw [Real.norm_eq_abs]; exact hGb n s hs.1.le)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hy.2 (by linarith [hh0 n]))
  -- Itô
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
  have hZint : ∀ n, ∫ x, (Z n x)^2 ∂M ≤ p.q*(4*T*(1/4:ℝ)^n) := by
    intro n
    refine (hZb n).trans (mul_le_mul_of_nonneg_left ?_ hq.le)
    have h : ∫ x, (∫ u in (0:ℝ)..T, (deriv (f n) (X u x))^2) ∂M ≤
        ∫ _ : DiskPair, (4*T*(1/4:ℝ)^n) ∂M := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
        intervalIntegral.integral_nonneg hT fun u _ => sq_nonneg _) (integrable_const _) ?_
      filter_upwards [hpaths] with x hx
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (T:ℝ))
        (C := (2*h2 n)^2) (f := fun u => (deriv (f n) (X u x))^2) (fun u hu => by
          rw [uIoc_of_le hT] at hu
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [hf1]
          exact hGb n _ (hx.2.2.1 u hu.1.le).1)
      rw [sub_zero, abs_of_nonneg hT, Real.norm_eq_abs] at h
      refine (le_abs_self _).trans (h.trans_eq ?_)
      have e : (h2 n)^2 = (1/4:ℝ)^n := by
        simp only [hh2]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, e]; ring
    simpa using h
  have hZ0 : ∀ᵐ x ∂M, Tendsto (fun n => (Z n x)^2) atTop (𝓝 0) := by
    refine ae_zero_of_summable (fun n => (hZm n).integrable_sq) (fun n x => sq_nonneg _)
      ?_ hZint
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _
  filter_upwards [hpaths, hZ0, ae_all_iff.2 hZa] with x hx hZx hA
  obtain ⟨hWc, hVc, hXI, hbv⟩ := hx
  have hXc : Continuous (fun u => X u x) := hWc.sub hVc
  set Vt : ℝ → ℝ := fun u => V u x with hVt
  have hVtbv : BoundedVariationOn Vt (Icc 0 (T:ℝ)) := drift_bv hT (hbv T) _ _
  set K : ℝ := (eVariationOn Vt (Icc 0 (T:ℝ))).toReal with hK
  set I : ℕ → ℝ := fun n => ∫ u in (0:ℝ)..T, g n (X u x) with hIdef
  have hI0 : ∀ n, 0 ≤ I n := fun n => intervalIntegral.integral_nonneg hT fun u _ => hg0 _ _
  have hbound : ∀ n, p.q/2*I n ≤ (4*fullTurn + 2*K)*h2 n + |Z n x| := by
    intro n
    have hL : |f n (X T x) - f n (X 0 x) - Z n x - p.q/2 * I n| ≤ 2*h2 n*K := by
      have h := hA n
      rw [hf2] at h
      refine le_of_tendsto' h.abs fun m => ?_
      have hterm : ∀ k ∈ Finset.range (2^m),
          |deriv (f n) (X (dyT T m k) x) *
            (V (dyT T m (k+1)) x - V (dyT T m k) x)| ≤
          2*h2 n*|Vt (dyT T m (k+1)) - Vt (dyT T m k)| := by
        intro k hk
        have hk' := Finset.mem_range.1 hk
        have h0 := (dyT_mem hT (n := m) hk'.le).1
        rw [abs_mul, hf1]
        exact mul_le_mul_of_nonneg_right (hGb n _ (hXI _ h0).1) (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (dyT_variation hT hVtbv m) (by linarith [hh0 n])
    have h1 := hfb n _ (hXI (T:ℝ) hT)
    have h3 := hfb n _ (hXI 0 le_rfl)
    have h4 := (abs_le.1 hL).1
    have h5 := (abs_le.1 h1).2
    have h6 := (abs_le.1 h3).1
    have h7 := neg_abs_le (Z n x)
    simp only [hX] at h4 h5 h6 ⊢
    nlinarith
  have hIlim : Tendsto I atTop (𝓝 0) := by
    have hZabs : Tendsto (fun n => |Z n x|) atTop (𝓝 0) := by
      have h := hZx.sqrt
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
    have hh : Tendsto h2 atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := ((hh.const_mul (4*fullTurn + 2*K)).add hZabs).const_mul (2/p.q)
    simp only [mul_zero, add_zero] at h
    refine squeeze_zero hI0 (fun n => ?_) h
    have h1 := mul_le_mul_of_nonneg_left (hbound n) (div_pos two_pos hq).le
    have e : 2/p.q*(p.q/2*I n) = I n := by field_simp
    rwa [e] at h1
  -- the level set has no mass
  set E : Set ℝ := {u | X u x = a} with hE
  have hEm : MeasurableSet E := (isClosed_eq hXc continuous_const).measurableSet
  have hmass : ∀ n, (volume.restrict (Ioc 0 (T:ℝ))).real E ≤ I n := by
    intro n
    have e : I n = ∫ u in Ioc 0 (T:ℝ), g n (X u x) := intervalIntegral.integral_of_le hT
    rw [e, ← integral_indicator_one hEm]
    refine integral_mono ((integrable_const (1:ℝ)).indicator hEm)
      ((hgc n).comp hXc).integrableOn_Ioc fun u => ?_
    by_cases hu : u ∈ E
    · rw [indicator_of_mem hu]
      have hu' : X u x = a := hu
      simp [hg, hu']
    · rw [indicator_of_notMem hu]; exact hg0 _ _
  have hzero : (volume.restrict (Ioc 0 (T:ℝ))) E = 0 := by
    have h : (volume.restrict (Ioc 0 (T:ℝ))).real E ≤ 0 := ge_of_tendsto' hIlim hmass
    have h' := le_antisymm h measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h'
  rw [← restrict_Ioc_eq_restrict_Icc, ae_iff]
  simpa only [ne_eq, not_not] using hzero

theorem Occupation (hp : p.good) (w : CircleWord) (M : Measure DiskPair) [IsProbabilityMeasure M]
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
    ∀ᵐ x ∂M, ∀ t : ℝ≥0, noCollisionTime (fun u =>
      fullTurn - (x.1.W u - x.1.V 0 u)) t := by
  have h0 := ae_all_iff.2 fun N : ℕ => occupation_point hp w M hc hb (N:ℝ≥0) 0
  have h1 := ae_all_iff.2 fun N : ℕ => occupation_point hp w M hc hb (N:ℝ≥0) fullTurn
  filter_upwards [h0, h1, good_paths w M hc.2.2, hc.2.2] with x hx0 hx1 hx hr t
  obtain ⟨hWc, hVc, hXI, -⟩ := hx
  obtain ⟨-, -, -, hsep, hbv⟩ := hr
  set X : ℝ → ℝ := fun u => x.1.W u.toNNReal - x.1.V 0 u.toNNReal with hX
  have hXc : Continuous X := hWc.sub hVc
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 ((N:ℝ≥0):ℝ) := Icc_subset_Icc_right (by exact_mod_cast hN)
  have hae : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) t), X u ∈ Ioo 0 fullTurn := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hx0 N),
      ae_restrict_of_ae_restrict_of_subset hsub (hx1 N),
      ae_restrict_mem measurableSet_Icc] with u a b hu
    have h := hXI u hu.1
    exact ⟨lt_of_le_of_ne h.1 (Ne.symm a), lt_of_le_of_ne h.2 b⟩
  have hint := (InteriorBV x.1 t hsep hbv).1
  have hsum : IntegrableOn (fun u => (X u)⁻¹ + (fullTurn - X u)⁻¹) (Icc (0:ℝ) t) := by
    refine hint.congr ?_
    filter_upwards [hae] with u hu
    exact if_pos hu
  have hA : IntegrableOn (fun u => (X u)⁻¹) (Icc (0:ℝ) t) := by
    refine hsum.mono' hXc.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [hae] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hu.1.le)]
    exact le_add_of_nonneg_right (inv_nonneg.2 (sub_nonneg.2 hu.2.le))
  have hB : IntegrableOn (fun u => (fullTurn - X u)⁻¹) (Icc (0:ℝ) t) := by
    refine hsum.mono' (measurable_const.sub hXc.measurable).inv.aestronglyMeasurable ?_
    filter_upwards [hae] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (sub_nonneg.2 hu.2.le))]
    exact le_add_of_nonneg_left (inv_nonneg.2 hu.1.le)
  have h2 : (2:ℝ)*π = fullTurn := rfl
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with u hu
    rw [h2]
    exact ⟨sub_pos.2 hu.2, sub_lt_self _ hu.1⟩
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).2 hB
  · refine (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).2 ?_
    refine hA.congr (Eventually.of_forall fun u => ?_)
    show (X u)⁻¹ = (2*π - (fullTurn - X u))⁻¹
    rw [h2, sub_sub_cancel]

end IGBlueprint.Lib.N34_2
