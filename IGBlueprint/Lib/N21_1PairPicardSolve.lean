import IGBlueprint.Lib.N21_1PairAdaptIntegral
import IGBlueprint.Lib.N21_1PairForcedCompare
import IGBlueprint.Lib.N21_1PairPicard

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open OneRad OneLaw

/-- Start the original-clock two-gap equation when the second cotangent has
been extended to a globally bounded Lipschitz function. Only the first gap
retains its singular drift. The iteration is in the corrected second
coordinate, and the forced scalar equation is solved afresh at each step. -/
theorem exists_one_sided_pair {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q μ l r : ℝ}
    (hq : 0 < q) (hr : -2 < r) {Zₓ Zᵧ : Ω → ℝ}
    (hZₓm : Measurable[F 0] Zₓ) (hZᵧm : Measurable[F 0] Zᵧ)
    (hZₓ : ∀ ω, Zₓ ω ∈ Icc 0 (2 * π))
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {c : ℝ → ℝ} (hc : Continuous c) {M L : ℝ} (hM : ∀ y, |c y| ≤ M) (hL : 0 ≤ L)
    (hLip : ∀ y z, |c y - c z| ≤ L * |y-z|) (T : ℝ≥0) :
    ∃ X Y : ℝ≥0 → Ω → ℝ,
      (∀ t, Measurable[F t] (X t)) ∧ (∀ t, Measurable[F t] (Y t)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ ω t, X t ω ∈ Icc 0 (2 * π)) ∧ (∀ ω, X 0 ω = Zₓ ω) ∧ (∀ ω, Y 0 ω = Zᵧ ω) ∧
      ∀ᵐ ω ∂P, (∀ t, noCollisionTime (fun u => X u ω) t) ∧ ∀ t ≤ T,
        X t ω = Zₓ ω - Real.sqrt q * B t ω + q * μ * t + (1 + r / 2) * cotInt (fun u => X u ω) t -
          l / 2 * (∫ u in (0 : ℝ)..t, c (Y u.toNNReal ω)) ∧
        Y t ω = Zᵧ ω + Real.sqrt q * B t ω - q * μ * t + (1 + l / 2) *
          (∫ u in (0 : ℝ)..t, c (Y u.toNNReal ω)) - r / 2 * cotInt (fun u => X u ω) t := by
  classical
  let α := r / (r+2)
  let p := 1 + r/2
  let β := 1 + l/2 - α*(l/2)
  let G (y : ℝ) := q * μ - l/2 * c y
  let K := (|α| * |l/2| + |β|) * L
  have hp : 0 < p := by dsimp [p]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hα : α*p = r/2 := by
    dsimp [α,p]
    have h : r+2 ≠ 0 := by linarith
    field_simp
    ring
  have hGc : Continuous G := continuous_const.sub (continuous_const.mul hc)
  have hGb (y : ℝ) : |G y| ≤ |q*μ| + |l/2| *M := by
    unfold G
    calc
      _ ≤ |q*μ| + |l/2 * c y| := abs_sub _ _
      _ = |q*μ| + |l/2| * |c y| := by rw [abs_mul (l/2) (c y)]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _))
  have hGL (y z : ℝ) : |G y - G z| ≤ |l/2| *L* |y-z| := by
    rw [show G y - G z = -(l/2)*(c y-c z) by unfold G; ring, abs_mul, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip y z) (abs_nonneg _)
  let A := {Y : ℝ≥0 → Ω → ℝ // (∀ t, Measurable[F t] (Y t)) ∧ (∀ ω, Continuous (Y · ω))}
  have hExists (Y : A) := exists_forced_random_gap hq hr hZₓm hZₓ hnull hB hBc hB₀ Y.2.1 Y.2.2 hGc hGb T
  let xOf (Y : A) := Classical.choose (hExists Y)
  have hxOf (Y : A) := Classical.choose_spec (hExists Y)
  let yNext (Y : A) (t : ℝ≥0) (ω : Ω) := Zᵧ ω + (1-α)*Real.sqrt q*B t ω -
    α*(xOf Y t ω-Zₓ ω) - (1-α)*q*μ*t + β*(∫ u in (0 : ℝ)..t, c (Y.1 u.toNNReal ω))
  have hNextm (Y : A) (t : ℝ≥0) : Measurable[F t] (yNext Y t) := by
    exact ((((hZᵧm.mono (F.mono zero_le) le_rfl).add (measurable_const.mul (hB.2.1 t))).sub
      (measurable_const.mul (((hxOf Y).1 t).sub (hZₓm.mono (F.mono zero_le) le_rfl)))).sub measurable_const).add
        (measurable_const.mul (measurable_adapted_integral Y.2.1 Y.2.2 hc t))
  have hNextc (Y : A) (ω : Ω) : Continuous (yNext Y · ω) := by
    exact (((continuous_const.add (continuous_const.mul (hBc ω))).sub
      (continuous_const.mul (((hxOf Y).2.1 ω).sub continuous_const))).sub
      (continuous_const.mul NNReal.continuous_coe)).add
        (continuous_const.mul (continuous_adapted_integral Y.2.2 hc ω))
  let next (Y : A) : A := ⟨yNext Y, hNextm Y, hNextc Y⟩
  let Yseq : ℕ → A := Nat.rec (⟨fun _ => Zᵧ,fun t => hZᵧm.mono (F.mono zero_le) le_rfl,
    fun _ => continuous_const⟩ : A) (fun _ Y => next Y)
  let Xseq (n : ℕ) := xOf (Yseq n)
  have hYn (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      (Yseq (n+1)).1 t ω = yNext (Yseq n) t ω := rfl
  have hYn0 (n : ℕ) (ω : Ω) : (Yseq n).1 0 ω = Zᵧ ω := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [hYn]
      have hz : xOf (Yseq n) 0 ω = Zₓ ω := (hxOf (Yseq n)).2.2.2.1 ω
      simp only [yNext,hB₀,hz,mul_zero,sub_self,sub_zero,add_zero,NNReal.coe_zero,intervalIntegral.integral_same]
  let GoodResponse (Y : A) (ω : Ω) :=
    (∀ t, noCollisionTime (fun u => xOf Y u ω) t) ∧
    ∀ t ≤ T, xOf Y t ω = Zₓ ω - Real.sqrt q * B t ω + (r+2)/2 * cotInt (fun u => xOf Y u ω) t +
      ∫ u in (0 : ℝ)..t, G (Y.1 u.toNNReal ω)
  let Good (ω : Ω) := ∀ n, GoodResponse (Yseq n) ω
  have hGood : ∀ᵐ ω ∂P, Good ω :=
    ae_all_iff.2 fun n => (hxOf (Yseq n)).2.2.2.2
  let E := (toMeasurable P {ω | ¬Good ω})ᶜ
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := by
    rw [ae_iff,show {ω | ω ∉ E} = toMeasurable P {ω | ¬Good ω} by ext ω; simp [E],measure_toMeasurable]
    exact ae_iff.1 hGood
  have hE0 : MeasurableSet[F 0] E := by
    have hm : MeasurableSet Eᶜ := hEm.compl
    have h0 : P Eᶜ = 0 := ae_iff.1 hEa
    simpa only [compl_compl] using (hnull Eᶜ hm h0).compl
  have hEg (ω : Ω) (hω : ω ∈ E) : Good ω := by
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  have hResponse (Y Y' : A) (ω : Ω) (hg1 : GoodResponse Y ω) (hg2 : GoodResponse Y' ω)
      (t : ℝ≥0) (ht : t ≤ T) :
      |xOf Y t ω - xOf Y' t ω| ≤ |l/2| * L *
        ∫ u in (0 : ℝ)..t, |Y.1 u.toNNReal ω - Y'.1 u.toNNReal ω| := by
    have hA₁ : Continuous (fun u : ℝ≥0 => G (Y.1 u ω)) := hGc.comp (Y.2.2 ω)
    have hA₂ : Continuous (fun u : ℝ≥0 => G (Y'.1 u ω)) := hGc.comp (Y'.2.2 ω)
    have hcmp := forced_gap_comparison hp.le ((hxOf Y).2.1 ω) ((hxOf Y').2.1 ω)
      hA₁ hA₂ (hg1.1 T) (hg2.1 T)
      (z₁ := Zₓ ω) (z₂ := Zₓ ω) (B := fun t => -Real.sqrt q * B t ω)
      (fun t ht => by simpa only [p,sub_eq_add_neg,neg_mul,show (r+2)/2 = 1+r/2 by ring] using hg1.2 t ht)
      (fun t ht => by simpa only [p,sub_eq_add_neg,neg_mul,show (r+2)/2 = 1+r/2 by ring] using hg2.2 t ht) t ht
    simp only [sub_self,abs_zero,zero_add] at hcmp
    refine hcmp.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on t.2
    · exact ((hA₁.comp continuous_real_toNNReal).sub (hA₂.comp continuous_real_toNNReal)).abs.intervalIntegrable _ _
    · exact (continuous_const.mul (((Y.2.2 ω).comp continuous_real_toNNReal).sub
        ((Y'.2.2 ω).comp continuous_real_toNNReal)).abs).intervalIntegrable _ _
    · exact fun u _ => hGL _ _
  have hXcmp (ω : Ω) (hω : ω ∈ E) (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      |Xseq (n+1) t ω - Xseq n t ω| ≤ |l/2| * L *
        ∫ u in (0 : ℝ)..t, |(Yseq (n+1)).1 u.toNNReal ω - (Yseq n).1 u.toNNReal ω| :=
    hResponse (Yseq (n+1)) (Yseq n) ω (hEg ω hω (n+1)) (hEg ω hω n) t ht
  have hYcmp (ω : Ω) (hω : ω ∈ E) (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      |(Yseq (n+2)).1 t ω - (Yseq (n+1)).1 t ω| ≤ K *
        ∫ u in (0 : ℝ)..t, |(Yseq (n+1)).1 u.toNNReal ω - (Yseq n).1 u.toNNReal ω| := by
    have hI₁ : IntervalIntegrable (fun u : ℝ => c ((Yseq (n+1)).1 u.toNNReal ω)) volume 0 t :=
      (hc.comp (((Yseq (n+1)).2.2 ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hI₂ : IntervalIntegrable (fun u : ℝ => c ((Yseq n).1 u.toNNReal ω)) volume 0 t :=
      (hc.comp (((Yseq n).2.2 ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hn : |∫ u in (0 : ℝ)..t, (c ((Yseq (n+1)).1 u.toNNReal ω) - c ((Yseq n).1 u.toNNReal ω))| ≤
        L * ∫ u in (0 : ℝ)..t, |(Yseq (n+1)).1 u.toNNReal ω - (Yseq n).1 u.toNNReal ω| := by
      have hh := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun u =>
        c ((Yseq (n+1)).1 u.toNNReal ω) - c ((Yseq n).1 u.toNNReal ω)) t.2
      rw [Real.norm_eq_abs] at hh
      refine hh.trans ?_
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on t.2 (hI₁.sub hI₂).norm
        ((continuous_const.mul ((((Yseq (n+1)).2.2 ω).comp continuous_real_toNNReal |>.sub
          (((Yseq n).2.2 ω).comp continuous_real_toNNReal)).abs)).intervalIntegrable _ _)
      exact fun u _ => by simpa only [Real.norm_eq_abs,Pi.mul_apply,Pi.sub_apply,Function.comp_apply] using hLip _ _
    rw [hYn (n+1),hYn n]
    have heq : yNext (Yseq (n+1)) t ω - yNext (Yseq n) t ω =
        -(α * (Xseq (n+1) t ω - Xseq n t ω)) +
        β * (∫ u in (0 : ℝ)..t, (c ((Yseq (n+1)).1 u.toNNReal ω) - c ((Yseq n).1 u.toNNReal ω))) := by
      unfold yNext Xseq
      rw [intervalIntegral.integral_sub hI₁ hI₂]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_neg,abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hXcmp ω hω n t ht) (abs_nonneg α)
    have h2 := mul_le_mul_of_nonneg_left hn (abs_nonneg β)
    dsimp [K]
    nlinarith [add_le_add h1 h2]
  have hlim (ω : Ω) (hω : ω ∈ E) :
      ∃ y : ℝ → ℝ, Continuous y ∧ TendstoUniformlyOn
        (fun n t => (Yseq n).1 t.toNNReal ω) y atTop (Icc 0 (T : ℝ)) := by
    apply picard_converges T.2 hK (fun n => ((Yseq n).2.2 ω).comp continuous_real_toNNReal)
    intro n t ht
    simpa only [Function.comp_apply, Real.coe_toNNReal _ ht.1] using hYcmp ω hω n t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2)
  let Y (t : ℝ≥0) (ω : Ω) := if ω ∈ E then limUnder atTop (fun n => (Yseq n).1 (min t T) ω) else Zᵧ ω
  have hYm (t : ℝ≥0) : Measurable[F t] (Y t) := by
    letI : MeasurableSpace Ω := F t
    apply Measurable.ite (F.mono zero_le E hE0)
    · exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (((Yseq n).2.1 (min t T)).mono (F.mono (min_le_left _ _)) le_rfl).stronglyMeasurable)).measurable
    · exact hZᵧm.mono (F.mono zero_le) le_rfl
  have hYread (ω : Ω) (hω : ω ∈ E) {y : ℝ → ℝ}
      (hy : TendstoUniformlyOn (fun n t => (Yseq n).1 t.toNNReal ω) y atTop (Icc 0 (T : ℝ)))
      (t : ℝ≥0) : Y t ω = y (min t T : ℝ≥0) := by
    have ht : ((min t T : ℝ≥0) : ℝ) ∈ Icc 0 (T : ℝ) := ⟨(min t T).2,NNReal.coe_le_coe.2 (min_le_right _ _)⟩
    have h := hy.tendsto_at ht
    simp only [Real.toNNReal_coe] at h
    simp only [Y,hω,if_true,h.limUnder_eq]
  have hYc (ω : Ω) : Continuous (Y · ω) := by
    by_cases hω : ω ∈ E
    · obtain ⟨y,hyc,hy⟩ := hlim ω hω
      have heq : (fun t => Y t ω) = fun t => y (min t T : ℝ≥0) := funext (hYread ω hω hy)
      rw [heq]
      exact hyc.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
    · simp only [Y,hω,if_false]; exact continuous_const
  have hY0 (ω : Ω) : Y 0 ω = Zᵧ ω := by
    by_cases hω : ω ∈ E
    · have hmin : min (0 : ℝ≥0) T = 0 := min_eq_left bot_le
      simp only [Y,hω,if_true,hmin,hYn0]
      exact tendsto_const_nhds.limUnder_eq
    · simp only [Y,hω,if_false]
  let Yfin : A := ⟨Y,hYm,hYc⟩
  let X := xOf Yfin
  have hX := hxOf Yfin
  refine ⟨X,Y,hX.1,hYm,hX.2.1,hYc,hX.2.2.1,hX.2.2.2.1,hY0,?_⟩
  filter_upwards [hEa,hX.2.2.2.2] with ω hω hxgood
  refine ⟨hxgood.1,fun t ht => ?_⟩
  obtain ⟨y,hyc,hy⟩ := hlim ω hω
  have hYnlim : TendstoUniformlyOn (fun n u => (Yseq n).1 u.toNNReal ω) (fun u => Y u.toNNReal ω) atTop (Icc 0 (T : ℝ)) := by
    apply hy.congr_right
    intro u hu
    change y u = Y u.toNNReal ω
    rw [hYread ω hω hy, min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu.2),Real.coe_toNNReal _ hu.1]
  have hXlim : Tendsto (fun n => Xseq n t ω) atTop (𝓝 (X t ω)) := by
    have hbound (n : ℕ) : |Xseq n t ω - X t ω| ≤ |l/2| * L *
        ∫ u in (0 : ℝ)..t, |(Yseq n).1 u.toNNReal ω - Y u.toNNReal ω| :=
      hResponse (Yseq n) Yfin ω (hEg ω hω n) hxgood t ht
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let C' := 1 + |l/2| *L*(t : ℝ)
    have hC' : 0 < C' := by dsimp [C']; positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hYnlim (δ/C') (div_pos hδ hC')] with n hn
    rw [Real.dist_eq]
    have hi : (∫ u in (0 : ℝ)..t, |(Yseq n).1 u.toNNReal ω - Y u.toNNReal ω|) ≤ δ/C' * (t : ℝ) := by
      rw [← show (∫ u in (0 : ℝ)..t, δ/C') = δ/C' * (t : ℝ) by simp [smul_eq_mul] <;> ring]
      apply intervalIntegral.integral_mono_on t.2
        ((((Yseq n).2.2 ω).comp continuous_real_toNNReal |>.sub ((hYc ω).comp continuous_real_toNNReal)).abs.intervalIntegrable _ _)
        intervalIntegrable_const
      intro u hu
      have hh := hn u ⟨hu.1,hu.2.trans (NNReal.coe_le_coe.2 ht)⟩
      rw [Real.dist_eq,abs_sub_comm] at hh
      exact hh.le
    have hlt : |l/2| *L*(δ/C'*(t : ℝ)) < δ := by
      calc
        _ = (|l/2| *L*(t : ℝ)*δ)/C' := by ring
        _ < δ := (div_lt_iff₀ hC').2 (by
          rw [show |l/2| *L*(t : ℝ)*δ = δ*C' - δ by dsimp [C']; ring]
          linarith)
    exact (hbound n).trans_lt ((mul_le_mul_of_nonneg_left hi (mul_nonneg (abs_nonneg _) hL)).trans_lt hlt)
  -- The uniform convergence also passes the regularized cotangent drift
  -- through the interval integral, since the drift is bounded.
  have htendI : Tendsto (fun n => ∫ u in (0 : ℝ)..t, c ((Yseq n).1 u.toNNReal ω)) atTop
      (𝓝 (∫ u in (0 : ℝ)..t, c (Y u.toNNReal ω))) := by
    simp only [intervalIntegral.integral_of_le (show 0 ≤ (t : ℝ) from t.2)]
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hc.comp (((Yseq n).2.2 ω).comp continuous_real_toNNReal)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun _ => hM _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hc.continuousAt.tendsto.comp (hYnlim.tendsto_at ⟨hu.1.le,hu.2.trans (NNReal.coe_le_coe.2 ht)⟩))
  have htendY₀ : Tendsto (fun n => (Yseq n).1 t ω) atTop (𝓝 (Y t ω)) := by
    simpa only [Real.toNNReal_coe] using hYnlim.tendsto_at (show (t : ℝ) ∈ Icc 0 (T : ℝ) from ⟨t.2,NNReal.coe_le_coe.2 ht⟩)
  have htendY : Tendsto (fun n => (Yseq (n+1)).1 t ω) atTop (𝓝 (Y t ω)) :=
    htendY₀.comp (tendsto_add_atTop_nat 1)
  have hnextlim : Tendsto (fun n => yNext (Yseq n) t ω) atTop
      (𝓝 (Zᵧ ω+(1-α)*Real.sqrt q*B t ω-α*(X t ω-Zₓ ω)-(1-α)*q*μ*t+
        β*(∫ u in (0 : ℝ)..t, c (Y u.toNNReal ω)))) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hXlim.sub_const _))).sub_const _).add
      (tendsto_const_nhds.mul htendI))
  have hYeq := tendsto_nhds_unique htendY (hnextlim.congr fun n => (hYn n t ω).symm)
  have hxeq := hxgood.2 t ht
  have hGI : (∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω)) =
      q*μ*t-l/2 * ∫ u in (0 : ℝ)..t, c (Y u.toNNReal ω) := by
    unfold G
    have hci : IntervalIntegrable (fun u : ℝ => l/2 * c (Y u.toNNReal ω)) volume 0 t :=
      ((hc.comp ((hYc ω).comp continuous_real_toNNReal)).intervalIntegrable _ _).const_mul _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hci,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp [mul_comm] <;> ring
  change X t ω = Zₓ ω - Real.sqrt q * B t ω + (r+2)/2 * cotInt (fun u => X u ω) t +
    ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω) at hxeq
  rw [hGI, show (r+2)/2 = p by dsimp [p]; ring] at hxeq
  refine ⟨by rw [hxeq]; ring, ?_⟩
  rw [hYeq,hxeq]
  dsimp [β]
  linear_combination - (cotInt (fun u => X u ω) t) * hα

end IGBlueprint.Lib.N21_1Pair
