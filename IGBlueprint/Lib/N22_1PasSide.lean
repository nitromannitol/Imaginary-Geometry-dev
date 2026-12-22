import IGBlueprint.Lib.N22_1PasOcc

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Node 22.1: the separator direction moves by its limiting generator near a collision -/

namespace IGBlueprint.Lib.N22_1Pas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.Semimart

/-- The filtration from the time `q`. -/
def shiftF {Ω : Type*} {mΩ : MeasurableSpace Ω} (F : Filtration ℝ≥0 mΩ) (q : ℝ≥0) :
    Filtration ℝ≥0 mΩ where
  seq t := F (q + t)
  mono' _ _ h := F.mono (add_le_add_right h q)
  le' _ := F.le _

/-- A stopping time of the shifted filtration, shifted back. -/
theorem isStoppingTime_shift {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {q : ℝ≥0}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime (shiftF F q) (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0))) :
    IsStoppingTime F (fun ω => ((q + τ ω : ℝ≥0) : WithTop ℝ≥0)) := fun t => by
  by_cases hq : q ≤ t
  · have h1 : MeasurableSet[F (q + (t - q))] {ω | ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (t - q : ℝ≥0)} :=
      hτ (t - q)
    rw [add_tsub_cancel_of_le hq] at h1
    refine (congrArg (fun A => MeasurableSet[F t] A) (Set.ext fun ω => ?_)).mp h1
    show ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (t - q : ℝ≥0) ↔ ((q + τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ t
    rw [WithTop.coe_le_coe, WithTop.coe_le_coe, le_tsub_iff_left hq]
  · have e1 : {ω | ((q + τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, WithTop.coe_le_coe]
      exact fun hle => hq (le_self_add.trans hle)
    show MeasurableSet[F t] {ω | ((q + τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ t}
    rw [e1]; exact @MeasurableSet.empty _ (F t)

namespace Stp

variable {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {e : Ω → PlaneRay} {S : ℝ} {T : ℝ≥0} {θ : Ω → ℝ≥0}
  (h : Stp p P F e S T θ) (hp : p.good) (hk : kap p ≠ 0)
include h

omit [IsProbabilityMeasure P] in
/-- **The exit time from the neighbourhood of a collision after `q`**, capped at `q + r`. -/
theorem exists_exit {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (q r : ℝ≥0) : ∃ τ : Ω → ℝ≥0,
    IsStoppingTime F (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) ∧ (∀ ω, τ ω ≤ q + r) ∧
    (∀ ω, q ≤ τ ω) ∧
    (∀ ω, ∀ v ∈ Ioo (S + min (q : ℝ) (θ ω)) (S + min (τ ω : ℝ) (θ ω)), gapS σ v (e ω) ≤ π / 2) ∧
    (∀ ω, q + r ≤ θ ω → (∀ v ∈ Icc (S + q) (S + q + r), gapS σ v (e ω) < π / 2) →
      τ ω = q + r) := by
  have hpi := Real.pi_pos
  let Y : ℝ≥0 → Ω → ℝ := fun t ω =>
    gapS σ (S + min ((q + t : ℝ≥0) : ℝ) (θ ω)) (e ω) / (π / 2)
  have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω => by
    have hm : Continuous fun t : ℝ≥0 => S + min ((q + t : ℝ≥0) : ℝ) (θ ω) := by fun_prop
    exact ((continuous_gapS σ (e ω)).comp hm).div_const _
  have hY0 : ∀ t ω, 0 ≤ Y t ω := fun t ω => by
    have hm := rX_mem (S + min ((q + t : ℝ≥0) : ℝ) (θ ω)) (e ω)
    refine div_nonneg ?_ (by positivity)
    unfold gapS
    rcases hσ with rfl | rfl <;> linarith [hm.1, hm.2]
  have hYm : ∀ t, Measurable[shiftF F q t] (Y t) := fun t => by
    have h2 : Measurable[F (q + t)] fun ω => rX (S + min ((q + t : ℝ≥0) : ℝ) (θ ω)) (e ω) :=
      measurable_snd.comp (h.read (q + t))
    exact (measurable_const.add (measurable_const.mul (h2.sub measurable_const))).div_const _
  refine ⟨fun ω => q + hitTime Y r ω, isStoppingTime_shift (isStoppingTime_hitTime hYm hYc r),
    fun ω => add_le_add_right (hitTime_le Y r ω) q, fun ω => le_self_add, fun ω v hv => ?_,
    fun ω hθ hx => ?_⟩
  · have h1 : (q : ℝ) < θ ω := by
      by_contra hle
      rw [min_eq_right (not_lt.1 hle)] at hv
      have := min_le_right ((q + hitTime Y r ω : ℝ≥0) : ℝ) (θ ω)
      linarith [hv.1, hv.2]
    rw [min_eq_left h1.le] at hv
    have hv2 : v < S + min ((q + hitTime Y r ω : ℝ≥0) : ℝ) (θ ω) := hv.2
    have h2 := min_le_left ((q + hitTime Y r ω : ℝ≥0) : ℝ) (θ ω)
    have h3 := min_le_right ((q + hitTime Y r ω : ℝ≥0) : ℝ) (θ ω)
    have h6 : ((q + hitTime Y r ω : ℝ≥0) : ℝ) = q + hitTime Y r ω := NNReal.coe_add _ _
    have hv0 : 0 ≤ v - S - q := by linarith [hv.1]
    obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, (u : ℝ) = v - S - q := ⟨⟨v - S - q, hv0⟩, rfl⟩
    have h4 := abs_lt_of_lt_hitTime (Y := Y) hYc (T := r) (ω := ω) (t := u)
      (NNReal.coe_lt_coe.1 (by rw [hu]; linarith))
    have e1 : S + min ((q + u : ℝ≥0) : ℝ) (θ ω) = v := by
      rw [NNReal.coe_add, hu, min_eq_left (by linarith)]; ring
    have h5 : gapS σ (S + min ((q + u : ℝ≥0) : ℝ) (θ ω)) (e ω) / (π / 2) < 1 := (abs_lt.1 h4).2
    rw [e1, div_lt_one (by positivity)] at h5
    exact h5.le
  · show q + hitTime Y r ω = q + r
    congr 1
    refine le_antisymm (hitTime_le Y r ω) (not_lt.1 fun hlt => ?_)
    have h1 := coe_hitTime Y r ω
    have h2 : MathFin.exitTime Y 1 ω ≤ (r : WithTop ℝ≥0) := by
      by_contra h3
      rw [min_eq_right (not_le.1 h3).le] at h1
      exact absurd (WithTop.coe_injective h1) hlt.ne
    obtain ⟨u, hu, hu1⟩ := (MathFin.exitTime_le_iff hYc 1 r ω).1 h2
    have hu1' : (1 : ℝ) ≤ |Y u ω| := by exact_mod_cast hu1
    rw [abs_of_nonneg (hY0 _ _)] at hu1'
    have hur : (u : ℝ) ≤ r := NNReal.coe_le_coe.2 hu.2
    have hθ' : (q : ℝ) + r ≤ θ ω := by exact_mod_cast hθ
    have e1 : S + min ((q + u : ℝ≥0) : ℝ) (θ ω) = S + q + u := by
      rw [NNReal.coe_add, min_eq_left (by linarith)]; ring
    have h4 := hx (S + q + u) ⟨le_add_of_nonneg_right u.2, by linarith⟩
    have h5 : Y u ω < 1 := by
      show gapS σ (S + min ((q + u : ℝ≥0) : ℝ) (θ ω)) (e ω) / (π / 2) < 1
      rw [e1, div_lt_one (by positivity)]; exact h4
    linarith

include hp hk

/-- **The separator direction is absolutely continuous near a collision, up to the stop.** -/
theorem side_int {j0 jh : ℝ → ℝ} (c0 : ContDiff ℝ 3 j0) (ch : ContDiff ℝ 3 jh)
    (γ γ' : Fin 2 → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hD : ∀ v e, gapS σ v e ≤ π / 2 → 0 < hs v e → Ds p j0 jh γ γ' (hs v e) v e = 0)
    (q r : ℝ≥0) : ∀ᵐ ω ∂P, q + r ≤ θ ω →
      (∀ v ∈ Icc (S + q) (S + q + r), gapS σ v (e ω) < π / 2) →
      Wv p j0 jh γ γ' (hs (S + q + r) (e ω)) (S + q + r) (e ω) -
        Wv p j0 jh γ γ' (hs (S + q) (e ω)) (S + q) (e ω) =
        ∫ v in (S + q)..(S + q + r), Gs p j0 jh γ γ' (hs v (e ω)) v (e ω) := by
  obtain ⟨τ, hτ, hτT, hqτ, hbefore, hfull⟩ := h.exists_exit hσ q r
  have hτm : Measurable τ := measurable_of_Iic fun t => by
    have h1 := F.le t _ (hτ.measurableSet_le t)
    refine (congrArg (fun A => MeasurableSet A) (Set.ext fun x => ?_)).mp h1
    exact WithTop.coe_le_coe
  have hθm := h.measurable_theta
  let a : Ω → ℝ := fun ω => S + min (q : ℝ) (θ ω)
  let b : Ω → ℝ := fun ω => S + min (τ ω : ℝ) (θ ω)
  have ham : Measurable a := measurable_const.add
    (measurable_const.min (measurable_subtype_coe.comp hθm))
  have hbm : Measurable b := measurable_const.add
    ((measurable_subtype_coe.comp hτm).min (measurable_subtype_coe.comp hθm))
  have hSa : ∀ ω, S ≤ a ω := fun ω => le_time q ω
  have hSb : ∀ ω, S ≤ b ω := fun ω => le_time (τ ω) ω
  have hab : ∀ ω, a ω ≤ b ω := fun ω => time_mono (hqτ ω) ω
  have hbθ : ∀ ω, b ω ≤ S + θ ω := fun ω => add_le_add_right (min_le_right _ _) S
  have hbT : ∀ ω, b ω ≤ S + T := fun ω => h.time_le (τ ω) ω
  have haT : ∀ ω, a ω ≤ S + T := fun ω => h.time_le q ω
  have hlen : ∀ ω, |b ω - a ω| ≤ T := fun ω => by
    rw [abs_of_nonneg (sub_nonneg.2 (hab ω))]; linarith [hSa ω, hbT ω]
  -- the regularised functions
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose f hf hfe using fun n : ℕ => exists_rt (hε n)
  let G : ℕ → (Fin 2 → ℝ) → ℝ := fun n => Fe p j0 jh γ γ' (f n)
  have hG : ∀ n, ContDiff ℝ 3 (G n) := fun n => contDiff_Fe γ γ' c0 ch (hf n)
  have hval : ∀ n v e, G n (Yv p v e) = Wv p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e ∧
      gen p (G n) v e = Gs p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e ∧
      dir p (G n) v e = Ds p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e :=
    fun n v e => Fe_along hk c0 ch γ γ' (hf n) (hfe n) v e
  let D : ℕ → Ω → ℝ := fun n ω => G n (Yv p (b ω) (e ω)) - G n (Yv p (a ω) (e ω)) -
    ∫ v in a ω..b ω, gen p (G n) v (e ω)
  let D0 : Ω → ℝ := fun ω => Wv p j0 jh γ γ' (hs (b ω) (e ω)) (b ω) (e ω) -
    Wv p j0 jh γ γ' (hs (a ω) (e ω)) (a ω) (e ω) -
      ∫ v in a ω..b ω, Gs p j0 jh γ γ' (hs v (e ω)) v (e ω)
  have hYm2 : ∀ n, Measurable fun z : ℝ × PlaneRay => G n (Yv p z.1 z.2) := fun n =>
    measurable_uncurry_of_continuous_of_measurable (u := fun v e => G n (Yv p v e))
      (fun e => (hG n).continuous.comp (continuous_Yv p e))
      fun v => (hG n).continuous.measurable.comp (measurable_Yv p v)
  have hDm : ∀ n, Measurable (D n) := fun n =>
    ((measurable_at h.meas (hYm2 n) hbm).sub (measurable_at h.meas (hYm2 n) ham)).sub
      (measurable_int2 h.meas (g := fun z => gen p (G n) z.1 z.2) (measurable_gen p (hG n))
        (fun y => continuous_gen p (hG n) y) ham hbm hSa haT hSb hbT)
  have hDb : ∀ n, Integrable (fun x => D n x ^ 2) P := fun n => by
    obtain ⟨B, hB, hb⟩ := exists_gen_bound p (hG n)
    refine integrable_bd ((hDm n).pow_const 2) (B := (B + B + B * T) ^ 2) fun ω => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hb _ _).1 (hb _ _).1)) ?_)
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
      fun v _ => (hb v (e ω)).2.1).trans (mul_le_mul_of_nonneg_left (hlen ω) hB)
  have hgood : ∀ᵐ ω ∂P, (∀ᵐ v ∂(volume.restrict (Ioc (a ω) (b ω))), 0 < hs v (e ω)) ∧
      IntegrableOn (fun v => (hs v (e ω))⁻¹) (Ioc (a ω) (b ω)) := by
    filter_upwards [h.ae_inv_hs hp hk] with ω hω
    have hsub : Ioc (a ω) (b ω) ⊆ Ioc S (S + θ ω) := Ioc_subset_Ioc (hSa ω) (hbθ ω)
    exact ⟨ae_restrict_of_ae_restrict_of_subset hsub hω.1, hω.2.mono_set hsub⟩
  have hcG : ∀ (n : ℕ) (e : PlaneRay),
      Continuous fun v => Gs p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e := fun n e => by
    have h1 := continuous_gen p (hG n) e
    have e' : (fun v => gen p (G n) v e) = _ := funext fun v => (hval n v e).2.1
    rwa [e'] at h1
  have hcD : ∀ (n : ℕ) (e : PlaneRay),
      Continuous fun v => Ds p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e := fun n e => by
    have h1 := continuous_dir p (hG n) e
    have e' : (fun v => dir p (G n) v e) = _ := funext fun v => (hval n v e).2.2
    rwa [e'] at h1
  -- the mean squares vanish
  have hL2 : Tendsto (fun n => ∫ ω, D n ω ^ 2 ∂P) atTop (𝓝 0) := by
    have h1 : ∀ n, ∫ ω, D n ω ^ 2 ∂P = ∫ ω, (∫ v in a ω..b ω, dir p (G n) v (e ω) ^ 2) ∂P :=
      fun n => h.ito_l2 (hG n) hτ hτT hqτ
    simp only [h1]
    obtain ⟨C, hC, hb⟩ := exists_Gs_bound hp c0 ch γ γ'
    have key := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun (n : ℕ) (ω : Ω) => ∫ v in a ω..b ω, dir p (G n) v (e ω) ^ 2)
      (f := fun _ => (0 : ℝ)) (fun _ => C ^ 2 * T)
      (fun n => (measurable_int2 h.meas (g := fun z => dir p (G n) z.1 z.2 ^ 2)
        ((measurable_dir p (hG n)).pow_const 2) (fun y => (continuous_dir p (hG n) y).pow 2)
          ham hbm hSa haT hSb hbT).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · simpa using key
    · refine Eventually.of_forall fun ω => ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C ^ 2)
        fun v _ => ?_).trans (mul_le_mul_of_nonneg_left (hlen ω) (sq_nonneg _))
      have hε1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [Real.norm_eq_abs, abs_pow, (hval n v (e ω)).2.2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb _ v (e ω) (hs_le_se (hε n).le v (e ω))
        (se_pos (hε n) v (e ω)) (se_le_two hε1 v (e ω))).2 2
    · filter_upwards [hgood] with ω hω
      have h2 := tendsto_int_Ds hp c0 ch γ γ' (hab ω) le_rfl hω.1
        (fun v hv h0 => hD v (e ω) (hbefore ω v hv) h0) (fun n => hcD n (e ω))
      refine h2.congr fun n => ?_
      exact intervalIntegral.integral_congr fun v _ =>
        (congrArg (fun r : ℝ => r ^ 2) (hval n v (e ω)).2.2).symm
  -- the pathwise limit
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 (D0 ω)) := by
    filter_upwards [hgood] with ω hω
    have h1 := tendsto_Wv (p := p) (j0 := j0) (jh := jh) γ γ' (b ω) (e ω)
    have h2 := tendsto_Wv (p := p) (j0 := j0) (jh := jh) γ γ' (a ω) (e ω)
    have h3 := tendsto_int_Gs hp c0 ch γ γ' (hab ω) le_rfl hω.1 hω.2 (fun n => hcG n (e ω))
    refine ((h1.sub h2).sub h3).congr fun n => ?_
    show _ = G n (Yv p (b ω) (e ω)) - G n (Yv p (a ω) (e ω)) - ∫ v in a ω..b ω, gen p (G n) v (e ω)
    rw [(hval n (b ω) (e ω)).1, (hval n (a ω) (e ω)).1]
    congr 1
    exact intervalIntegral.integral_congr fun v _ => ((hval n v (e ω)).2.1).symm
  filter_upwards [ae_zero_of_l2 hDm hDb hL2 hlim] with ω hx hθ hside
  have hθ' : (q : ℝ) + r ≤ θ ω := by exact_mod_cast hθ
  have ea : a ω = S + q := by
    show S + min (q : ℝ) (θ ω) = _
    rw [min_eq_left (by linarith [r.coe_nonneg])]
  have eb : b ω = S + q + r := by
    show S + min (τ ω : ℝ) (θ ω) = _
    rw [hfull ω hθ hside, NNReal.coe_add, min_eq_left hθ']; ring
  have h1 := hx
  simp only [D0, ea, eb] at h1
  linarith

end Stp

end IGBlueprint.Lib.N22_1Pas
