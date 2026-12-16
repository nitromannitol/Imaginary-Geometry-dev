import IGBlueprint.Lib.StrongSup

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-! # The comparison supermartingale: assembly

`PairData.supermartingale`: under `PairData` and the drift bound `GenBound K₀ K` of `gen_le`,
`t ↦ e^{-K (t ∧ τ)} D(t ∧ τ)` is a supermartingale (answer 021-strong, section 2:
"`e^{-Kt} D` is a nonnegative supermartingale up to exit"). -/

namespace IGBlueprint.Lib.StrongW

open PathAC Semimart

namespace Wts

variable {l r : ℝ} {w : Wts l r}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

namespace PairData

variable {K₀ : ℝ} {τ : Ω → ℝ≥0} {S X M Lx Ly Lz : ℝ≥0 → Ω → ℝ}
  {σ μX ℓx ℓy ℓz h k : ℝ → Ω → ℝ} {m N V T : ℝ}
  (hp : w.PairData K₀ P 𝓕 τ S X M Lx Ly Lz σ μX ℓx ℓy ℓz h k m N V T)
include hp

theorem continuous_nn {Y : ℝ≥0 → Ω → ℝ} {y : ℝ → Ω → ℝ} (hY : ∀ ω, IsPrim (rp Y ω) fun v => y v ω)
    (ω : Ω) : Continuous fun t : ℝ≥0 => Y t ω := by
  have := (hY ω).continuous.comp NNReal.continuous_coe
  refine this.congr fun t => ?_
  simp [Function.comp, rp_coe]

theorem rp_min (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    rp Y ω (min (t : ℝ) (τ ω)) = Y (min t (τ ω)) ω := by
  rw [← NNReal.coe_min, rp_coe]

theorem time_adapted :
    StronglyAdapted 𝓕 fun t ω => ((min t (τ ω) : ℝ≥0) : ℝ) :=
  adapted_stop (Y := fun t _ => (t : ℝ)) (fun _ => stronglyMeasurable_const)
    (fun _ => NNReal.continuous_coe) hp.stop

theorem Gs_int (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun v => Gs σ μX ℓx ℓy ℓz ω v) volume a b := by
  unfold Gs
  exact (((((hp.S_prim ω).int a b).abs.add (hp.μX_int ω a b).abs).add
    ((hp.Lx_prim ω).int a b).abs).add ((hp.Ly_prim ω).int a b).abs).add
    ((hp.Lz_prim ω).int a b).abs

theorem Cq_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ w.Cq K m N := by
  have hα := hα0 w
  have hm0 := Real.rpow_nonneg hp.hm.le (-w.α)
  have hm1 := Real.rpow_nonneg hp.hm.le (-w.α - 1)
  have hm2 := Real.rpow_nonneg hp.hm.le (-w.α - 1 - 1)
  have hN := hp.hN
  have : 0 ≤ 1 + |w.g0| + w.η := by linarith [abs_nonneg w.g0, w.hη]
  unfold Cq; positivity

theorem CQ_nonneg : 0 ≤ w.CQ m N := by
  have hm0 := Real.rpow_nonneg hp.hm.le (-w.α)
  have hm1 := Real.rpow_nonneg hp.hm.le (-w.α - 1)
  have hN := hp.hN
  have : 0 ≤ 1 + |w.g0| + w.η := by linarith [abs_nonneg w.g0, w.hη]
  unfold CQ; positivity

theorem integral_Gs_le (ω : Ω) :
    ∫ v in (0 : ℝ)..τ ω, Gs σ μX ℓx ℓy ℓz ω v ≤ V := hp.var ω

/-- The variation of a density bounded by `C (1 + Gs)` on `[0, τ]`. -/
theorem integral_abs_le {g : ℝ → ℝ} (ω : Ω) (hg : ∀ a b, IntervalIntegrable g volume a b)
    {C : ℝ} (hC : 0 ≤ C)
    (hgb : ∀ v : ℝ, 0 ≤ v → v ≤ (τ ω : ℝ) → |g v| ≤ C * (1 + Gs σ μX ℓx ℓy ℓz ω v))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ v in a..b, |cutAt (τ ω) g v| ≤ C * (T + V) := by
  have hτ0 : (0 : ℝ) ≤ τ ω := (τ ω).2
  refine (integral_abs_cutAt_le hg hτ0 ha hab).trans ?_
  have h1 : ∫ v in (0 : ℝ)..τ ω, |g v| ≤ ∫ v in (0 : ℝ)..τ ω, C * (1 + Gs σ μX ℓx ℓy ℓz ω v) :=
    intervalIntegral.integral_mono_on hτ0 (hg _ _).abs
      (((intervalIntegrable_const).add (hp.Gs_int ω _ _)).const_mul C)
      fun v hv => hgb v hv.1 hv.2
  have h2 : ∫ v in (0 : ℝ)..τ ω, C * (1 + Gs σ μX ℓx ℓy ℓz ω v) =
      C * ((τ ω : ℝ) + ∫ v in (0 : ℝ)..τ ω, Gs σ μX ℓx ℓy ℓz ω v) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const (hp.Gs_int ω _ _), intervalIntegral.integral_const]
    simp
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_left (add_le_add (hp.τ_le ω) (hp.integral_Gs_le ω)) hC
  linarith

/-- **The comparison supermartingale.** -/
theorem supermartingale {K : ℝ} (hK0 : 0 ≤ K) (hK : w.GenBound K₀ K) :
    Supermartingale (fun t ω => Real.exp (-K * ((min t (τ ω) : ℝ≥0) : ℝ)) *
      w.D (S (min t (τ ω)) ω) (X (min t (τ ω)) ω / S (min t (τ ω)) ω) (Lx (min t (τ ω)) ω)
        (Ly (min t (τ ω)) ω) (Lz (min t (τ ω)) ω)) 𝓕 P := by
  -- the paths and their densities
  set Q2f := fun ω => w.Q2 K (rp S ω) (rp Lx ω) (rp Ly ω) with hQ2fd
  set Q1f := fun ω => w.Q1 K (rp S ω) (rp Lx ω) (rp Ly ω) (rp Lz ω) with hQ1fd
  set q2f := fun ω => w.q2 K (rp S ω) (fun v => σ v ω) (rp Lx ω) (rp Ly ω) (fun v => ℓx v ω)
    (fun v => ℓy v ω) with hq2fd
  set q1f := fun ω => w.q1 K (rp S ω) (fun v => σ v ω) (rp Lx ω) (rp Ly ω) (rp Lz ω)
    (fun v => ℓx v ω) (fun v => ℓy v ω) (fun v => ℓz v ω) with hq1fd
  have hQ2p : ∀ ω, IsPrim (Q2f ω) (q2f ω) := fun ω =>
    w.isPrim_Q2 hp.hm (hp.S_prim ω) (hp.rp_S_ge ω) (hp.Lx_prim ω) (hp.Ly_prim ω)
  have hQ1p : ∀ ω, IsPrim (Q1f ω) (q1f ω) := fun ω =>
    w.isPrim_Q1 hp.hm (hp.S_prim ω) (hp.rp_S_ge ω) (hp.Lx_prim ω) (hp.Ly_prim ω) (hp.Lz_prim ω)
  have hτ0 : ∀ ω, (0 : ℝ) ≤ τ ω := fun ω => (τ ω).2
  have hmin0 : ∀ (t : ℝ≥0) ω, (0 : ℝ) ≤ min (t : ℝ) (τ ω) := fun t ω => le_min t.2 (hτ0 ω)
  have hminτ : ∀ (t : ℝ≥0) ω, min (t : ℝ) (τ ω) ≤ τ ω := fun t ω => min_le_right _ _
  -- the stopped processes
  set u : ℝ≥0 → Ω → ℝ := fun t ω => X (min t (τ ω)) ω with hud
  set Mst : ℝ≥0 → Ω → ℝ := fun t ω => M (min t (τ ω)) ω with hMd
  set μ : ℝ → Ω → ℝ := fun v ω => cutAt (τ ω) (fun v => μX v ω) v with hμd
  set Q : ℝ≥0 → Ω → ℝ := fun t ω => Q2f ω (min (t : ℝ) (τ ω)) with hQd
  set q : ℝ → Ω → ℝ := fun v ω => cutAt (τ ω) (q2f ω) v with hqd
  set Q₁ : ℝ≥0 → Ω → ℝ := fun t ω => Q1f ω (min (t : ℝ) (τ ω)) with hQ₁d
  set q₁ : ℝ → Ω → ℝ := fun v ω => cutAt (τ ω) (q1f ω) v with hq₁d
  set KK := N + w.CQ m N with hKKd
  set VV := V + w.Cq K m N * (T + V) with hVVd
  have hCq := hp.Cq_nonneg hK0
  have hCQ := hp.CQ_nonneg
  have hV0 : ∀ ω : Ω, 0 ≤ V := fun ω =>
    le_trans (intervalIntegral.integral_nonneg (hτ0 ω) fun v _ =>
      Gs_nonneg σ μX ℓx ℓy ℓz ω v) (hp.var ω)
  have hVV : ∀ ω : Ω, V ≤ VV := fun ω => by
    have := mul_nonneg hCq (add_nonneg hp.hT (hV0 ω)); rw [hVVd]; linarith
  have hVV' : ∀ ω : Ω, w.Cq K m N * (T + V) ≤ VV := fun ω => by rw [hVVd]; linarith [hV0 ω]
  have hNK : N ≤ KK := by rw [hKKd]; linarith
  have hCK : w.CQ m N ≤ KK := by rw [hKKd]; linarith [hp.hN]
  have hcm : ∀ (t : ℝ≥0) ω, ((min t (τ ω) : ℝ≥0) : ℝ) = min (t : ℝ) (τ ω) := fun t ω =>
    NNReal.coe_min _ _
  have hle : ∀ (t : ℝ≥0) ω, min t (τ ω) ≤ τ ω := fun t ω => min_le_right _ _
  -- measurability of the stopped paths
  have hT := fun t => (hp.time_adapted t).measurable
  have hSm := fun t => (adapted_stop hp.S_ad (hp.continuous_nn hp.S_prim) hp.stop t).measurable
  have hxm := fun t => (adapted_stop hp.Lx_ad (hp.continuous_nn hp.Lx_prim) hp.stop t).measurable
  have hym := fun t => (adapted_stop hp.Ly_ad (hp.continuous_nn hp.Ly_prim) hp.stop t).measurable
  have hzm := fun t => (adapted_stop hp.Lz_ad (hp.continuous_nn hp.Lz_prim) hp.stop t).measurable
  have hQa : StronglyAdapted 𝓕 Q := fun t => by
    have e : Q t = fun ω => Real.exp (-K * ((min t (τ ω) : ℝ≥0) : ℝ)) *
        S (min t (τ ω)) ω ^ (-w.α - 1) *
        (w.f' * Lx (min t (τ ω)) ω + w.g' * Ly (min t (τ ω)) ω) := by
      funext ω
      show w.Q2 K (rp S ω) (rp Lx ω) (rp Ly ω) (min (t : ℝ) (τ ω)) = _
      unfold Q2
      rw [hp.rp_min, hp.rp_min, hp.rp_min, hcm]
    rw [e]
    exact ((Real.measurable_exp.comp ((hT t).const_mul (-K))).mul
      ((hSm t).pow_const _)).mul (((hxm t).const_mul _).add ((hym t).const_mul _))
      |>.stronglyMeasurable
  have hQ₁a : StronglyAdapted 𝓕 Q₁ := fun t => by
    have e : Q₁ t = fun ω => Real.exp (-K * ((min t (τ ω) : ℝ≥0) : ℝ)) *
        S (min t (τ ω)) ω ^ (-w.α) *
        (Lx (min t (τ ω)) ω + w.g0 * Ly (min t (τ ω)) ω + w.η * Lz (min t (τ ω)) ω) := by
      funext ω
      show w.Q1 K (rp S ω) (rp Lx ω) (rp Ly ω) (rp Lz ω) (min (t : ℝ) (τ ω)) = _
      unfold Q1
      rw [hp.rp_min, hp.rp_min, hp.rp_min, hp.rp_min, hcm]
    rw [e]
    exact ((Real.measurable_exp.comp ((hT t).const_mul (-K))).mul
      ((hSm t).pow_const _)).mul (((hxm t).add ((hym t).const_mul _)).add
        ((hzm t).const_mul _)) |>.stronglyMeasurable
  have hcont : ∀ ω, Continuous fun t : ℝ≥0 => min (t : ℝ) (τ ω) := fun ω =>
    NNReal.continuous_coe.min continuous_const
  have hpd : ProdData P 𝓕 u Mst μ Q q KK VV :=
    { K_nn := by rw [hKKd]; linarith [hp.hN]
      mart := hp.mart
      M_bdd := fun t ω => (hp.M_bdd _ _ (hle t ω)).trans hNK
      u_bdd := fun t ω => (hp.X_bdd _ _ (hle t ω)).trans hNK
      Q_bdd := fun t ω => (hp.abs_Q2_le hK0 ω (hmin0 t ω) (hminτ t ω)).trans hCK
      u_adapted := adapted_stop hp.X_ad hp.X_cont hp.stop
      Q_adapted := hQa
      u_cont := fun ω => (hp.X_cont ω).comp (continuous_id.min continuous_const)
      Q_cont := fun ω => (hQ2p ω).continuous.comp (hcont ω)
      μ_int := fun ω => intervalIntegrable_cutAt (hp.μX_int ω) (τ ω)
      μ_var := fun ω a b ha hab => by
        refine (integral_abs_cutAt_le (hp.μX_int ω) (hτ0 ω) ha hab).trans ?_
        refine le_trans ?_ ((hp.integral_Gs_le ω).trans (hVV ω))
        refine intervalIntegral.integral_mono_on (hτ0 ω) (hp.μX_int ω _ _).abs
          (hp.Gs_int ω _ _) fun v _ => ?_
        unfold Gs
        linarith [abs_nonneg (σ v ω), abs_nonneg (ℓx v ω), abs_nonneg (ℓy v ω),
          abs_nonneg (ℓz v ω)]
      q_int := fun ω => intervalIntegrable_cutAt (hQ2p ω).int (τ ω)
      q_var := fun ω a b ha hab =>
        (hp.integral_abs_le ω (hQ2p ω).int hCq (fun v h0 hτ => hp.abs_q2_le hK0 ω h0 hτ) ha
          hab).trans (hVV' ω)
      u_eq := fun p r ω => by
        show X (min r (τ ω)) ω - X (min p (τ ω)) ω =
          (M (min r (τ ω)) ω - M (min p (τ ω)) ω) + ∫ v in (p : ℝ)..r, cutAt (τ ω) _ v
        rw [hp.X_eq, integral_cutAt_eq (hp.μX_int ω), hcm, hcm]
      Q_eq := fun p r ω => by
        show Q2f ω (min (r : ℝ) (τ ω)) - Q2f ω (min (p : ℝ) (τ ω)) =
          ∫ v in (p : ℝ)..r, cutAt (τ ω) (q2f ω) v
        rw [integral_cutAt_eq (hQ2p ω).int]
        exact ((hQ2p ω) _ _).2 }
  have key := hpd.supermartingale_of_drift (Q₁ := Q₁) (q₁ := q₁) hQ₁a
    (fun t ω => (hp.abs_Q1_le hK0 ω (hmin0 t ω) (hminτ t ω)).trans hCK)
    (fun ω => intervalIntegrable_cutAt (hQ1p ω).int (τ ω))
    (fun p r ω => by
      show Q1f ω (min (r : ℝ) (τ ω)) - Q1f ω (min (p : ℝ) (τ ω)) =
        ∫ v in (p : ℝ)..r, cutAt (τ ω) (q1f ω) v
      rw [integral_cutAt_eq (hQ1p ω).int]
      exact ((hQ1p ω) _ _).2)
    (fun ω => by
      filter_upwards [hp.cond ω] with v hv h0
      by_cases hvτ : v < τ ω
      · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hv h0 hvτ
        have hv' : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v h0
        have hmv : min ((v.toNNReal : ℝ≥0) : ℝ) (τ ω) = v := by rw [hv']; exact min_eq_left hvτ.le
        have hmv' : min v.toNNReal (τ ω) = v.toNNReal :=
          min_eq_left (by rw [← NNReal.coe_le_coe, hv']; exact hvτ.le)
        have e : q₁ v ω + ProdData.drift u μ Q q v ω =
            w.q1 K (rp S ω) (fun v => σ v ω) (rp Lx ω) (rp Ly ω) (rp Lz ω) (fun v => ℓx v ω)
              (fun v => ℓy v ω) (fun v => ℓz v ω) v +
            w.Q2 K (rp S ω) (rp Lx ω) (rp Ly ω) v * μX v ω +
            rp X ω v * w.q2 K (rp S ω) (fun v => σ v ω) (rp Lx ω) (rp Ly ω) (fun v => ℓx v ω)
              (fun v => ℓy v ω) v := by
          show cutAt (τ ω) (q1f ω) v + (Q2f ω (min ((v.toNNReal : ℝ≥0) : ℝ) (τ ω)) *
            cutAt (τ ω) (fun v => μX v ω) v + X (min v.toNNReal (τ ω)) ω *
              cutAt (τ ω) (q2f ω) v) = _
          simp only [cutAt, if_pos hvτ, hmv, hmv', rp]
          ring
        rw [e]
        exact w.drift_nonpos hK (rp S ω) (fun v => σ v ω) (rp X ω) (fun v => μX v ω) (rp Lx ω)
          (rp Ly ω) (rp Lz ω) (fun v => ℓx v ω) (fun v => ℓy v ω) (fun v => ℓz v ω) v
          (h v ω) (k v ω) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
      · show cutAt (τ ω) (q1f ω) v + (Q (v.toNNReal) ω * cutAt (τ ω) (fun v => μX v ω) v +
          u v.toNNReal ω * cutAt (τ ω) (q2f ω) v) ≤ 0
        simp only [cutAt, if_neg hvτ]
        simp)
  have heq : (fun t ω => Real.exp (-K * ((min t (τ ω) : ℝ≥0) : ℝ)) *
      w.D (S (min t (τ ω)) ω) (X (min t (τ ω)) ω / S (min t (τ ω)) ω) (Lx (min t (τ ω)) ω)
        (Ly (min t (τ ω)) ω) (Lz (min t (τ ω)) ω)) = fun t ω => Q₁ t ω + u t ω * Q t ω := by
    funext t ω
    have hpos : 0 < rp S ω (min (t : ℝ) (τ ω)) := hp.hm.trans_le (hp.rp_S_ge ω _)
    have := w.Q_eq K (rp S ω) (rp X ω) (rp Lx ω) (rp Ly ω) (rp Lz ω) (min (t : ℝ) (τ ω)) hpos
    simp only [hp.rp_min] at this
    rw [hcm]
    exact this.symm
  rw [heq]
  exact key

end PairData

end Wts

end IGBlueprint.Lib.StrongW
