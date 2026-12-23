import IGBlueprint.Lib.N35_2FinIto

/-!
# Node 47.2, no full fusion: a localized Ito formula with a singular drift

`Y = y + ∫ v + e B` and `L = ∫ w` with progressive densities `v, w`, integrable along every path. The formula for
`exp (-ν L) h(Y)` holds up to the first time at which `Y` leaves `[η, y₀]`, or `|B|` or `∫ (|v| + |w|)` reaches `n`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N47_2Fin

open InteractingSLE IGBlueprint.Lib.N20_2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- The time integral of a process. -/
def Iq (v : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ u in (0 : ℝ)..t, v u.toNNReal ω

/-- A progressive density, integrable along every path. -/
structure Dens (𝓕 : Filtration ℝ≥0 mΩ) (v : ℝ≥0 → Ω → ℝ) : Prop where
  prog : IsStronglyProgressive 𝓕 v
  int : ∀ ω (a b : ℝ), IntervalIntegrable (fun u : ℝ => v u.toNNReal ω) volume a b

variable {v w B : ℝ≥0 → Ω → ℝ} {y e n η y₀ ν : ℝ}

theorem Dens.cont (hv : Dens 𝓕 v) (ω : Ω) : Continuous (Iq v · ω) :=
  LbHit.continuous_prim fun T _ => hv.int ω 0 T

theorem Dens.meas (hv : Dens 𝓕 v) (t : ℝ≥0) : Measurable[𝓕 t] (Iq v t) :=
  InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive hv.prog t

/-- The total variation of the two drifts. -/
def Gq (v w : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := Iq fun t ω => |v t ω| + |w t ω|

theorem Dens.total (hv : Dens 𝓕 v) (hw : Dens 𝓕 w) : Dens 𝓕 fun t ω => |v t ω| + |w t ω| :=
  ⟨fun i => (((hv.prog i).norm.add (hw.prog i).norm)), fun ω a b => (hv.int ω a b).abs.add (hw.int ω a b).abs⟩

/-- The process `Y`. -/
def Yq (y e : ℝ) (v B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := y + Iq v t ω + e * B t ω

/-- The localizing level. -/
def lvl (y e n η y₀ : ℝ) (v w B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (|B t ω| - n) (max (max (η - Yq y e v B t ω) (Yq y e v B t ω - y₀)) (Gq v w t ω - n))

/-- The localizing time. -/
def stq (y e n η y₀ : ℝ) (v w B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (lvl y e n η y₀ v w B) (Ici 0) 0 T ω

/-- The generator of `exp (-ν L) h(Y)` along the path. -/
def gnq (y e ν : ℝ) (h h1 h2 : ℝ → ℝ) (v w B : ℝ≥0 → Ω → ℝ) (u : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(ν * Iq w u.toNNReal ω)) * (h1 (Yq y e v B u.toNNReal ω) * v u.toNNReal ω +
    e ^ 2 / 2 * h2 (Yq y e v B u.toNNReal ω) - ν * w u.toNNReal ω * h (Yq y e v B u.toNNReal ω))

theorem continuous_Yq (hv : Dens 𝓕 v) (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Continuous (Yq y e v B · ω) :=
  (continuous_const.add (hv.cont ω)).add (continuous_const.mul (hBc ω))

theorem continuous_lvl (hv : Dens 𝓕 v) (hw : Dens 𝓕 w) (hBc : ∀ ω, Continuous (B · ω)) (ω : Ω) :
    Continuous (lvl y e n η y₀ v w B · ω) := by
  have hY := continuous_Yq (y := y) (e := e) hv hBc ω
  exact ((hBc ω).abs.sub continuous_const).max (((continuous_const.sub hY).max (hY.sub continuous_const)).max
    (((hv.total hw).cont ω).sub continuous_const))

theorem measurable_lvl (hv : Dens 𝓕 v) (hw : Dens 𝓕 w) (hBm : ∀ t, Measurable[𝓕 t] (B t)) (t : ℝ≥0) :
    Measurable[𝓕 t] (lvl y e n η y₀ v w B t) := by
  have hY : Measurable[𝓕 t] (Yq y e v B t) := (measurable_const.add (hv.meas t)).add (measurable_const.mul (hBm t))
  exact ((continuous_abs.measurable.comp (hBm t)).sub measurable_const).max
    (((measurable_const.sub hY).max (hY.sub measurable_const)).max (((hv.total hw).meas t).sub measurable_const))

omit mΩ in
theorem stq_le (T : ℝ≥0) (ω : Ω) : stq y e n η y₀ v w B T ω ≤ T := hittingBtwn_le _

omit mΩ in
theorem Iq_zero (v : ℝ≥0 → Ω → ℝ) (ω : Ω) : Iq v 0 ω = 0 := by simp [Iq]

/-- Before the localizing time everything is in range. -/
theorem range_stq (hv : Dens 𝓕 v) (hw : Dens 𝓕 w) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0)
    (hy : y ∈ Icc η y₀) (hn : 0 ≤ n) {T t : ℝ≥0} {ω : Ω} (ht : t ≤ stq y e n η y₀ v w B T ω) :
    |B t ω| ≤ n ∧ Yq y e v B t ω ∈ Icc η y₀ ∧ Gq v w t ω ≤ n := by
  have h0 : lvl y e n η y₀ v w B 0 ω ≤ 0 := by
    simp only [lvl, Yq, Gq, Iq_zero, hB0, abs_zero, mul_zero, add_zero, max_le_iff]
    exact ⟨by linarith, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith⟩
  have h1 := ChartIto.le_zero_of_le_hitting (continuous_lvl hv hw hBc ω) h0 ht
  simp only [lvl, max_le_iff] at h1
  exact ⟨by linarith [h1.1], ⟨by linarith [h1.2.1.1], by linarith [h1.2.1.2]⟩, by linarith [h1.2.2]⟩

theorem abs_Iq_le (hv : Dens 𝓕 v) (hw : Dens 𝓕 w) (t : ℝ≥0) (ω : Ω) : |Iq w t ω| ≤ Gq v w t ω := by
  unfold Gq Iq
  refine (intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans ?_
  refine intervalIntegral.integral_mono_on t.coe_nonneg (hw.int ω _ _).abs ((hv.total hw).int ω _ _) fun u _ => ?_
  exact le_add_of_nonneg_left (abs_nonneg _)

/-- The compact set of the localization. -/
def Kq (e n η y₀ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | |p.1.1| ≤ |η| + |y₀| + |e| * n ∧ |p.1.2| ≤ n ∧ |p.2| ≤ n ∧ p.1.1 + e * p.2 ∈ Icc η y₀}

theorem isCompact_Kq (e n η y₀ : ℝ) : IsCompact (Kq e n η y₀) := by
  have hcl : IsClosed (Kq e n η y₀) := by
    have c1 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.1.1| ≤ |η| + |y₀| + |e| * n} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.1.2| ≤ n} := isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.2| ≤ n} := isClosed_le (by fun_prop) (by fun_prop)
    have c4 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Icc η y₀} := isClosed_Icc.preimage (by fun_prop)
    exact c1.inter (c2.inter (c3.inter c4))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : (ℝ × ℝ) × ℝ)) (r := |η| + |y₀| + |e| * n + n)).subset fun p hp => ?_
  obtain ⟨h1, h2, h3, -⟩ := hp
  have a1 := abs_nonneg p.1.1
  have a3 := abs_nonneg p.2
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩ <;> rw [Real.norm_eq_abs] <;> linarith

/-- **The localized martingale**, in the mean. -/
theorem ito_mean [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) (hv : Dens 𝓕 v) (hw : Dens 𝓕 w)
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (hy : y ∈ Icc η y₀) (hη : 0 < η) (hn : 0 ≤ n)
    {h h1 h2 : ℝ → ℝ} (hC : ContDiffOn ℝ 3 h (Ioi 0)) (hd1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt h (h1 y) y)
    (hd2 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt h1 (h2 y) y) (T : ℝ≥0) :
    Integrable (fun ω => Real.exp (-(ν * Iq w (stq y e n η y₀ v w B T ω) ω)) *
      h (Yq y e v B (stq y e n η y₀ v w B T ω) ω) -
      ∫ u in (0 : ℝ)..(stq y e n η y₀ v w B T ω), gnq y e ν h h1 h2 v w B u ω) P ∧
    ∫ ω, (Real.exp (-(ν * Iq w (stq y e n η y₀ v w B T ω) ω)) * h (Yq y e v B (stq y e n η y₀ v w B T ω) ω) -
      ∫ u in (0 : ℝ)..(stq y e n η y₀ v w B T ω), gnq y e ν h h1 h2 v w B u ω) ∂P = h y := by
  set σ := stq y e n η y₀ v w B T with hσdef
  have hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0) :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed
      (measurable_lvl hv hw hB.2.1) (continuous_lvl hv hw hBc) (isClosed_Ici (a := (0 : ℝ))) T
  let Λ : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => (y + Iq v t ω, Iq w t ω)
  let lam : ℝ → Ω → ℝ × ℝ := fun u ω => (v u.toNNReal ω, w u.toNNReal ω)
  have hlam : ∀ ω (T' : ℝ), IntervalIntegrable (lam · ω) volume 0 T' := fun ω T' =>
    ⟨(hv.int ω 0 T').1.prodMk (hw.int ω 0 T').1, (hv.int ω 0 T').2.prodMk (hw.int ω 0 T').2⟩
  have hU : IsOpen {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Ioi (0 : ℝ)} := isOpen_Ioi.preimage (by fun_prop)
  have hKU : Kq e n η y₀ ⊆ {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Ioi (0 : ℝ)} := fun p hp => hη.trans_le hp.2.2.2.1
  have hrg : ∀ ω (t : ℝ≥0), t ≤ σ ω → |B t ω| ≤ n ∧ Yq y e v B t ω ∈ Icc η y₀ ∧ Gq v w t ω ≤ n :=
    fun ω t ht => range_stq hv hw hBc hB0 hy hn ht
  have hM := Ito.martingale_itoLocalized (E := ℝ × ℝ) hB hBc hU (contDiffOn_ΦA (ν := ν) (e := e) hC)
    (isCompact_Kq e n η y₀) hKU hσ (Λ := Λ) (lam := lam) (Kb := n)
    (fun t => ChartIto.measurable_stopped (fun t => (measurable_const.add (hv.meas t)).prodMk (hw.meas t))
      (fun ω => (continuous_const.add (hv.cont ω)).prodMk (hw.cont ω)) hσ t)
    (fun ω => hlam ω _) (fun ω t _ => ?_) (fun ω => ?_) (fun ω t ht => ?_)
  rotate_left
  · have : ∫ u in (0 : ℝ)..t, lam u ω = (Iq v t ω, Iq w t ω) := by
      simp only [lam, Iq, intervalIntegral.integral_of_le t.coe_nonneg]
      exact integral_pair (hv.int ω 0 t).1 (hw.int ω 0 t).1
    rw [this]
    simp [Λ, Iq_zero]
  · refine le_trans ?_ (hrg ω _ le_rfl).2.2
    refine intervalIntegral.integral_mono_on (σ ω).coe_nonneg (hlam ω (σ ω)).norm ((hv.total hw).int ω _ _)
      fun u _ => ?_
    show ‖(v u.toNNReal ω, w u.toNNReal ω)‖ ≤ |v u.toNNReal ω| + |w u.toNNReal ω|
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  · obtain ⟨g1, g2, g3⟩ := hrg ω t ht
    refine ⟨?_, (abs_Iq_le hv hw t ω).trans g3, g1, g2⟩
    have e1 : y + Iq v t ω = Yq y e v B t ω - e * B t ω := by unfold Yq; ring
    show |y + Iq v t ω| ≤ _
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact abs_le.2 ⟨by linarith [neg_abs_le η, abs_nonneg y₀, g2.1], by linarith [le_abs_self y₀, abs_nonneg η, g2.2]⟩
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left g1 (abs_nonneg e)
  have hmin : ∀ ω, min T (σ ω) = σ ω := fun ω => min_eq_right (stq_le T ω)
  have hval : ∀ ω, ΦA ν e h (Λ (min T (σ ω)) ω, B (min T (σ ω)) ω) -
      ∫ u in (0 : ℝ)..(min T (σ ω) : ℝ≥0), Ito.itoGen (ΦA ν e h) (Λ u.toNNReal ω, B u.toNNReal ω)
        (lam u ω) = Real.exp (-(ν * Iq w (σ ω) ω)) * h (Yq y e v B (σ ω) ω) -
          ∫ u in (0 : ℝ)..(σ ω), gnq y e ν h h1 h2 v w B u ω := by
    intro ω
    rw [hmin]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (σ ω).coe_nonneg] at hu
    have g := (hrg ω u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)).2.1
    have hp : (y + Iq v u.toNNReal ω) + e * B u.toNNReal ω ∈ Ioi (0 : ℝ) := hη.trans_le g.1
    show Ito.itoGen (ΦA ν e h) ((y + Iq v u.toNNReal ω, Iq w u.toNNReal ω), B u.toNNReal ω)
      (v u.toNNReal ω, w u.toNNReal ω) = _
    rw [itoGen_ΦA isOpen_Ioi hC hd1 hd2 hp]
    rfl
  have h0 : ∀ ω, ΦA ν e h (Λ (min 0 (σ ω)) ω, B (min 0 (σ ω)) ω) -
      ∫ u in (0 : ℝ)..(min 0 (σ ω) : ℝ≥0), Ito.itoGen (ΦA ν e h) (Λ u.toNNReal ω, B u.toNNReal ω)
        (lam u ω) = h y := by
    intro ω
    rw [min_eq_left (zero_le : 0 ≤ σ ω)]
    simp [ΦA, Λ, Iq_zero, hB0]
  have hint := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at hint
  have hi := hM.integrable T
  simp only [hval] at hint hi
  simp only [h0] at hint
  refine ⟨hi, hint.symm.trans ?_⟩
  rw [integral_const, probReal_univ, one_smul]

/-- The generator is integrable up to the localizing time. -/
theorem gnq_int (hv : Dens 𝓕 v) (hw : Dens 𝓕 w) (hBc : ∀ ω, Continuous (B · ω)) (hη : 0 < η)
    {h h1 h2 : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0)) (hc1 : ContinuousOn h1 (Ioi 0)) (hc2 : ContinuousOn h2 (Ioi 0))
    {t : ℝ≥0} {ω : Ω} (hY : ∀ u ≤ t, η ≤ Yq y e v B u ω) :
    IntervalIntegrable (fun u => gnq y e ν h h1 h2 v w B u ω) volume 0 t := by
  have hYc : ContinuousOn (fun u : ℝ => Yq y e v B u.toNNReal ω) (uIcc 0 (t : ℝ)) :=
    ((continuous_Yq hv hBc ω).comp continuous_real_toNNReal).continuousOn
  have hm : MapsTo (fun u : ℝ => Yq y e v B u.toNNReal ω) (uIcc 0 (t : ℝ)) (Ioi 0) := fun u hu => by
    rw [uIcc_of_le t.coe_nonneg] at hu
    exact hη.trans_le (hY _ (Real.toNNReal_le_iff_le_coe.2 hu.2))
  have hLc : ContinuousOn (fun u : ℝ => Real.exp (-(ν * Iq w u.toNNReal ω))) (uIcc 0 (t : ℝ)) :=
    (Real.continuous_exp.comp (continuous_const.mul ((hw.cont ω).comp continuous_real_toNNReal)).neg).continuousOn
  unfold gnq
  refine IntervalIntegrable.continuousOn_mul ?_ hLc
  refine (((hv.int ω 0 t).continuousOn_mul (hc1.comp hYc hm)).add
    ((continuousOn_const.mul (hc2.comp hYc hm)).intervalIntegrable)).sub ?_
  exact ((hw.int ω 0 t).const_mul ν).mul_continuousOn (hc.comp hYc hm)

end IGBlueprint.Lib.N47_2Fin
