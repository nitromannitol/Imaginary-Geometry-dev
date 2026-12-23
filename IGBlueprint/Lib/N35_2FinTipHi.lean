import IGBlueprint.Lib.N35_2FinDriftProc
import IGBlueprint.Lib.N35_2FinFuse

/-!
# Node 35.2: a compact tail of the tip at and above the collision threshold

For total weight at least `q/2 - 2`, start the last gap at `π` with the other gaps very close to
it. A change of measure of bounded energy turns the driver into the one-force driver of the total
weight on an event of large probability, and the one-force path has a compact tail of its tip with
probability bounded below. Hence so does the original path (`tip_at_pi`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Girsanov N20_1Z
  InteractingSLE.Sec2.Assembly
open QuantumZipper.RS (CPath toCPath)

variable {a b : CircleWord} {ε q μ : ℝ}

theorem tipBoundEvent_of_tipSmall {r : Radial} (hr : Good a ε q μ r) {c : ℝ} (hc : c < 1)
    (h : TipSmall c r) : r ∈ N20_1.tipBoundEvent c := by
  have h0 : TipSmall c (r.rest ((0 : ℕ) : ℝ≥0)) := by
    have e : (r.rest ((0 : ℕ) : ℝ≥0)).W = r.W := by funext t; simp [Radial.rest]
    unfold TipSmall at h ⊢
    rwa [e]
  have h1 := mem_Ev_of_rest hr.contW hr.valid hr.life hc 0 h0
  obtain ⟨N, hN⟩ := norm_tip_le_of_mem_Ev hr.contW hr.valid hr.life h1
  refine N20_1.tipBoundEvent_of_eventually hr.contW
    (fun t => hr.valid.2 t (by rw [hr.life]; exact ENNReal.coe_lt_top)) ?_
  filter_upwards [eventually_ge_atTop (N : ℝ≥0)] with t ht
  simpa using hN t ht

/-- A lower bound of the probability before a change of measure. -/
theorem prob_ge_of_weight {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z P) (hZ2 : Integrable (fun ω => Z ω ^ 2) P)
    {K : ℝ} (hK : 0 < K) (hZK : ∫ ω, Z ω ^ 2 ∂P ≤ K) {A : Set Ω} (hA : MeasurableSet A) {x : ℝ}
    (hx : 0 < x) (h : ENNReal.ofReal x ≤ weight P Z A) : ENNReal.ofReal (x ^ 2 / K) ≤ P A := by
  have e1 : weight P Z A = ENNReal.ofReal (∫ ω in A, Z ω ∂P) := by
    unfold weight
    rw [withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal hZi.integrableOn (ae_of_all _ hZ0)]
  rw [e1, ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hA fun ω _ => hZ0 ω)] at h
  set s := x / K with hs
  have hs0 : 0 < s := div_pos hx hK
  have h2 : ∫ ω in A, Z ω ∂P ≤ ∫ ω in A, (s / 2 * Z ω ^ 2 + 1 / (2 * s)) ∂P := by
    refine setIntegral_mono hZi.integrableOn
      ((hZ2.const_mul _).add (integrable_const _)).integrableOn fun ω => ?_
    have h3 : s / 2 * Z ω ^ 2 + 1 / (2 * s) - Z ω = (s * Z ω - 1) ^ 2 / (2 * s) := by
      field_simp; ring
    have h4 : 0 ≤ (s * Z ω - 1) ^ 2 / (2 * s) := by positivity
    show Z ω ≤ s / 2 * Z ω ^ 2 + 1 / (2 * s)
    linarith
  rw [integral_add (hZ2.const_mul _).integrableOn (integrable_const _), integral_const_mul,
    setIntegral_const, smul_eq_mul] at h2
  have h5 : ∫ ω in A, Z ω ^ 2 ∂P ≤ K :=
    (setIntegral_le_integral hZ2 (ae_of_all _ fun ω => sq_nonneg _)).trans hZK
  have h6 : s / 2 * ∫ ω in A, Z ω ^ 2 ∂P ≤ x / 2 := by
    calc s / 2 * ∫ ω in A, Z ω ^ 2 ∂P ≤ s / 2 * K := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = x / 2 := by rw [hs]; field_simp
  have h7 : x / 2 ≤ P.real A * (1 / (2 * s)) := by linarith
  have h8 : x ^ 2 / K ≤ P.real A := by
    have e : P.real A * (1 / (2 * s)) = P.real A * K / (2 * x) := by rw [hs]; field_simp
    rw [e, le_div_iff₀ (by positivity)] at h7
    rw [div_le_iff₀ hK]; nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
  exact ENNReal.ofReal_le_ofReal h8

/-- The driver read from the last gap. -/
theorem W_of_solves (hb : Cls a ε b) {r : Radial} {B : Angle} (hs : r.solves q μ b B)
    (hl : r.life = ⊤) (m : a.Idx) (t : ℝ≥0) :
    r.W t = b.w + b.gap (hb.sib.lab m) + cotInt (r.gap a m) t - r.gap a m t := by
  have h1 := ((hs.2 t (by rw [hl]; exact le_top)).2.2.1 (hb.sib.lab m)).2
  rw [hb.sib.gap_eq, hb.sib.lab_val] at h1
  have h2 : r.gap a m t = r.V m.val t + a.offset m - r.W t := rfl
  have h3 : b.gap (hb.sib.lab m) = b.v (hb.sib.lab m) + b.offset (hb.sib.lab m) - b.w := rfl
  rw [hb.sib.lab_offset] at h3
  rw [h2, h3, h1]
  have h4 : r.gap a m t = b.v (hb.sib.lab m) + cotInt (r.gap a m) t + a.offset m - r.W t := by
    rw [h2, h1]
  ring

/-- **A compact tail with probability bounded below**, from the level `π`. -/
theorem tip_at_pi (hq : 0 < q) (hε : 0 < ε) (hc : -2 < a.total) (hcr : q / 2 - 2 ≤ a.total)
    {m i₀ : a.Idx} (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ p : ℝ≥0∞, 0 < p ∧ ∀ b (hb : Cls a ε b),
      b.gap (hb.sib.lab m) = π → b.gap (hb.sib.lab m) - b.gap (hb.sib.lab i₀) ≤ δ →
      p ≤ radial q μ b (N20_1.tipBoundEvent c) := by
  have hπ : π ∈ Icc (0 : ℝ) (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨c, hc0, hc1, p₀, hp₀, M, hM, hMs, hMp⟩ := N20_1.uniform_tipBound (μ := μ) hq hc
  have hp₀1 : p₀ ≤ 1 := by
    have := N20_1G.prob (q := q) (μ := μ) (w := 0) hc hπ
    exact (hMp 0 π hπ).trans prob_le_one
  have hp₀t : p₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp₀1
  obtain ⟨δ, hδ, S, hS, hSg, hSm⟩ := collar_uniform μ hq hc hcr (E := 1 / 24) (by norm_num)
    (η := p₀ / 2) (ENNReal.half_pos hp₀.ne')
  set x := (p₀ / 2).toReal with hxdef
  have hx : 0 < x := ENNReal.toReal_pos (ENNReal.half_pos hp₀.ne').ne' (ENNReal.div_ne_top hp₀t (by simp))
  have hxe : ENNReal.ofReal x = p₀ / 2 := ENNReal.ofReal_toReal (ENNReal.div_ne_top hp₀t (by simp))
  set K := Real.exp (4 * (Rw a ^ 2 / q))
  refine ⟨c, hc0, hc1, δ ^ 2, by positivity, ENNReal.ofReal (x ^ 2 / K),
    ENNReal.ofReal_pos.2 (div_pos (by positivity) (Real.exp_pos _)), fun b hb hbm hbd => ?_⟩
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
    N21_1Pair.exists_radialCode_experiment (μ := μ) hq hb.ord (hb.not_killed hε)
  set N := N21_1Pair.codeNoise
  have hTm := N20_1.measurableSet_tipBoundEvent c
  have hgood := ae_good (μ := μ) hq hε hb
  rw [← hL] at hgood
  have hgood := ae_of_ae_map hX.2.1.aemeasurable hgood
  rw [← hL, Measure.map_apply hX.2.1 hTm]
  have hN0 : ∀ ω, N 0 ω = 0 := N21_1Pair.codeNoise_zero
  have hrun : ∀ᵐ ω ∂P, Run a q μ (X ω) (N · ω) := by
    filter_upwards [hX.2.2.2.2] with ω hω
    exact run_of_solves hb.sib hω (life_eq_top hε hb hω (hN0 ω)) (hN0 ω)
  -- the change of measure
  set θ := thh a q m i₀ X with hθdef
  have hθ : IsStronglyProgressive F θ := prog_thh hX.2.2.2.1 hXc
  have hθb : ∀ t ω, |θ t ω| ≤ bdq a q 0 := fun t ω => (abs_thh_le t ω).trans (by
    unfold bdq
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (div_nonneg (Rw_nonneg a) (Real.sqrt_nonneg _))
    have := t.coe_nonneg
    linarith)
  obtain ⟨Z, hZm, hZ0, hZi, hZ1, hZ2, hZ2b, -, hQB⟩ := N6_1.girsanov_energy (b := 4 * (Rw a ^ 2 / q))
    hX.2.2.1 (ae_of_all _ N21_1Pair.continuous_codeNoise) hθ (riemann_thh hXc hrun)
    (fun ω t => N6_1.intervalIntegrable_of_bdd ((measurable_time_of_progressive hθ ω).pow_const 2)
      (C := bdq a q 0 ^ 2) (fun u => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hθb _ ω) 2) _ _)
    (energy_le hq hθ)
  set Q := weight P Z
  set Bh := girsanovProcess N θ
  have hQp : IsProbabilityMeasure Q :=
    hQB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hBm : ∀ t, Measurable (Bh t) := fun t => (hQB.2.1 t).mono (F.le t) le_rfl
  have hBc : ∀ ω, Continuous (Bh · ω) := fun ω =>
    (N21_1Pair.continuous_codeNoise ω).add (continuous_drift hθ hθb ω)
  have hB0 : ∀ ω, Bh 0 ω = 0 := fun ω => by
    show N 0 ω + drift θ 0 ω = 0
    rw [hN0 ω]; simp [drift]
  refine prob_ge_of_weight hZ0 hZi hZ2 (Real.exp_pos _) hZ2b (hX.2.1 hTm) hx ?_
  rw [hxe]
  -- the one-force path of the new noise
  let R := OneLaw.radProc q a.total μ b.w π Bh
  have hRm : Measurable R := OneLaw.measurable_radProc hBm hBc hc
  have hRl : Q.map R = OneRadial q a.total μ b.w π :=
    (OneUnique.radial_eq_map hc hπ hQB.1 hBm hBc hB0).symm
  have h1 : p₀ ≤ Q (R ⁻¹' M) := by
    rw [← Measure.map_apply hRm hM, hRl]; exact hMp _ _ hπ
  have h2 : Q {ω | toCPath Bh hBc ω ∉ S} ≤ p₀ / 2 := hSm hQB.1 hBm hBc
  have hsub : (R ⁻¹' M : Set PCode) ≤ᵐ[Q]
      ((X ⁻¹' N20_1.tipBoundEvent c) ∪ {ω | toCPath Bh hBc ω ∉ S} : Set PCode) := by
    filter_upwards [hQP.ae_le hX.2.2.2.2, hQP.ae_le hrun, hQP.ae_le hgood,
      OneLaw.ae_fin_eq (q := q) (μ := μ) hQB.1 hBm hBc hc hπ] with ω hs hr hg hfin hRM
    by_contra hcon
    have hcon' := not_or.1 hcon
    have hfS : toCPath Bh hBc ω ∈ S := not_not.1 hcon'.2
    apply hcon'.1
    -- the gap path of the new noise
    have hcan : ∀ t, RadTransfer.canonBM0 t (toCPath Bh hBc ω) = Bh t ω := fun t => by
      show Bh t ω - Bh 0 ω = Bh t ω
      rw [hB0 ω, sub_zero]
    have hYeq := gapPath_congr (q := q) (ρ := a.total) (μ := μ) (x := π) hcan
    obtain ⟨hY1, hY2⟩ := hSg _ hfS
    rw [hYeq] at hY1 hY2
    simp only [hcan] at hY1
    have hS0 : (X ω).gap a m 0 = π := by rw [gap_zero_of_solves hb.sib hs (hN0 ω), hbm]
    have hD0 : (X ω).gap a m 0 - (X ω).gap a i₀ 0 ≤ δ ^ 2 := by
      rw [gap_zero_of_solves hb.sib hs (hN0 ω), gap_zero_of_solves hb.sib hs (hN0 ω)]; exact hbd
    have hne := no_exit (i₀ := i₀) hq hc hr hm hS0 hY1 (hB0 ω) hδ hY2 hD0 fun T hT t ht => by
      show N t ω + drift θ t ω = _
      rw [hθdef, drift_thh_eq hr hm hi hT ht]; ring
    have hgap : (X ω).gap a m = OneLaw.gapPath q a.total μ π Bh ω := funext fun t => (hne t).2
    have hRb : R ω = OneRad.build b.w π (OneLaw.gapPath q a.total μ π Bh ω) := by
      show OneLaw.radProc _ _ _ _ _ _ _ = _
      unfold OneLaw.radProc; rw [if_pos hfin.1]
    have hW : (X ω).W = (R ω).W := by
      funext t
      rw [W_of_solves hb hs hg.1.life m t, hbm, hgap, hRb]; rfl
    have hsm : TipSmall c (R ω) := hMs _ hRM (hW ▸ hg.1.contW)
    refine tipBoundEvent_of_tipSmall hg.1 hc1 ?_
    unfold TipSmall at hsm ⊢
    rwa [hW]
  have h3 := (h1.trans (measure_mono_ae hsub)).trans (measure_union_le _ _)
  have h4 : p₀ ≤ Q (X ⁻¹' N20_1.tipBoundEvent c) + p₀ / 2 := h3.trans (add_le_add_right h2 _)
  have h5 : p₀ / 2 + p₀ / 2 ≤ Q (X ⁻¹' N20_1.tipBoundEvent c) + p₀ / 2 := by
    rwa [ENNReal.add_halves]
  exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hp₀t (by simp))).1 h5

end IGBlueprint.Lib.N35_2Fin
