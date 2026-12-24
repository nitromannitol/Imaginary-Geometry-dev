import IGBlueprint.Lib.N78_MthPla
import IGBlueprint.Lib.N78_MthStg
import IGBlueprint.Lib.N78_MthSup
import IGBlueprint.Lib.N39_2FinAkl
import IGBlueprint.Lib.RadTransfer

/-!
# Node 78.1, thin seed lines

`radOne : RadOneStep`: the one-point estimate for the radial ray of weight `2 - q`, `q ∈ (0, 4)`, from `Dat.bound`. Then `seedThin : SeedThinStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mth

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N39_2Fin (Drop drop_rotate flow_state int_unique hit_mem exists_start measure_eventually_le)
open IGBlueprint.Lib.ExtAlbertsKozdronLawler
open IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.RadTransfer

/-- The good paths of the construction. -/
theorem gd_of_goodGap {q x : ℝ} {b G : Angle} (h : GoodGap q (2 - q) 0 x b G) (t : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => Real.cot (G r.toNNReal / 2)) volume 0 t ∧ (∀ᵐ r : ℝ, 0 < r → Real.sin (G r.toNNReal / 2) ≠ 0) := by
  refine ⟨GapContraction.intervalIntegrable_cot h.1 (h.2.2.1 t), ?_⟩
  have h1 : ∀ n : ℕ, ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) ((n : ℝ≥0) : ℝ) → G r.toNNReal ∈ Ioo 0 (2 * π) := fun n =>
    (ae_restrict_iff' measurableSet_Icc).1 (h.2.2.1 (n : ℝ≥0)).1
  filter_upwards [ae_all_iff.2 h1] with r hr h0
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have h2 := hr n ⟨h0.le, by simpa using hn⟩
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.1]) (by linarith [h2.2])).ne'

/-- **From the tamed state to the drop.** -/
theorem drop_bound' {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B W V : ℝ≥0 → Ω → ℝ} {κ x₀ ε α C : ℝ} (κ0 : 0 < κ) (κ4 : κ < 4)
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (hWm : ∀ t, Measurable[𝓕 t] (W t))
    (hVm : ∀ t, Measurable[𝓕 t] (V t)) (hWc : ∀ ω, Continuous (W · ω)) (hVc : ∀ ω, Continuous (V · ω)) (hW0 : ∀ ω, W 0 ω = 0)
    (hG : ∀ᵐ ω ∂P, Gd κ x₀ B W V ω) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα0 : 0 < α)
    (hα : ∀ z ∈ Oz, z.2.2.1 ≤ 2 → Real.sin ((z.1 - z.2.1) / 2) ≠ 0 → gen (Gk κ α) (nz κ) z (dz κ z (Real.cot ((z.1 - z.2.1) / 2))) ≤ 0)
    {w : ℂ} (hw : 4 / 29 < ‖w‖) (hw1 : ‖w‖ < 1) (hC : ∀ u : St, w = Complex.exp (2 * Complex.I * (u.1 + u.2.1 * Complex.I)) → u.2.1 ≤ 1 → Gk κ α (zs x₀ u) ≤ C) :
    P {ω | Drop w ε (W · ω)} ≤ ENNReal.ofReal (C * ε ^ α) := by
  obtain ⟨u, hu, u0, u1, uL, ut⟩ := exists_start hw hw1
  let η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη : ∀ n, 0 < η n := fun n => Nat.one_div_pos_of_nat
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let δ : ℕ → ℝ := fun n => Real.cosh (2 * η n) - 1
  have hδ : ∀ n, 0 < δ n := fun n => sub_pos.2 (Real.one_lt_cosh.2 (by have := hη n; positivity))
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.cosh (2 * x) - 1) (𝓝 0) (𝓝 (Real.cosh (2 * 0) - 1)) := by
      have : Continuous fun x : ℝ => Real.cosh (2 * x) - 1 := (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const
      exact this.tendsto 0
    have h2 := h1.comp hη0
    rw [mul_zero, Real.cosh_zero, sub_self] at h2
    exact h2
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hex : ∀ (n : ℕ) (ω : Ω), ∃ X : ℝ → St, ContinuousOn X (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t →
      X t = u + (∫ s in (0 : ℝ)..t, drift (δ n) (X s)) + (W t.toNNReal ω / Real.sqrt 2) • noise := fun n ω => by
    obtain ⟨⟨K, hK⟩, M, hM⟩ := drift_admissible (hδ n)
    exact exists_pathSol hK hM ((((hWc ω).div_const _).comp continuous_real_toNNReal).smul continuous_const) u
  choose X hXc hX using hex
  let U : ℕ → ℝ≥0 → Ω → St := fun n t ω => X n ω t
  have hU : ∀ n ω (t : ℝ≥0), U n t ω = u + (∫ r in (0 : ℝ)..t, drift (δ n) (U n r.toNNReal ω)) + (W t ω / Real.sqrt 2) • noise := by
    intro n ω t
    have h1 := hX n ω t t.coe_nonneg
    rw [Real.toNNReal_coe] at h1
    refine h1.trans ?_
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [U, Real.coe_toNNReal _ hr.1]
  obtain ⟨n₀, hn₀⟩ := (hη0.eventually (gt_mem_nhds u0)).exists_forall_of_atTop
  have hD : ∀ n, n₀ ≤ n → Dat κ x₀ (δ n) (η n) ε P 𝓕 B W V u (U n) := fun n hn =>
    ⟨κ0, κ4, hB, hBc, hB0, hWm, hVm, hWc, hVc, hW0, hδ n, hη n, le_rfl, hε, hε1, (hn₀ n hn).le, u1, uL, hU n⟩
  have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
  refine measure_eventually_le (n₀ := n₀) (E := fun n => {ω | (U n (S0 (η n) ε (U n) n ω) ω).2.2.1 ≤ Real.log ε})
    (fun n hn => ((hD n hn).bound hα0 hα n hG).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hC u hu u1) hεα.le))) ?_
  rintro ω ⟨t, htd, hdrop⟩
  obtain ⟨m, hm, Y, hYc, hYeq, hYin, hrad⟩ := flow_state (hWc ω) (β := fun t => W t ω / Real.sqrt 2) (fun t => by field_simp) hu u1 uL ut htd
  -- the height is bounded below on `[0, t]`
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 t.coe_nonneg) (hYc.snd.fst.continuousOn (s := Icc (0 : ℝ) t))
  have hm' : 0 < (Y s₀).2.1 := (hYin s₀ hs₀).2
  obtain ⟨n₁, hn₁⟩ := (hδ0.eventually (gt_mem_nhds hm)).exists_forall_of_atTop
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge t
  obtain ⟨n₃, hn₃⟩ := (hη0.eventually (gt_mem_nhds hm')).exists_forall_of_atTop
  refine ⟨max n₀ (max n₁ (max n₂ n₃)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h0, h1, h2, h3⟩ := hn
  have H := hD n h0
  have htn : t ≤ n := hn₂.trans (by exact_mod_cast h2)
  have hUV : ∀ s : ℝ≥0, s ≤ t → U n s ω = Y s := by
    intro s hs
    obtain ⟨⟨K, hK⟩, -⟩ := drift_admissible (hδ n)
    have h4 := int_unique hK (x := u) (n := fun s : ℝ => (W s.toNNReal ω / Real.sqrt 2) • noise) (T := t)
      (U := fun s : ℝ => U n s.toNNReal ω) (V := Y) ((H.Uc ω).comp continuous_real_toNNReal) hYc
      (fun r hr => by
        have h2 := hU n ω r.toNNReal
        rwa [Real.coe_toNNReal _ hr.1] at h2) (hYeq (δ n) (hδ n) (hn₁ n h1).le)
    have h5 := h4 ⟨s.coe_nonneg, (by exact_mod_cast hs : (s : ℝ) ≤ t)⟩
    simpa only [Real.toNNReal_coe] using h5
  have hLt : (Y t).2.2.1 ≤ Real.log ε := by
    rw [hrad] at hdrop
    have h4 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    exact (Real.le_log_iff_exp_le hε).2 (le_of_mul_le_mul_right hdrop h4)
  have hmem : U n t ω ∈ Cc (η n) ε := Or.inr (by
    show (U n t ω).2.2.1 ≤ Real.log ε
    rw [hUV t le_rfl]; exact hLt)
  obtain ⟨h4, h5⟩ := hit_mem (H.Uc ω) (isClosed_Cc (η n) ε) htn hmem
  show (U n (hittingBtwn (U n) (Cc (η n) ε) 0 n ω) ω).2.2.1 ≤ Real.log ε
  set τ := hittingBtwn (U n) (Cc (η n) ε) 0 n ω
  rw [hUV τ h4] at h5 ⊢
  rcases h5 with h5 | h5
  · have h6 : (Y s₀).2.1 ≤ (Y τ).2.1 := hmin ⟨τ.coe_nonneg, by exact_mod_cast h4⟩
    exact absurd (h6.trans h5) (not_le.2 (hn₃ n h3))
  · exact h5

/-- An arbitrary event of the radial path is at most as likely as its preimage in the construction. -/
theorem radial_le {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {P : Measure QuantumZipper.RS.CPath} [IsProbabilityMeasure P]
    (hB : IsBrownianReal canonBM0 P) (hP0 : ∀ᵐ f ∂P, f.1 0 = 0) (A : Set Radial) :
    radial q μ (CircleWord.one w (w + x) ρ) A ≤ P {f | radProc q ρ μ w x canonBM0 f ∈ A} := by
  set X := radProc q ρ μ w x canonBM0
  have hX : Measurable X := measurable_radProc measurable_canonBM0 continuous_canonBM0 hρ
  obtain ⟨M, hAM, hMm, hM⟩ := exists_measurable_superset P {f | X f ∈ A}
  have hread : ∀ᵐ f ∂P, readB q ρ μ w x (X f) = f := by
    filter_upwards [ae_fin_eq (q := q) (μ := μ) hB measurable_canonBM0 continuous_canonBM0 hρ hx, hP0] with f ⟨hfin, heq⟩ hf0
    exact readB_radProc hq hρ hfin heq hf0
  have h1 : ∀ᵐ r ∂radial q μ (CircleWord.one w (w + x) ρ), r ∈ A → readB q ρ μ w x r ∈ M :=
    ae_radial_of_ae hq hρ hx hB hP0 (hread.mono fun f hf hA => by
      show readB q ρ μ w x (X f) ∈ M
      rw [hf]; exact hAM hA)
  calc radial q μ (CircleWord.one w (w + x) ρ) A ≤ radial q μ (CircleWord.one w (w + x) ρ) (readB q ρ μ w x ⁻¹' M) := measure_mono_ae h1
    _ = P (X ⁻¹' (readB q ρ μ w x ⁻¹' M)) := by
        rw [OneUnique.radial_eq_map hρ hx hB measurable_canonBM0 continuous_canonBM0 canonBM0_zero, Measure.map_apply hX (measurable_readB hMm)]
    _ ≤ P M := measure_mono_ae (hread.mono fun f hf hm => by
        have : readB q ρ μ w x (X f) ∈ M := hm
        rwa [hf] at this)
    _ = _ := hM

/-- **The one-point estimate for the radial ray of weight `2 - q`.** -/
theorem radOne : RadOneStep := by
  intro q hq
  obtain ⟨α, hα0, hα⟩ := gen_nonpos hq.1 hq.2
  obtain ⟨C, hC⟩ := bdd_per (per_Gk q α) (contDiffOn_Gk q α (n := 3)).continuousOn (η := Real.log (5 / 4)) (l := 0) (Real.log_pos (by norm_num))
  refine ⟨|C| + 1, α, by positivity, hα0, fun v x hx w ε hw hw1 hε hε2 => ?_⟩
  have hρ : -2 < 2 - q := by linarith [hq.2]
  obtain ⟨P, hP, hB, hP0⟩ := exists_wiener
  refine (radial_le (w := v) hq.1 hρ hx hB hP0 _).trans ?_
  set Xp := radProc q (2 - q) 0 v x canonBM0 with hXp
  have hcts := fun f => continuous_radProc (B := canonBM0) (q := q) (μ := 0) (w := v) (x := x) continuous_canonBM0 hρ f
  -- driver and mark, started from the driver
  let W : ℝ≥0 → QuantumZipper.RS.CPath → ℝ := fun t f => (Xp f).W t - (Xp f).W 0
  let V : ℝ≥0 → QuantumZipper.RS.CPath → ℝ := fun t f => (Xp f).V 0 t - (Xp f).W 0
  let 𝓕 := radFilt q (2 - q) 0 x measurable_canonBM0 continuous_canonBM0 hρ
  have hpast := measurable_past (w := v) 𝓕 (adapted_radFilt measurable_canonBM0 continuous_canonBM0 hρ) continuous_canonBM0 hρ
    (measurableSet_radFilt (q := q) (μ := 0) (x := x) measurable_canonBM0 continuous_canonBM0 hρ)
  have hWp : ∀ s t : ℝ≥0, s ≤ t → Measurable[𝓕 t] fun f => (Xp f).W s := fun s t hs => by
    have h1 : Measurable[𝓕 t] fun f => ((Xp f).past t).1 s := (measurable_pi_apply s).comp (measurable_fst.comp (hpast t))
    simpa only [Radial.past, min_eq_right hs] using h1
  have hVp : ∀ t : ℝ≥0, Measurable[𝓕 t] fun f => (Xp f).V 0 t := fun t => by
    have h1 : Measurable[𝓕 t] fun f => ((Xp f).past t).2.1 0 t :=
      (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp (hpast t))))
    simpa only [Radial.past, min_self] using h1
  have hgood : ∀ᵐ f ∂P, Gd q x canonBM0 W V f ∧ (Xp f).W 0 = v := by
    filter_upwards [ae_fin_eq (μ := 0) (q := q) hB measurable_canonBM0 continuous_canonBM0 hρ hx] with f ⟨hfin, heq⟩
    have hg := goodGap_gapPath continuous_canonBM0 hρ hfin heq
    set G := gapPath q (2 - q) 0 x canonBM0 f
    have hXf : Xp f = build v x G := by
      rw [hXp]; unfold radProc; exact ite_eq_left hfin
    have hG0 : G 0 = x := by
      have := hg.2.2.2 0
      simp only [cotInt_zero, canonBM0_zero] at this
      simpa using this
    have hW0 : (Xp f).W 0 = v := by
      rw [hXf]
      show v + x + cotInt G 0 - G 0 = v
      rw [cotInt_zero, hG0]; ring
    have hWt : ∀ t, W t f = x + cotInt G t - G t := fun t => by
      show (Xp f).W t - (Xp f).W 0 = _
      rw [hW0, hXf]
      show v + x + cotInt G t - G t - v = _
      ring
    have hVt : ∀ t, V t f = x + cotInt G t := fun t => by
      show (Xp f).V 0 t - (Xp f).W 0 = _
      rw [hW0, hXf]
      show (if (0 : ℕ) = 0 then fun t => v + x + cotInt G t else fun _ => 0 : Angle) t - v = _
      simp only [ite_true]
      ring
    have hgap : ∀ t, V t f - W t f = G t := fun t => by rw [hWt, hVt]; ring
    refine ⟨⟨fun t => ?_, ?_, fun t => ?_, fun t => ?_⟩, hW0⟩
    · simp only [hgap]; exact (gd_of_goodGap hg t).1
    · simp only [hgap]; exact (gd_of_goodGap hg 0).2
    · simp only [hgap]; exact hVt t
    · have h1 := hg.2.2.2 t
      rw [hWt, hVt, h1]
      ring
  have hn : ‖cis (-v) * w‖ = ‖w‖ := by rw [norm_mul, norm_cis, one_mul]
  have key := drop_bound' (P := P) (𝓕 := 𝓕) (W := W) (V := V) (x₀ := x) (ε := ε) (α := α) (C := |C| + 1) (w := cis (-v) * w) hq.1 hq.2
    (isFilteredBrownianReal_radFilt hB measurable_canonBM0 continuous_canonBM0 hρ hx) continuous_canonBM0 canonBM0_zero
    (fun t => (hWp t t le_rfl).sub (hWp 0 t zero_le)) (fun t => (hVp t).sub (hWp 0 t zero_le)) (fun f => (hcts f).1.sub continuous_const)
    (fun f => ((hcts f).2 0).sub continuous_const) (fun f => sub_self _) (hgood.mono fun f h => h.1) hε (hε2.trans (by norm_num)) hα0 hα
    (by rwa [hn]) (by rw [hn]; linarith) (fun u hu hu1 => by
      have h1 : ‖w‖ = Real.exp (-(2 * u.2.1)) := by
        rw [← hn, hu, Complex.norm_exp]; simp
      have h2 : Real.log (5 / 4) ≤ 2 * u.2.1 := by
        rw [h1] at hw1
        have h3 := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4 / 5)).2 hw1
        have h4 : Real.log (5 / 4) = -Real.log (4 / 5) := by rw [← Real.log_inv]; norm_num
        linarith
      have h3 := hC (zs x u) ⟨⟨h2, by simp only [zs]; linarith⟩, ⟨le_rfl, le_rfl⟩⟩
      rw [Real.norm_eq_abs] at h3
      linarith [le_abs_self (Gk q α (zs x u)), le_abs_self C])
  refine le_trans (measure_mono_ae ?_) key
  filter_upwards [hgood] with f hf hd
  have h1 := drop_rotate (hcts f).1 hd (-v)
  have h2 : (fun s => -v + (Xp f).W s) = (W · f) := by
    funext s
    simp only [W, hf.2]
    ring
  rw [h2] at h1
  exact h1

/-- The one-point estimate for the whole-plane ray. -/
theorem planeOne : PlaneOneStep := planeOne_of radOne

/-- **The complete seed lines are thin.** -/
theorem seedThin : N78_Mco.SeedThinStep := seedThin_of_plane planeOne

end IGBlueprint.Lib.N78_Mth
