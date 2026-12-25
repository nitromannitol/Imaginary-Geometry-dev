import MoT.S04B3AC

/-!
# 4.B3a, part D: the harmonic identity up to the next zero

`harm`: `E(X_1^p ; no zero in [1/2, 1]) = E X_{1/2}^p`, `p = 1 - 2a`. The band `[1/(n+1), n+1]` of part C grows; the bound is
`X ≤ 1 + 2 sup |B| + a` on `[0,1]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Bessel InteractingSLE.LocalTime
open scoped NNReal ENNReal

namespace MoT.S04B3A

/-- A Bessel path on `[0,1]` is bounded by the driving path. -/
theorem grow {a M : ℝ} {b x : ℝ≥0 → ℝ} (ha : 0 < a) (h : IsBesselPath a 0 b x) (h0 : b 0 = 0) (hb : ∀ s ≤ 1, |b s| ≤ M) {u : ℝ≥0} (hu : u ≤ 1) :
    x u ≤ 1 + 2 * M + a := by
  have x0 : x 0 = 0 := by have := h.2.2.2.2 0; simpa [h0] using this
  have hK : IsCompact (Icc 0 u ∩ {s | x s ≤ 1}) := isCompact_Icc.inter_right (isClosed_le h.1 continuous_const)
  obtain ⟨s, ⟨hs, hs1⟩, hmax⟩ := hK.exists_isGreatest ⟨0, ⟨le_rfl, zero_le⟩, by show x 0 ≤ 1; rw [x0]; exact zero_le_one⟩
  have hs1 : x s ≤ 1 := hs1
  have hsu : (s : ℝ) ≤ u := NNReal.coe_le_coe.2 hs.2
  have e3 := intervalIntegral.integral_interval_sub_left (h.intervalIntegrable_div u) (h.intervalIntegrable_div s)
  have hi : IntervalIntegrable (fun r : ℝ => a / x r.toNNReal) volume s u := (h.intervalIntegrable_div u).mono_set (by
    rw [uIcc_of_le hsu, uIcc_of_le u.coe_nonneg]; exact Icc_subset_Icc_left s.coe_nonneg)
  have h2 : ∫ r in (s : ℝ)..u, a / x r.toNNReal ≤ ∫ _r in (s : ℝ)..u, a := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hsu hi intervalIntegrable_const fun r hr => ?_
    refine div_le_self ha.le ?_
    by_contra hn
    have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.1.le
    have : r.toNNReal ≤ s := hmax ⟨⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hr.2.le⟩, (not_le.1 hn).le⟩
    exact (Real.toNNReal_le_iff_le_coe.1 this).not_gt hr.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have e1 := h.2.2.2.2 u
  have e2 := h.2.2.2.2 s
  have b1 := abs_le.1 (hb u hu)
  have b2 := abs_le.1 (hb s (hs.2.trans hu))
  have h3 : ((u : ℝ) - s) * a ≤ 1 * a := by
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    have : (u : ℝ) ≤ 1 := by exact_mod_cast hu
    linarith [s.coe_nonneg]
  linarith [b1.2, b2.1]

/-- The bands. -/
def en (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem en_pos (n : ℕ) : 0 < en n := by unfold en; positivity

theorem en_le (n : ℕ) : en n ≤ 1 := by unfold en; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem en_le' (n : ℕ) : en n ≤ (n : ℝ) + 1 := (en_le n).trans (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

theorem tendsto_en : Tendsto en atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

omit mΩ in
theorem lim_band {X : ℝ≥0 → Ω → ℝ} {G : Set Ω} {ω : Ω} [Decidable (ω ∈ Zev X hf_le)] (hG : ω ∈ G) (hc : Continuous (X · ω)) (hpos : ∀ u, 0 ≤ X u ω)
    (h0 : X hf ω ≠ 0) :
    Tendsto (fun n : ℕ => cut (en n) (n + 1) (X (exitT X G (en n) (n + 1) ω) ω)) atTop (𝓝 (if ω ∈ Zev X hf_le then 0 else X 1 ω)) := by
  obtain ⟨w, -, hw⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hf_le) hc.continuousOn
  have hM : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc hf 1, X r ω ≤ (n : ℝ) + 1 := by
    obtain ⟨m, hm⟩ := exists_nat_ge (X w ω)
    filter_upwards [eventually_ge_atTop m] with n hn r hr
    have h1 : X r ω ≤ X w ω := hw hr
    have h2 : (m : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hz : ω ∈ Zev X hf_le ↔ ∃ u ∈ Icc hf 1, X u ω = 0 := (zero_iff hc hf_le).symm
  by_cases hZ : ω ∈ Zev X hf_le
  · rw [ite_eq_left hZ]
    obtain ⟨u0, hu0, hu00⟩ := hz.1 hZ
    refine tendsto_en.congr' ?_
    filter_upwards [hM, tendsto_en.eventually_lt_const (lt_of_le_of_ne (hpos hf) h0.symm)] with n hN hn
    set ρ := exitT X G (en n) (n + 1) ω with hρ
    obtain ⟨r1, r2⟩ := exitT_mem X G (en n) (n + 1) ω
    have key : X ρ ω ≤ en n := by
      by_contra! hgt
      have hin : ∀ r ∈ Icc hf ρ, X r ω ∈ Icc (en n) ((n : ℝ) + 1) := by
        rcases r1.eq_or_lt with e | e
        · intro r hr
          have : r = hf := le_antisymm (hr.2.trans e.ge) hr.1
          rw [this]; exact ⟨hn.le, hN _ ⟨le_rfl, hf_le⟩⟩
        · exact in_band hc e
      rcases r2.eq_or_lt with e | e
      · have := (hin u0 ⟨hu0.1, hu0.2.trans e.ge⟩).1
        rw [hu00] at this
        exact this.not_gt (en_pos n)
      · have hev : {r | en n < X r ω} ∈ 𝓝[≥] ρ := mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hc).mem_nhds hgt)
        obtain ⟨v, hv, hsub⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 hev
        have hlt : ρ < min v 1 := lt_min hv e
        refine hlt.not_ge (le_lifetimeOf_of (A := fun u => ω ∈ band X G (en n) (n + 1) u) (min_le_right _ _) fun _ => ⟨hG, fun r hr => ?_⟩)
        rcases le_total r ρ with hrr | hrr
        · exact hin r ⟨hr.1, hrr⟩
        · exact ⟨(hsub ⟨hrr, hr.2.trans (min_le_left _ _)⟩ : en n < X r ω).le, hN r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩⟩
    show en n = max (en n) (min (X ρ ω) _)
    exact (max_eq_left ((min_le_left _ _).trans key)).symm
  · rw [ite_eq_right hZ]
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hf_le) hc.continuousOn
    have hm0 : 0 < X m ω := lt_of_le_of_ne (hpos m) fun e => hZ (hz.2 ⟨m, hm, e.symm⟩)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hM, tendsto_en.eventually_lt_const hm0] with n hN hn
    have hin : ∀ r ∈ Icc hf 1, X r ω ∈ Icc (en n) ((n : ℝ) + 1) := fun r hr => ⟨hn.le.trans (hmin hr), hN r hr⟩
    have : exitT X G (en n) (n + 1) ω = 1 := le_antisymm (exitT_mem X G (en n) (n + 1) ω).2
      (le_lifetimeOf_of (A := fun u => ω ∈ band X G (en n) (n + 1) u) le_rfl fun _ => ⟨hG, hin⟩)
    have h1 := hin 1 ⟨hf_le, le_rfl⟩
    rw [this, cut_eq h1.1 h1.2]

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {a : ℝ} {B X : ℝ≥0 → Ω → ℝ}

/-- At a fixed positive time the Bessel process is not zero. -/
theorem ae_ne (h : Bes 𝓕 a B X P) {r : ℝ≥0} (hr : r ≠ 0) : ∀ᵐ ω ∂P, X r ω ≠ 0 := by
  have h1 := measure_besselProc_zero_eq_zero h.pre h.measB h.cont h.pos.1 hr
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, ae_eq_besselProc_of_isBesselPath h.pre h.cont h.measB h.pos.1 le_rfl h.path] with ω h2 h3
  rw [h3 r]; exact h2

/-- An integrable bound for the path on `[0,1]`. -/
theorem exists_bound (h : Bes 𝓕 a B X P) : ∃ W : Ω → ℝ, Integrable W P ∧ ∀ᵐ ω ∂P, 1 ≤ W ω ∧ ∀ u ≤ 1, X u ω ≤ W ω := by
  obtain ⟨S0, h1, h2⟩ := IGBlueprint.Lib.N19_4Fin.noise_sup h.bm
  set S : Ω → ℝ≥0∞ := fun ω => ⨆ k, ‖B (dq zero_le_one k) ω‖ₑ with hS
  have mS : Measurable S := Measurable.iSup fun k => (h.measB _).enorm
  have fS : ∫⁻ ω, S ω ∂P ≠ ⊤ := ne_top_of_le_ne_top h1 (lintegral_mono_ae (h2.mono fun ω hω => iSup_le fun k => hω _ (dq_mem zero_le_one k).2))
  have iS : Integrable (fun ω => (S ω).toReal) P := integrable_toReal_of_lintegral_ne_top mS.aemeasurable fS
  refine ⟨fun ω => 1 + 2 * (S ω).toReal + a, ((integrable_const _).add (iS.const_mul 2)).add (integrable_const _), ?_⟩
  filter_upwards [h.path, ae_lt_top mS fS] with ω hω hfin
  refine ⟨by linarith [(S ω).toReal_nonneg, h.pos.1], fun u hu => grow h.pos.1 hω (h.zero ω) (fun s hs => ?_) hu⟩
  have := mem_dense (h.cont ω) (zero_le_one : (0 : ℝ≥0) ≤ 1) (K := {y | ‖y‖ₑ ≤ S ω}) (isClosed_le continuous_enorm continuous_const)
    (fun k => le_iSup (fun k => ‖B (dq zero_le_one k) ω‖ₑ) k) s ⟨zero_le, hs⟩
  have h3 := ENNReal.toReal_mono hfin.ne this
  rwa [toReal_enorm, Real.norm_eq_abs] at h3

theorem rpow_le_bound {p x W : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hx : 0 ≤ x) (hW : 1 ≤ W) (h : x ≤ W) : x ^ p ≤ W :=
  (Real.rpow_le_rpow hx h hp.le).trans ((Real.rpow_le_rpow_of_exponent_le hW hp1).trans (Real.rpow_one W).le)

/-- **The harmonic identity.** -/
theorem harm (h : Bes 𝓕 a B X P) :
    ∫⁻ ω in (Zev X hf_le)ᶜ, ENNReal.ofReal (X 1 ω ^ (1 - 2 * a)) ∂P = ∫⁻ ω, ENNReal.ofReal (X hf ω ^ (1 - 2 * a)) ∂P ∧
      ∫⁻ ω, ENNReal.ofReal (X hf ω ^ (1 - 2 * a)) ∂P ≠ ⊤ := by
  classical
  have hp : 0 < 1 - 2 * a := by linarith [h.pos.2]
  have hp1 : 1 - 2 * a ≤ 1 := by linarith [h.pos.1]
  set p := 1 - 2 * a with hpdef
  obtain ⟨N, n1, n2, n3⟩ := exists_measurable_superset_of_null (ae_iff.1 h.aeC)
  have hGa : ∀ᵐ ω ∂P, ω ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 n3
  have hG : MeasurableSet[𝓕 0] Nᶜ := (h.null N n2 n3).compl
  have hGc : ∀ ω ∈ Nᶜ, Continuous (X · ω) := fun ω hω => by_contra fun h' => hω (n1 h')
  obtain ⟨W, iW, hW⟩ := exists_bound h
  have mZ : MeasurableSet (Zev X hf_le) := 𝓕.le 1 _ (measurableSet_Zev h.adapted hf_le)
  set I1 : Ω → ℝ := (Zev X hf_le)ᶜ.indicator fun ω => X 1 ω ^ p with hI1
  set I2 : Ω → ℝ := fun ω => X hf ω ^ p with hI2
  have m1 : Measurable fun ω => X 1 ω ^ p := (h.measX 1).pow_const p
  have m2 : Measurable I2 := (h.measX hf).pow_const p
  have i1' : Integrable (fun ω => X 1 ω ^ p) P := iW.mono' m1.aestronglyMeasurable (by
    filter_upwards [h.path, hW] with ω a1 a2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (a1.2.1 _) _)]
    exact rpow_le_bound hp hp1 (a1.2.1 _) a2.1 (a2.2 1 le_rfl))
  have i1 : Integrable I1 P := i1'.indicator mZ.compl
  have i2 : Integrable I2 P := iW.mono' m2.aestronglyMeasurable (by
    filter_upwards [h.path, hW] with ω a1 a2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (a1.2.1 _) _)]
    exact rpow_le_bound hp hp1 (a1.2.1 _) a2.1 (a2.2 hf hf_le))
  have hst := fun n : ℕ => stopped h hG hGc (en_pos n) (en_le' n)
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (f := fun ω => I1 ω - I2 ω) W (fun n => (hst n).1.aestronglyMeasurable) iW
    (fun n => by
      filter_upwards [hW] with ω a2
      have key : ∀ u ≤ 1, cut (en n) (n + 1) (X u ω) ^ p ∈ Icc 0 (W ω) := fun u hu =>
        ⟨Real.rpow_nonneg ((en_pos n).le.trans (cut_mem (en_le' n) _).1) _, rpow_le_bound hp hp1 ((en_pos n).le.trans (cut_mem (en_le' n) _).1) a2.1
          (max_le ((en_le n).trans a2.1) ((min_le_left _ _).trans (a2.2 u hu)))⟩
      have k1 := key _ (exitT_mem X Nᶜ (en n) (n + 1) ω).2
      have k2 := key hf hf_le
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2])
    (by
      filter_upwards [h.path, hGa, ae_ne h hf_pos.ne'] with ω a1 a2 a3
      have t1 := (lim_band a2 a1.1 a1.2.1 a3).rpow_const (p := p) (Or.inr hp.le)
      have t2 : Tendsto (fun n : ℕ => cut (en n) (n + 1) (X hf ω)) atTop (𝓝 (X hf ω)) := by
        have c1 : Tendsto (fun n : ℕ => cut (en n) (n + 1) (X hf ω)) atTop (𝓝 (max 0 (X hf ω))) := by
          refine tendsto_en.max (tendsto_const_nhds.congr' ?_)
          obtain ⟨m, hm⟩ := exists_nat_ge (X hf ω)
          filter_upwards [eventually_ge_atTop m] with n hn
          have : (m : ℝ) ≤ n := by exact_mod_cast hn
          exact (min_eq_left (by linarith)).symm
        rwa [max_eq_right (a1.2.1 hf)] at c1
      have t3 := t1.sub (t2.rpow_const (p := p) (Or.inr hp.le))
      have e : I1 ω - I2 ω = (if ω ∈ Zev X hf_le then 0 else X 1 ω) ^ p - X hf ω ^ p := by
        by_cases hz : ω ∈ Zev X hf_le <;> simp [hI1, hI2, hz, Real.zero_rpow hp.ne']
      rw [e]; exact t3)
  simp only [fun n => (hst n).2] at hlim
  have e0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [integral_sub i1 i2] at e0
  have n1 : 0 ≤ᵐ[P] I1 := h.path.mono fun ω a1 => indicator_apply_nonneg fun _ => Real.rpow_nonneg (a1.2.1 _) _
  have n2 : 0 ≤ᵐ[P] I2 := h.path.mono fun ω a1 => Real.rpow_nonneg (a1.2.1 _) _
  have e1 := ofReal_integral_eq_lintegral_ofReal i1 n1
  have e2 := ofReal_integral_eq_lintegral_ofReal i2 n2
  have e3 : ∫⁻ ω in (Zev X hf_le)ᶜ, ENNReal.ofReal (X 1 ω ^ p) ∂P = ∫⁻ ω, ENNReal.ofReal (I1 ω) ∂P := by
    rw [← lintegral_indicator mZ.compl]
    refine lintegral_congr fun ω => ?_
    by_cases hz : ω ∈ Zev X hf_le <;> simp [hI1, hz]
  refine ⟨?_, by rw [← e2]; exact ENNReal.ofReal_ne_top⟩
  rw [e3, ← e1, ← e2, show ∫ ω, I1 ω ∂P = ∫ ω, I2 ω ∂P by linarith]

end MoT.S04B3A
