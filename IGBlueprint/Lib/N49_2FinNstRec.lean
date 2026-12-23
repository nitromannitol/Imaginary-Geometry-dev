import IGBlueprint.Lib.N49_2FinLaw

/-!
# Node 49.2: the gap of the mark of the root takes every value

`ae_incr`: a Brownian motion has almost surely a unit increment in a given open set. `hits`: hence the gap, which starts at an end of `[0, 2π]`,
takes each value inside: while it stays on one side of the value its drift is bounded, and a large unit increment would push it out of `[0, 2π]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_2Fin (cot_half_le cotInt_sub exists_cls life_eq_top)

/-! ### Increments of the noise -/

/-- **A Brownian motion has a unit increment in each open set.** -/
theorem ae_incr {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : InteractingSLE.IsFilteredBrownianReal F B P) {O : Set ℝ} (hO : IsOpen O) (hne : O.Nonempty) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, B ((n:ℝ≥0)+1) ω - B n ω ∈ O := by
  obtain ⟨hb, had, hind⟩ := hB
  set E : ℕ → Set Ω := fun n => {ω | B ((n:ℝ≥0)+1) ω - B n ω ∈ Oᶜ}
  set A : ℕ → Set Ω := fun n => ⋂ k ∈ Finset.range n, E k
  set p : ℝ≥0∞ := gaussianReal 0 1 Oᶜ
  have hm : ∀ t, Measurable (B t) := fun t => (had t).mono (F.le t) le_rfl
  have hp : p < 1 := by
    have h1 : gaussianReal 0 1 O ≠ 0 := fun h0 =>
      (hO.measure_pos volume hne).ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
    show gaussianReal 0 1 Oᶜ < 1
    rw [prob_compl_eq_one_sub hO.measurableSet]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h1
  have hE : ∀ n, P (E n) = p := fun n => by
    have h1 := hb.toIsPreBrownianReal.hasLaw_sub ((n:ℝ≥0)+1) n
    have h2 : nndist (((n:ℝ≥0)+1 : ℝ≥0)).1 ((n:ℝ≥0)).1 = 1 := by
      ext
      show dist (((n:ℝ≥0)+1 : ℝ≥0) : ℝ) ((n:ℝ≥0) : ℝ) = 1
      push_cast; rw [Real.dist_eq]; norm_num
    rw [h2] at h1
    show P (E n) = gaussianReal 0 1 Oᶜ
    rw [← h1.map_eq, Measure.map_apply_of_aemeasurable h1.aemeasurable hO.measurableSet.compl]; rfl
  have hA : ∀ n : ℕ, MeasurableSet[F n] (A n) := fun n => by
    refine Finset.measurableSet_biInter _ fun k hk => ?_
    have hk : k + 1 ≤ n := Finset.mem_range.1 hk
    have h1 : ((k:ℝ≥0)+1) ≤ n := by exact_mod_cast hk
    have h2 : (k:ℝ≥0) ≤ n := le_self_add.trans h1
    exact (((had _).mono (F.mono h1) le_rfl).sub ((had _).mono (F.mono h2) le_rfl)) hO.measurableSet.compl
  have hAp : ∀ n, P (A n) = p ^ n := fun n => by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      have h1 : A (n+1) = E n ∩ A n := by
        simp only [A, Finset.range_add_one, Finset.set_biInter_insert]
      have h2 := (Indep_iff _ _ _).1 (hind n ((n:ℝ≥0)+1) le_self_add) (E n) (A n) ⟨Oᶜ, hO.measurableSet.compl, rfl⟩ (hA n)
      rw [h1, h2, hE, ih, pow_succ']
  have h0 : P (⋂ n, E n) = 0 := by
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) fun n => ?_) zero_le
    rw [← hAp n]
    exact measure_mono fun ω hω => mem_iInter₂.2 fun k _ => mem_iInter.1 hω k
  refine measure_mono_null (fun ω hω => ?_) h0
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists] at hω
  exact mem_iInter.2 hω

/-! ### One path -/

section Path

variable {X B : Angle} {κ σ ℓ : ℝ}

theorem cot_bound (hX : Continuous X) (hn : ∀ t, noCollisionTime X t) (n : ℕ) :
    ((∀ t, X t ≤ ℓ) → ℓ ∈ Ioo 0 (2*π) → Real.cot (ℓ/2) ≤ cotInt X ((n:ℝ≥0)+1) - cotInt X n) ∧
      ((∀ t, ℓ ≤ X t) → ℓ ∈ Ioo 0 (2*π) → cotInt X ((n:ℝ≥0)+1) - cotInt X n ≤ Real.cot (ℓ/2)) := by
  have hle : ((n:ℝ≥0) : ℝ) ≤ (((n:ℝ≥0)+1 : ℝ≥0) : ℝ) := by push_cast; linarith
  have h1 : IntervalIntegrable (fun u : ℝ => Real.cot (X u.toNNReal / 2)) volume ((n:ℝ≥0) : ℝ) (((n:ℝ≥0)+1 : ℝ≥0) : ℝ) :=
    (GapContraction.intervalIntegrable_cot hX (hn _)).symm.trans (GapContraction.intervalIntegrable_cot hX (hn _))
  have hs : Ioc ((n:ℝ≥0) : ℝ) (((n:ℝ≥0)+1 : ℝ≥0) : ℝ) ⊆ Icc 0 (((n:ℝ≥0)+1 : ℝ≥0) : ℝ) := fun u hu => ⟨(NNReal.coe_nonneg _).trans hu.1.le, hu.2⟩
  have h2 := ae_restrict_of_ae_restrict_of_subset hs (hn ((n:ℝ≥0)+1)).1
  have h3 : ∀ c : ℝ, ∫ _ in ((n:ℝ≥0) : ℝ)..(((n:ℝ≥0)+1 : ℝ≥0) : ℝ), c = c := fun c => by
    rw [intervalIntegral.integral_const]; push_cast; simp
  rw [cotInt_sub hX hn]
  constructor
  · intro hu hℓ
    rw [← h3 (Real.cot (ℓ/2)), intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine integral_mono_ae (intervalIntegrable_const.1) h1.1 ?_
    filter_upwards [h2] with u hu' using cot_half_le hℓ hu' (hu _)
  · intro hu hℓ
    conv_rhs => rw [← h3 (Real.cot (ℓ/2))]
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine integral_mono_ae h1.1 (intervalIntegrable_const.1) ?_
    filter_upwards [h2] with u hu' using cot_half_le hu' hℓ (hu _)

theorem path_hits (hκ : 0 ≤ κ) (hX : Continuous X) (hm : ∀ t, X t ∈ Icc 0 (2*π)) (hn : ∀ t, noCollisionTime X t)
    (he : ∀ t, X t = X 0 - σ * B t + κ * cotInt X t) (hℓ : ℓ ∈ Ioo 0 (2*π))
    (h1 : ∃ n : ℕ, 2*π + κ * |Real.cot (ℓ/2)| < -(σ * (B ((n:ℝ≥0)+1) - B n)))
    (h2 : ∃ n : ℕ, 2*π + κ * |Real.cot (ℓ/2)| < σ * (B ((n:ℝ≥0)+1) - B n)) : ∃ t, X t = ℓ := by
  by_contra hno
  push Not at hno
  have hs : ∀ n : ℕ, X ((n:ℝ≥0)+1) - X n = -(σ * (B ((n:ℝ≥0)+1) - B n)) + κ * (cotInt X ((n:ℝ≥0)+1) - cotInt X n) := fun n => by
    rw [he ((n:ℝ≥0)+1), he n]; ring
  have hside : (∀ t, X t ≤ ℓ) ∨ ∀ t, ℓ ≤ X t := by
    rcases lt_or_gt_of_ne (hno 0) with h0 | h0
    · refine .inl fun t => ?_
      by_contra h
      obtain ⟨x, e⟩ := intermediate_value_univ₂ (a := (0:ℝ≥0)) (b := t) hX continuous_const h0.le (not_le.1 h).le
      exact hno x e
    · refine .inr fun t => ?_
      by_contra h
      obtain ⟨x, e⟩ := intermediate_value_univ₂ (a := t) (b := (0:ℝ≥0)) hX continuous_const (not_le.1 h).le h0.le
      exact hno x e
  rcases hside with h | h
  · obtain ⟨n, h3⟩ := h1
    have h4 := mul_le_mul_of_nonneg_left ((cot_bound hX hn n).1 h hℓ) hκ
    have h5 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.cot (ℓ/2))) hκ
    have h6 := hs n
    linarith [(hm ((n:ℝ≥0)+1)).2, (hm n).1]
  · obtain ⟨n, h3⟩ := h2
    have h4 := mul_le_mul_of_nonneg_left ((cot_bound hX hn n).2 h hℓ) hκ
    have h5 := mul_le_mul_of_nonneg_left (le_abs_self (Real.cot (ℓ/2))) hκ
    have h6 := hs n
    linarith [(hm ((n:ℝ≥0)+1)).1, (hm n).2]

end Path

/-! ### The branch -/

variable {K : ℝ} {s : Side} {v : ℂ}

/-- The noise of the branch, with large unit increments of both signs. -/
theorem noise_ae (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) (M : ℝ) : ∀ᵐ g ∂JR K s, ∃ B : Angle,
    (∀ t, (RR K s v g).W t = 2 * v.arg + √K * B t - (K - 6) * cotInt (gq (ix s) (RR K s v g)) t / 2) ∧
      (∃ n : ℕ, M < -(√K * (B ((n:ℝ≥0)+1) - B n))) ∧ ∃ n : ℕ, M < √K * (B ((n:ℝ≥0)+1) - B n) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hq : 0 < √K := Real.sqrt_pos.2 hK0
  refine of_radialR h35 hK hv (p := fun r => ∃ B : Angle, (∀ t, r.W t = 2 * v.arg + √K * B t - (K - 6) * cotInt (gq (ix s) r) t / 2) ∧
    (∃ n : ℕ, M < -(√K * (B ((n:ℝ≥0)+1) - B n))) ∧ ∃ n : ℕ, M < √K * (B ((n:ℝ≥0)+1) - B n)) ?_
  obtain ⟨ε, h0, hc⟩ := exists_cls (legalR h35 hK s hv)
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
  have h3 : ∑ i : (rc v.arg K s).Idx, (rc v.arg K s).ρ i * cotInt ((X c).gap (rc v.arg K s) i) t = (K - 6) * cotInt (gq (ix s) (X c)) t := by
    rw [← sum_rc s v.arg K fun i => cotInt (gq i (X c)) t]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (X c).gap (rc v.arg K s) i = gq i (X c) := by
      funext t
      show (X c).V i t + (rc v.arg K s).offset i - (X c).W t = _
      rw [turn_ixr, add_zero]; rfl
    rw [this]
  rw [h3] at h2
  rw [h2, show (rc v.arg K s).w = 2 * v.arg from rfl]
  ring

/-- **The gap of the mark of the root takes each value inside `(0, 2π)`**, almost surely. -/
theorem hits (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) {ℓ : ℝ} (hℓ : ℓ ∈ Ioo 0 (2*π)) :
    ∀ᵐ g ∂JR K s, ∃ t, gq (ix s) (RR K s v g) t = ℓ := by
  have hκ : 0 ≤ (K - 4) / 2 := by linarith [hK.1]
  filter_upwards [noise_ae h35 hK hv (2*π + (K - 4)/2 * |Real.cot (ℓ/2)|), fineRStep h35 K s hK v hv] with g ⟨B, h1, h2, h3⟩ hF
  have h4 : ∀ t, gq (ix s) (RR K s v g) t = s.select (2*π) 0 - √K * B t + (K - 4)/2 * cotInt (gq (ix s) (RR K s v g)) t := fun t => by
    have h5 := hF.mark t
    have h6 := h1 t
    show (RR K s v g).V (ix s) t - (RR K s v g).W t = _
    rw [h5, h6]; ring
  have hB : B 0 = 0 := by
    have h5 := h1 0
    rw [hF.start, show cotInt (gq (ix s) (RR K s v g)) 0 = 0 from intervalIntegral.integral_same] at h5
    have : √K * B 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (Real.sqrt_pos.2 (by linarith [hK.1])).ne'
  refine path_hits (σ := √K) (B := B) hκ ((hF.cV _).sub hF.cW) hF.gap hF.free (fun t => ?_) hℓ h2 h3
  rw [h4 0, hB, show cotInt (gq (ix s) (RR K s v g)) 0 = 0 from intervalIntegral.integral_same]
  rw [h4 t]; ring

end IGBlueprint.Lib.N49_2Fin
