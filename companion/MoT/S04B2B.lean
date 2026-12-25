import MoT.S04B2A

/-!
# B2, part B: change of the drift up to the first hit of `-m`

The motion with drift `c > 0` hits `-m` with probability `exp (-2cm/v)`, and stopped there it is, given that it hits, the motion with drift `-c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04B2

open S04L1 S04L2 QuantumZipper.Williams

theorem measurable_stopT (t : ℝ≥0) : Measurable fun w : HalfPath => stopT (t, w) :=
  (continuous_stopT.comp (Continuous.prodMk_right t)).measurable

theorem measurable_lin0 (v d : ℝ) : Measurable (lin v d 0) := measurable_lin_right v d 0

/-- **Change of the drift from `-c` to `c`** for the path up to a fixed time. -/
theorem tilt_flip {v : ℝ} (hv : 0 < v) (c : ℝ) (t : ℝ≥0) {A : Set HalfPath} (hA : MeasurableSet A) :
    Lev.driftLaw v c 0 {w | stopT (t, w) ∈ A} =
      ∫⁻ w in {w | stopT (t, w) ∈ A}, ENNReal.ofReal (Real.exp (2 * c / v * w t)) ∂Lev.driftLaw v (-c) 0 := by
  have hσ : 0 < √v := Real.sqrt_pos.2 hv
  have hσ2 : √v ^ 2 = v := Real.sq_sqrt hv.le
  have hB := isPreBrownianReal_wiener
  obtain ⟨A', hA', rfl⟩ := exists_preimage hA
  let σ : ℝ≥0 →₀ ℝ := Finsupp.single t (2 * c / √v)
  let S : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun p u => √v * p (min u t) + -c * (min u t : ℝ≥0)
  have hS : Measurable S := measurable_pi_iff.2 fun u => ((measurable_pi_apply _).const_mul _).add_const _
  have H := QuantumZipper.PalmNorm.lintegral_mul_tiltDensity hB.isGaussianProcess measurable_eval hB.integral_eval σ
    ((S ⁻¹' A').indicator 1) (measurable_one.indicator (hS hA'))
  have hcov : ∀ j, QuantumZipper.CameronMartin.covK (fun t (w : HalfPath) => w t) Lev.wiener j t = (min j t : ℝ≥0) := fun j => by
    rw [QuantumZipper.CameronMartin.covK]
    exact hB.covariance_eval j t
  have hsh : ∀ j, QuantumZipper.CameronMartin.covShift (fun t (w : HalfPath) => w t) Lev.wiener σ j = 2 * c / √v * (min j t : ℝ≥0) := by
    intro j
    rw [QuantumZipper.CameronMartin.covShift]
    by_cases hm : 2 * c / √v = 0
    · simp [σ, hm]
    · rw [Finsupp.support_single _ hm]
      simp [σ, hcov]
  have hden : ∀ w : HalfPath, QuantumZipper.CameronMartin.tiltDensity (fun t (w : HalfPath) => w t) Lev.wiener σ w =
      Real.exp (2 * c / v * lin v (-c) 0 w t) := by
    intro w
    rw [QuantumZipper.CameronMartin.tiltDensity, QuantumZipper.CameronMartin.covNorm]
    congr 1
    by_cases hm : 2 * c / √v = 0
    · have : c = 0 := by simpa [hσ.ne'] using hm
      simp [σ, this, QuantumZipper.CameronMartin.comb]
    · rw [QuantumZipper.CameronMartin.comb, Finsupp.support_single _ hm]
      simp only [Finset.sum_singleton, hsh, min_self, σ, Finsupp.single_eq_same, lin, ContinuousMap.coe_mk]
      rw [← hσ2]
      field_simp
      rw [Real.sqrt_sq hσ.le]
      ring
  set A := (fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' A'
  have hAt : MeasurableSet {w : HalfPath | stopT (t, w) ∈ A} := measurable_stopT t hA
  have e1 : ∀ w : HalfPath, (S ⁻¹' A').indicator (1 : (ℝ≥0 → ℝ) → ℝ≥0∞) (fun j => w j) =
      {w : HalfPath | stopT (t, w) ∈ A}.indicator 1 (lin v (-c) 0 w) := by
    intro w
    have : S (fun j => w j) = fun u => stopT (t, lin v (-c) 0 w) u := by
      funext u
      show √v * w (min u t) + -c * (min u t : ℝ≥0) = 0 + √v * w (min u t) + -c * (min u t : ℝ≥0)
      ring
    have h : (fun j => w j) ∈ S ⁻¹' A' ↔ lin v (-c) 0 w ∈ {w : HalfPath | stopT (t, w) ∈ A} := by
      show S (fun j => w j) ∈ A' ↔ (fun u => stopT (t, lin v (-c) 0 w) u) ∈ A'
      rw [this]
    by_cases hw : (fun j => w j) ∈ S ⁻¹' A'
    · rw [indicator_of_mem hw, indicator_of_mem (h.1 hw)]; rfl
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt h.2 hw)]
  have e2 : ∀ w : HalfPath, (S ⁻¹' A').indicator (1 : (ℝ≥0 → ℝ) → ℝ≥0∞)
      (fun j => w j + QuantumZipper.CameronMartin.covShift (fun t (w : HalfPath) => w t) Lev.wiener σ j) =
      {w : HalfPath | stopT (t, w) ∈ A}.indicator 1 (lin v c 0 w) := by
    intro w
    have : S (fun j => w j + QuantumZipper.CameronMartin.covShift (fun t (w : HalfPath) => w t) Lev.wiener σ j) =
        fun u => stopT (t, lin v c 0 w) u := by
      funext u
      simp only [hsh]
      show √v * (w (min u t) + 2 * c / √v * (min (min u t) t : ℝ≥0)) + -c * (min u t : ℝ≥0) =
        0 + √v * w (min u t) + c * (min u t : ℝ≥0)
      rw [min_assoc, min_self]
      field_simp
      ring
    have h : (fun j => w j + QuantumZipper.CameronMartin.covShift (fun t (w : HalfPath) => w t) Lev.wiener σ j) ∈ S ⁻¹' A' ↔
        lin v c 0 w ∈ {w : HalfPath | stopT (t, w) ∈ A} := by
      rw [mem_preimage, this]
      rfl
    by_cases hw : (fun j => w j + QuantumZipper.CameronMartin.covShift (fun t (w : HalfPath) => w t) Lev.wiener σ j) ∈ S ⁻¹' A'
    · rw [indicator_of_mem hw, indicator_of_mem (h.1 hw)]; rfl
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt h.2 hw)]
  simp only [e1, e2, hden] at H
  have hex : Measurable fun w : HalfPath => ENNReal.ofReal (Real.exp (2 * c / v * w t)) :=
    (((measurable_eval t).const_mul _).exp).ennreal_ofReal
  rw [← lintegral_indicator hAt, S04L1.driftLaw_eq, S04L1.driftLaw_eq, lintegral_map (hex.indicator hAt) (measurable_lin0 v _),
    ← lintegral_indicator_one hAt, lintegral_map (measurable_one.indicator hAt) (measurable_lin0 v c), ← H]
  refine lintegral_congr fun w => ?_
  by_cases hw : lin v (-c) 0 w ∈ {w : HalfPath | stopT (t, w) ∈ A}
  · rw [indicator_of_mem hw, indicator_of_mem hw, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_mul]

/-- `E exp (2c X_t / v) = 1` for the drift `-c`. -/
theorem lintegral_exp {v : ℝ} (hv : 0 < v) (c : ℝ) (t : ℝ≥0) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (2 * c / v * (w : HalfPath) t)) ∂Lev.driftLaw v (-c) 0 = 1 := by
  have h := tilt_flip hv c t MeasurableSet.univ
  simpa using h.symm

/-- The motion with drift `-c ≤ 0` hits every level `-m ≤ 0`. -/
theorem ae_hits {v c m : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (hm : 0 ≤ m) : ∀ᵐ w ∂Lev.driftLaw v (-c) 0, w ∈ Hits m := by
  have hH : MeasurableSet {w | w ∈ Hits m} := measurableSet_Hits m
  rw [S04L1.driftLaw_eq, ae_map_iff (measurable_lin0 v _).aemeasurable hH]
  rcases hm.eq_or_lt with rfl | hm
  · filter_upwards [ae_wiener_zero] with w hw
    exact ⟨0, by simp [lin, hw]⟩
  · filter_upwards [ae_wiener_zero, ae_exists_zero hv hm] with w hw ⟨t, ht⟩
    refine exists_eq_of_le (w := fun u => lin v (-c) 0 w u) (lin v (-c) 0 w).continuous (by simp [lin, hw]) hm (t := t) ?_
    show 0 + √v * w t + -c * t ≤ -m
    have : 0 ≤ c * (t : ℝ) := by positivity
    linarith

/-- **The path up to the first hit of `-m`**: on the event that `-m` is hit the drift `c` is the drift `-c`, with the factor `exp (-2cm/v)`. -/
theorem map_stp {v c m : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (hm : 0 ≤ m) :
    ((Lev.driftLaw v c 0).restrict (Hits m)).map (stp m) =
      ENNReal.ofReal (Real.exp (-(2 * c / v) * m)) • (Lev.driftLaw v (-c) 0).map (stp m) := by
  ext A hA
  have hSA : MeasurableSet (stp m ⁻¹' A ∩ Hits m) := (measurable_stp m hA).inter (measurableSet_Hits m)
  let E : ℕ → Set HalfPath := fun n => (stp m ⁻¹' A ∩ Hits m) ∩ {w | hit m w ≤ n}
  have hE : ∀ n, MeasurableSet (E n) := fun n => hSA.inter (measurable_hit m measurableSet_Iic)
  have hEU : ⋃ n, E n = stp m ⁻¹' A ∩ Hits m := by
    rw [← inter_iUnion, inter_eq_left]
    intro w _
    obtain ⟨n, hn⟩ := exists_nat_ge (hit m w)
    exact mem_iUnion.2 ⟨n, hn⟩
  have hEm : Monotone E := fun a b hab w hw => ⟨hw.1, (show hit m w ≤ a from hw.2).trans (Nat.cast_le.2 hab)⟩
  -- the event is known at the time `n`
  have hst : ∀ (n : ℕ) (w : HalfPath), w ∈ Hits m → hit m w ≤ n →
      stopT ((n : ℝ≥0), w) ∈ Hits m ∧ hit m (stopT ((n : ℝ≥0), w)) = hit m w ∧ stp m (stopT ((n : ℝ≥0), w)) = stp m w := by
    intro n w hw hn
    have h1 : stopT ((n : ℝ≥0), w) (hit m w) = -m := by
      show w (min (hit m w) n) = -m
      rw [min_eq_left hn, at_hit hw]
    have h2 : hit m (stopT ((n : ℝ≥0), w)) = hit m w := by
      refine le_antisymm (csInf_le (OrderBot.bddBelow _) h1) (le_csInf ⟨_, h1⟩ fun s hs => ?_)
      have hs : w (min s n) = -m := hs
      exact (csInf_le (OrderBot.bddBelow _) hs : hit m w ≤ min s n).trans (min_le_left _ _)
    refine ⟨⟨_, h1⟩, h2, ?_⟩
    ext u
    show w (min (min u (hit m (stopT ((n : ℝ≥0), w)))) n) = w (min u (hit m w))
    rw [h2, min_assoc, min_eq_left hn]
  have hiff : ∀ n : ℕ, {w | stopT ((n : ℝ≥0), w) ∈ E n} = E n := by
    intro n
    ext w
    constructor
    · intro h
      have h0 : stopT ((n : ℝ≥0), w) ∈ Hits m := h.1.2
      have h1 : w (min (hit m (stopT ((n : ℝ≥0), w))) n) = -m := at_hit h0
      have hw : w ∈ Hits m := ⟨_, h1⟩
      have hn : hit m w ≤ n := (csInf_le (OrderBot.bddBelow _) h1 : hit m w ≤ _).trans (min_le_right _ _)
      obtain ⟨-, -, h3⟩ := hst n w hw hn
      exact ⟨⟨by have := h.1.1; rwa [mem_preimage, h3] at this, hw⟩, hn⟩
    · rintro ⟨⟨hA1, hw⟩, hn⟩
      obtain ⟨h1, h2, h3⟩ := hst n w hw hn
      exact ⟨⟨by rwa [mem_preimage, h3], h1⟩, by show hit m _ ≤ _; rwa [h2]⟩
  have key : ∀ n, Lev.driftLaw v c 0 (E n) = ENNReal.ofReal (Real.exp (-(2 * c / v) * m)) * Lev.driftLaw v (-c) 0 (E n) := by
    intro n
    let Φ : HalfPath × HalfPath → ℝ≥0∞ := fun p => (E n).indicator 1 p.1 *
      (ENNReal.ofReal (Real.exp (-(2 * c / v) * m)) * ENNReal.ofReal (Real.exp (2 * c / v * p.2 (n - hit m p.1))))
    have hev : Measurable fun p : HalfPath × HalfPath => p.2 ((n : ℝ≥0) - hit m p.1) :=
      (continuous_eval : Continuous fun p : HalfPath × ℝ≥0 => p.1 p.2).measurable.comp
        (measurable_snd.prodMk (measurable_const.sub ((measurable_hit m).comp measurable_fst)))
    have hΦ : Measurable Φ := ((measurable_one.indicator (hE n)).comp measurable_fst).mul
      (measurable_const.mul ((hev.const_mul _).exp.ennreal_ofReal))
    have hmem : ∀ w ∈ Hits m, stp m w ∈ E n ↔ w ∈ E n := by
      intro w hw
      have h1 := hit_stp hw
      have h2 : stp m w ∈ Hits m := ⟨hit m w, by rw [stp_apply, min_self, at_hit hw]⟩
      have h3 : stp m (stp m w) = stp m w := by
        ext u; rw [stp_apply, h1, stp_apply, stp_apply, min_assoc, min_self]
      show ((stp m (stp m w) ∈ A ∧ stp m w ∈ Hits m) ∧ hit m (stp m w) ≤ n) ↔ (stp m w ∈ A ∧ w ∈ Hits m) ∧ hit m w ≤ n
      rw [h3, h1]
      simp only [h2, hw]
    have hH := measurableSet_Hits m
    have hsub : E n ⊆ Hits m := fun w hw => hw.1.2
    have h1 : Lev.driftLaw v c 0 (E n) = ∫⁻ w in Hits m, Φ (stp m w, pst m w) ∂Lev.driftLaw v (-c) 0 := by
      have h := tilt_flip hv c (n : ℝ≥0) (hE n)
      rw [hiff n] at h
      rw [h, ← lintegral_indicator (hE n), ← lintegral_indicator hH]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ Hits m
      · rw [indicator_of_mem hw]
        by_cases hwE : w ∈ E n
        · have hn : hit m w ≤ n := hwE.2
          simp only [Φ]
          rw [indicator_of_mem hwE, indicator_of_mem ((hmem w hw).2 hwE), Pi.one_apply, one_mul, hit_stp hw, pst_apply,
            add_tsub_cancel_of_le hn, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
        · simp only [Φ]
          rw [indicator_of_notMem hwE, indicator_of_notMem (mt (hmem w hw).1 hwE), zero_mul]
      · rw [indicator_of_notMem hw, indicator_of_notMem fun h => hw (hsub h)]
    have h2 : ∀ w, ∫⁻ y, Φ (stp m w, y) ∂Lev.driftLaw v (-c) 0 =
        (E n).indicator 1 (stp m w) * ENNReal.ofReal (Real.exp (-(2 * c / v) * m)) := by
      intro w
      have hme : Measurable fun y : HalfPath => ENNReal.ofReal (Real.exp (2 * c / v * y (n - hit m (stp m w)))) :=
        (((measurable_eval _).const_mul _).exp).ennreal_ofReal
      simp only [Φ]
      rw [lintegral_const_mul _ (hme.const_mul _), lintegral_const_mul _ hme, lintegral_exp hv, mul_one]
    rw [h1, lintegral_parts v (-c) m hΦ]
    simp only [h2]
    have hme : Measurable fun w : HalfPath => (E n).indicator (1 : HalfPath → ℝ≥0∞) (stp m w) :=
      (measurable_one.indicator (hE n)).comp (measurable_stp m)
    rw [lintegral_mul_const _ hme, mul_comm]
    congr 1
    rw [← lintegral_indicator_one (hE n), ← lintegral_indicator hH]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ Hits m
    · rw [indicator_of_mem hw]
      by_cases hwE : w ∈ E n
      · rw [indicator_of_mem hwE, indicator_of_mem ((hmem w hw).2 hwE)]; rfl
      · rw [indicator_of_notMem hwE, indicator_of_notMem (mt (hmem w hw).1 hwE)]
    · rw [indicator_of_notMem hw, indicator_of_notMem fun h => hw (hsub h)]
  have hsup : ∀ d, Lev.driftLaw v d 0 (stp m ⁻¹' A ∩ Hits m) = ⨆ n, Lev.driftLaw v d 0 (E n) := fun d => by
    rw [← hEU, hEm.measure_iUnion]
  rw [Measure.map_apply (measurable_stp m) hA, Measure.restrict_apply (measurable_stp m hA), Measure.smul_apply,
    Measure.map_apply (measurable_stp m) hA, smul_eq_mul, hsup]
  have h3 : Lev.driftLaw v (-c) 0 (stp m ⁻¹' A) = Lev.driftLaw v (-c) 0 (stp m ⁻¹' A ∩ Hits m) := by
    refine measure_congr ?_
    filter_upwards [ae_hits hv hc hm] with w hw
    exact propext ⟨fun h => ⟨h, hw⟩, fun h => h.1⟩
  rw [h3, hsup, ENNReal.mul_iSup]
  exact iSup_congr key

end MoT.S04B2
