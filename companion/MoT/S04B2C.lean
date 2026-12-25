import MoT.S04B2B
import MoT.SrfLaws

/-!
# B2, part C: the motion with drift `c`, cut according to the last level `-jε` which it hits
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.S04B2

open S04L1 S04L2 QuantumZipper.Williams

/-! ## The law of the maximum -/

/-- **B2 (a)**: `n(H ≥ r) = exp (-2cr/v)`. -/
theorem maxInt_Ici {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (r : ℝ) :
    maxInt v c (Ici r) = ENNReal.ofReal (Real.exp (-(2 * c / v) * r)) := by
  have hk : 0 < 2 * c / v := by positivity
  have hint : IntegrableOn (fun m => Real.exp (-(2 * c / v) * m)) (Ioi r) := integrableOn_exp_mul_Ioi (neg_lt_zero.2 hk) r
  rw [maxInt, withDensity_apply _ measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (ae_of_all _ fun m => by positivity), integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.2 hk)]
  congr 1
  field_simp

theorem maxInt_Ico {v c : ℝ} (hv : 0 < v) (hc : 0 < c) {a b : ℝ} (hab : a ≤ b) :
    maxInt v c (Ico a b) = ENNReal.ofReal (Real.exp (-(2 * c / v) * a) - Real.exp (-(2 * c / v) * b)) := by
  have h : Ico a b = Ici a \ Ici b := by ext x; simp
  rw [h, measure_sdiff (Ici_subset_Ici.2 hab) measurableSet_Ici.nullMeasurableSet (by rw [maxInt_Ici hv hc]; exact ENNReal.ofReal_ne_top),
    maxInt_Ici hv hc, maxInt_Ici hv hc, ENNReal.ofReal_sub _ (Real.exp_pos _).le]

/-! ## Cells -/

/-- Subtract a constant from a path. -/
def sb (q : ℝ × HalfPath) : HalfPath := ⟨fun u => q.2 u - q.1, by fun_prop⟩

theorem continuous_sb : Continuous sb := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ × HalfPath) × ℝ≥0 => p.1.2 p.2 - p.1.1
  fun_prop

/-- A path from zero which hits a lower level hits the higher one before. -/
theorem hits_of_le {m m' : ℝ} (hm : 0 ≤ m) (h : m ≤ m') {w : HalfPath} (h0 : w 0 = 0) {s : ℝ≥0} (hs : w s = -m') :
    w ∈ Hits m ∧ hit m w ≤ s := by
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ s) w.continuous.continuousOn
    (show -m ∈ Icc (w s) (w 0) from ⟨by rw [hs]; linarith, by rw [h0]; linarith⟩)
  exact ⟨⟨t, ht0⟩, (csInf_le (OrderBot.bddBelow _) ht0 : hit m w ≤ t).trans ht.2⟩

/-- After the hit of `-m` the path goes on to `-(m+ε)` if and only if the later part hits `-ε`. -/
theorem hits_add {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 ≤ ε) {w : HalfPath} (h0 : w 0 = 0) :
    w ∈ Hits (m + ε) ↔ pst m w ∈ Hits ε := by
  constructor
  · rintro ⟨s, hs⟩
    have h := (hits_of_le hm (by linarith) h0 hs).2
    exact ⟨s - hit m w, by rw [pst_apply, add_tsub_cancel_of_le h, hs]; ring⟩
  · rintro ⟨s, hs⟩
    exact ⟨hit m w + s, by rw [pst_apply] at hs; linarith⟩

/-- **The motion which never hits `-ε`**: it is the motion from `ε` conditioned to survive, minus `ε`. -/
theorem lintegral_not_hits {v c ε : ℝ} (hv : 0 < v) (hc : 0 < c) (hε : 0 < ε) {G : HalfPath → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in (Hits ε)ᶜ, G y ∂Lev.driftLaw v c 0 = ENNReal.ofReal (srv v c ε) * ∫⁻ r, G (sb (ε, r)) ∂condPosFrom v c ε := by
  have hs : Measurable fun r => sb (ε, r) := (continuous_sb.comp (Continuous.prodMk_right ε)).measurable
  have hE := E1_survive (d := c) hv hc hε (G := fun r => G (sb (ε, r))) (hG.comp hs)
  rw [← hE, ← lintegral_indicator (measurableSet_Hits ε).compl, S04L1.driftLaw_eq,
    lintegral_map (hG.indicator (measurableSet_Hits ε).compl) (measurable_lin0 v c), E1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_wiener_zero] with w hw
  have h0 : lin v c 0 w 0 = 0 := by simp [lin, hw]
  have hadd : ∀ t, lin v c ε w t = lin v c 0 w t + ε := fun t => by simp only [lin, ContinuousMap.coe_mk]; ring
  have he : sb (ε, lin v c ε w) = lin v c 0 w := by ext t; show lin v c ε w t - ε = _; rw [hadd]; ring
  have hiff : lin v c 0 w ∈ (Hits ε)ᶜ ↔ lin v c ε w ∈ aliveInf := by
    constructor
    · intro h t
      by_contra ht
      have ht : lin v c 0 w t ≤ -ε := by rw [hadd] at ht; linarith
      exact h (exists_eq_of_le (w := fun u => lin v c 0 w u) (lin v c 0 w).continuous h0 hε ht)
    · rintro h ⟨t, ht⟩
      have := h t
      rw [hadd, ht] at this; linarith
  by_cases h : lin v c 0 w ∈ (Hits ε)ᶜ
  · rw [indicator_of_mem h, indicator_of_mem (hiff.1 h), he]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.2 h)]

theorem ae_drift_zero (v d : ℝ) : ∀ᵐ w ∂Lev.driftLaw v d 0, (w : HalfPath) 0 = 0 := ae_driftLaw_zero v d 0

/-- The paths from zero whose last hit level among the `-jε` is `-jε`. -/
def cellL (ε : ℝ) (j : ℕ) : Set HalfPath := ({w | w 0 = 0} ∩ Hits (j * ε)) ∩ (Hits (j * ε + ε))ᶜ

theorem measurableSet_cellL (ε : ℝ) (j : ℕ) : MeasurableSet (cellL ε j) :=
  ((measurableSet_eq_fun (measurable_eval 0) measurable_const).inter (measurableSet_Hits _)).inter (measurableSet_Hits _).compl

/-- The glued path at the level `m`, with a second part from `ε`. -/
def Gm (F : HalfPath → ℝ≥0∞) (v c ε m : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ r, F (gl (hit m w, w, sb (ε, r))) ∂condPosFrom v c ε ∂Lev.driftLaw v (-c) 0

theorem gl_stp (m : ℝ) (w y : HalfPath) : gl (hit m w, stp m w, y) = gl (hit m w, w, y) := by
  ext u
  show w (min (min u (hit m w)) (hit m w)) + _ = w (min u (hit m w)) + _
  rw [min_assoc, min_self]

/-- **One cell.** -/
theorem lintegral_cell {v c ε : ℝ} (hv : 0 < v) (hc : 0 < c) (hε : 0 < ε) (j : ℕ) {F : HalfPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w in cellL ε j, F w ∂Lev.driftLaw v c 0 = maxInt v c (Ico (j * ε) (j * ε + ε)) * Gm F v c ε (j * ε) := by
  set m : ℝ := j * ε
  have hm : 0 ≤ m := by positivity
  have hH := measurableSet_Hits m
  have hHe := (measurableSet_Hits ε).compl
  have := isProbabilityMeasure' v c ε
  have hglue : Measurable fun p : HalfPath × HalfPath => gl (hit m p.1, p.1, p.2) :=
    continuous_gl.measurable.comp (((measurable_hit m).comp measurable_fst).prodMk measurable_id)
  let Φ : HalfPath × HalfPath → ℝ≥0∞ := fun p => (Hits ε)ᶜ.indicator (fun y => F (gl (hit m p.1, p.1, y))) p.2
  have hΦ : Measurable Φ := by
    have h : Φ = (Prod.snd ⁻¹' (Hits ε)ᶜ).indicator fun p : HalfPath × HalfPath => F (gl (hit m p.1, p.1, p.2)) := by
      funext p; rfl
    rw [h]
    exact (hF.comp hglue).indicator (measurable_snd hHe)
  let Ψ : HalfPath → ℝ≥0∞ := fun s => ∫⁻ y, Φ (s, y) ∂Lev.driftLaw v c 0
  have hΨ : Measurable Ψ := hΦ.lintegral_prod_right'
  have h1 : ∫⁻ w in cellL ε j, F w ∂Lev.driftLaw v c 0 = ∫⁻ w in Hits m, Φ (stp m w, pst m w) ∂Lev.driftLaw v c 0 := by
    rw [← lintegral_indicator (measurableSet_cellL ε j), ← lintegral_indicator hH]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_drift_zero v c] with w hw0
    by_cases hw : w ∈ Hits m
    · have hiff : w ∈ cellL ε j ↔ pst m w ∈ (Hits ε)ᶜ :=
        ⟨fun h => fun h' => h.2 ((hits_add hm hε.le hw0).2 h'), fun h => ⟨⟨hw0, hw⟩, fun h' => h ((hits_add hm hε.le hw0).1 h')⟩⟩
      rw [indicator_of_mem hw]
      by_cases h : w ∈ cellL ε j
      · simp only [Φ]
        rw [indicator_of_mem h, indicator_of_mem (hiff.1 h), hit_stp hw, gl_parts hw]
      · simp only [Φ]
        rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.2 h)]
    · rw [indicator_of_notMem hw, indicator_of_notMem fun h => hw h.1.2]
  have h2 : ∀ s, Ψ s = ENNReal.ofReal (srv v c ε) * ∫⁻ r, F (gl (hit m s, s, sb (ε, r))) ∂condPosFrom v c ε := by
    intro s
    have hG : Measurable fun y => F (gl (hit m s, s, y)) := (hF.comp hglue).comp measurable_prodMk_left
    rw [← lintegral_not_hits hv hc hε hG, ← lintegral_indicator hHe]
  have hinner : Measurable fun w => ∫⁻ r, F (gl (hit m w, w, sb (ε, r))) ∂condPosFrom v c ε := by
    have h : Measurable fun p : HalfPath × HalfPath => F (gl (hit m p.1, p.1, sb (ε, p.2))) :=
      (hF.comp hglue).comp (measurable_fst.prodMk ((continuous_sb.comp (Continuous.prodMk_right ε)).measurable.comp measurable_snd))
    exact h.lintegral_prod_right'
  have h3 : ∫⁻ w, Ψ (stp m w) ∂Lev.driftLaw v (-c) 0 = ENNReal.ofReal (srv v c ε) * Gm F v c ε m := by
    rw [Gm, ← lintegral_const_mul _ hinner]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_hits hv hc.le hm] with w hw
    rw [h2, hit_stp hw]
    simp only [gl_stp]
  rw [h1, lintegral_parts v c m hΦ]
  change ∫⁻ w in Hits m, Ψ (stp m w) ∂Lev.driftLaw v c 0 = _
  rw [← lintegral_map hΨ (measurable_stp m), map_stp hv hc.le hm, lintegral_smul_measure, lintegral_map hΨ (measurable_stp m), h3,
    maxInt_Ico hv hc (by linarith), smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have e : Real.exp (-(2 * c / v) * m) * srv v c ε = Real.exp (-(2 * c / v) * m) - Real.exp (-(2 * c / v) * (m + ε)) := by
    rw [srv, mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [e]

/-- Almost every path is in one cell. -/
theorem ae_cells {v c ε : ℝ} (hv : 0 < v) (hc : 0 < c) (hε : 0 < ε) : ∀ᵐ w ∂Lev.driftLaw v c 0, w ∈ ⋃ j, cellL ε j := by
  have hP : ∀ j : ℕ, Lev.driftLaw v c 0 (Hits (j * ε)) = ENNReal.ofReal (Real.exp (-(2 * c / v) * (j * ε))) := by
    intro j
    have h := congrArg (fun μ => μ univ) (map_stp (m := j * ε) hv hc.le (by positivity))
    simpa [Measure.map_apply (measurable_stp _)] using h
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp (-(2 * c / v) * (j * ε)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
    have h1 : Tendsto (fun j : ℕ => (j : ℝ) * ε) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hε
    exact h1.const_mul_atTop_of_neg (neg_lt_zero.2 (by positivity))
  have h0 : Lev.driftLaw v c 0 (⋂ j : ℕ, Hits (j * ε)) = 0 :=
    le_antisymm (ge_of_tendsto' hlim fun j => (measure_mono (iInter_subset _ j)).trans (hP j).le) zero_le
  filter_upwards [ae_drift_zero v c, measure_eq_zero_iff_ae_notMem.1 h0] with w hw0 hw
  classical
  have hex : ∃ j : ℕ, w ∉ Hits (j * ε) := by simpa using hw
  have hz : Nat.find hex ≠ 0 := fun h => Nat.find_spec hex (by rw [h]; exact ⟨0, by simp [hw0]⟩)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hz
  refine mem_iUnion.2 ⟨i, ⟨hw0, ?_⟩, ?_⟩
  · exact not_not.1 (Nat.find_min hex (by omega))
  · have h := Nat.find_spec hex
    rw [hi] at h
    intro h'
    exact h (by convert h' using 1; push_cast; ring)

theorem disjoint_cells {ε : ℝ} (hε : 0 < ε) : Pairwise (Function.onFun Disjoint (cellL ε)) := by
  have h : ∀ i j : ℕ, i < j → Disjoint (cellL ε i) (cellL ε j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun w hi hj => hi.2 ?_
    obtain ⟨s, hs⟩ := hj.1.2
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact (hits_of_le (by positivity) (by nlinarith) hj.1.1 hs).1
  intro i j hij
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h i j h'
  · exact (h j i h').symm

/-- **The grid identity**: the level `m` has the law of the maximum, and the path is glued at the hit of the grid point below `m`. -/
theorem lintegral_grid {v c ε : ℝ} (hv : 0 < v) (hc : 0 < c) (hε : 0 < ε) {F : HalfPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂Lev.driftLaw v c 0 = ∫⁻ m in Ici 0, Gm F v c ε (⌊m / ε⌋₊ * ε) ∂maxInt v c := by
  have hU : Ici (0 : ℝ) = ⋃ j : ℕ, Ico ((j : ℝ) * ε) (j * ε + ε) := by
    ext m
    simp only [mem_Ici, mem_iUnion, mem_Ico]
    constructor
    · intro hm
      refine ⟨⌊m / ε⌋₊, (le_div_iff₀ hε).1 (Nat.floor_le (by positivity)), ?_⟩
      have := (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one (m / ε))
      linarith
    · rintro ⟨j, h1, -⟩
      exact le_trans (by positivity) h1
  have hfl : ∀ (j : ℕ), ∀ m ∈ Ico ((j : ℝ) * ε) (j * ε + ε), ⌊m / ε⌋₊ = j := by
    intro j m hm
    have h0 : 0 ≤ m := le_trans (by positivity) hm.1
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨(le_div_iff₀ hε).2 hm.1, (div_lt_iff₀ hε).2 (by linarith [hm.2])⟩
  have hd : Pairwise (Function.onFun Disjoint fun j : ℕ => Ico ((j : ℝ) * ε) (j * ε + ε)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun m hi hj => hij ?_
    rw [← hfl i m hi, hfl j m hj]
  have h1 : ∫⁻ w, F w ∂Lev.driftLaw v c 0 = ∫⁻ w in ⋃ j, cellL ε j, F w ∂Lev.driftLaw v c 0 := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_cells hv hc hε)]
  rw [hU, lintegral_iUnion (fun j => measurableSet_Ico) hd, h1, lintegral_iUnion (measurableSet_cellL ε) (disjoint_cells hε)]
  refine tsum_congr fun j => ?_
  rw [lintegral_cell hv hc hε j hF, setLIntegral_congr_fun measurableSet_Ico (g := fun _ => Gm F v c ε (j * ε)) fun m hm => by
    simp only [hfl j m hm], setLIntegral_const, mul_comm]

end MoT.S04B2
