import MoT.S04L1K

/-!
# L1, part L: for `d > 0` the motion after its last zero is `R^{v,d}`

Let `T_n` be the first point of the grid `2^{-n} ℕ` after the last zero `L`. On `T_n = t` the path from `t` on is, given the past, the motion
from `X_t` conditioned to survive, so it is `R^{v,d}` started at `X_t`. Now `T_n → L`, `X_{T_n} → 0`, and the law is continuous in the
starting point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.S04L1

/-- The expectation of `F` for `R^{v,d}` started at `x`. -/
def phi (v d : ℝ) (F : HalfPath →ᵇ ℝ≥0) (x : ℝ) : ℝ≥0∞ := ∫⁻ w, F w ∂condPosFrom v d x

theorem continuous_phi (v d : ℝ) (F : HalfPath →ᵇ ℝ≥0) : Continuous (phi v d F) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h : Tendsto (fun x => pm v (d, x)) (𝓝 x) (𝓝 (pm v (d, x))) :=
    ((continuous_pm v).comp (by fun_prop : Continuous fun x : ℝ => (d, x))).tendsto x
  exact ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 h F

theorem measurable_coeF (F : HalfPath →ᵇ ℝ≥0) : Measurable fun w => (F w : ℝ≥0∞) :=
  F.continuous.measurable.coe_nnreal_ennreal

theorem F_le (F : HalfPath →ᵇ ℝ≥0) (w : HalfPath) : (F w : ℝ≥0∞) ≤ (nndist F 0 : ℝ≥0∞) := by
  have h := F.dist_coe_le_dist (g := 0) w
  rw [← coe_nndist, ← coe_nndist, NNReal.coe_le_coe] at h
  have h2 : nndist (F w) ((0 : HalfPath →ᵇ ℝ≥0) w) = F w := by
    apply NNReal.eq
    rw [coe_nndist, NNReal.dist_eq]
    simp
  rw [h2] at h
  exact_mod_cast h

theorem phi_le (v d : ℝ) (F : HalfPath →ᵇ ℝ≥0) (x : ℝ) : phi v d F x ≤ (nndist F 0 : ℝ≥0∞) := by
  have := isProbabilityMeasure' v d x
  refine (lintegral_mono fun w => F_le F w).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- On survival, `F` of the path and `phi` of the starting point have the same expectation. -/
theorem E1_phi {v d : ℝ} (hv : 0 < v) (hd : 0 < d) (F : HalfPath →ᵇ ℝ≥0) (z : ℝ) :
    E1 v d z (aliveInf.indicator fun w => (F w : ℝ≥0∞)) = E1 v d z (aliveInf.indicator fun _ => phi v d F z) := by
  rcases lt_or_ge 0 z with hz | hz
  · have := isProbabilityMeasure' v d z
    rw [E1_survive hv hd hz (measurable_coeF F), E1_survive hv hd hz measurable_const, lintegral_const, measure_univ, mul_one]
    rfl
  · unfold E1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_wiener_zero] with w hw
    have : lin v d z w ∉ aliveInf := fun h => by
      have := h 0
      simp only [lin, ContinuousMap.coe_mk, hw] at this
      simp at this
      linarith
    rw [indicator_of_notMem this, indicator_of_notMem this]

/-- The step of the grid of order `n`. -/
def gr (n : ℕ) : ℝ≥0 := (2 ^ n)⁻¹

/-- The path is positive from `(k+1) δ` on, but not on all of `[k δ, (k+1) δ]`: the last zero is in `[k δ, (k+1) δ)`. -/
def cell (δ : ℝ≥0) (k : ℕ) : Set HalfPath :=
  {w | shiftPath (k * δ) w ∉ alive δ ∧ shiftPath ((k + 1) * δ) w ∈ aliveInf}

theorem stop_shift {δ : ℝ≥0} (k : ℕ) (w : HalfPath) :
    shiftPath (k * δ) (stopPath ((k + 1) * δ) w) ∈ alive δ ↔ shiftPath (k * δ) w ∈ alive δ := by
  refine forall₂_congr fun s hs => ?_
  have : (k : ℝ≥0) * δ + s ≤ (k + 1) * δ := by rw [add_mul, one_mul]; gcongr
  simp [shiftPath, stopPath, min_eq_left this]

theorem measurableSet_cell (δ : ℝ≥0) (k : ℕ) : MeasurableSet (cell δ k) :=
  (measurable_shiftPath _ (measurableSet_alive δ)).compl.inter (measurable_shiftPath _ measurableSet_aliveInf)

/-- The identity on one cell. -/
theorem E1_cell {v d : ℝ} (hv : 0 < v) (hd : 0 < d) (F : HalfPath →ᵇ ℝ≥0) (δ : ℝ≥0) (k : ℕ) :
    E1 v d 0 ((cell δ k).indicator fun w => (F (shiftPath ((k + 1) * δ) w) : ℝ≥0∞)) =
      E1 v d 0 ((cell δ k).indicator fun w => phi v d F (w ((k + 1) * δ))) := by
  set t : ℝ≥0 := (k + 1) * δ with ht
  set D : Set HalfPath := (shiftPath (k * δ) ⁻¹' alive δ)ᶜ with hD
  have hDm : MeasurableSet D := (measurable_shiftPath _ (measurableSet_alive δ)).compl
  have hst : ∀ w : HalfPath, stopPath t w t = w t := fun w => by simp [stopPath]
  have key : ∀ H : ℝ × HalfPath → ℝ≥0∞, Measurable H →
      E1 v d 0 ((cell δ k).indicator fun w => H (w t, shiftPath t w)) =
        E1 v d 0 fun w => D.indicator (fun w => E1 v d (w t) (aliveInf.indicator fun w' => H (w t, w'))) w := by
    intro H hH
    let G : HalfPath × HalfPath → ℝ≥0∞ := (D ×ˢ aliveInf).indicator fun p => H (p.1 t, p.2)
    have hG : Measurable G := (hH.comp (((measurable_eval t).comp measurable_fst).prodMk measurable_snd)).indicator
      (hDm.prod measurableSet_aliveInf)
    have hin : ∀ p ∈ D ×ˢ aliveInf, G p = H (p.1 t, p.2) := fun p hp => indicator_of_mem hp _
    have hout : ∀ p ∉ D ×ˢ aliveInf, G p = 0 := fun p hp => indicator_of_notMem hp _
    have hsD : ∀ w : HalfPath, stopPath t w ∈ D ↔ w ∈ D := fun w => not_congr (stop_shift k w)
    have h := E1_markov v d 0 t hG
    have h1 : ∀ w, G (stopPath t w, shiftPath t w) = (cell δ k).indicator (fun w => H (w t, shiftPath t w)) w := by
      intro w
      by_cases hw : w ∈ cell δ k
      · rw [indicator_of_mem hw, hin _ ⟨(hsD w).2 hw.1, hw.2⟩]
        simp only [hst]
      · rw [indicator_of_notMem hw]
        exact hout _ fun h => hw ⟨(hsD w).1 h.1, h.2⟩
    have h2 : ∀ w : HalfPath, (E1 v d (w t) fun w' => G (stopPath t w, w')) =
        D.indicator (fun w => E1 v d (w t) (aliveInf.indicator fun w' => H (w t, w'))) w := by
      intro w
      by_cases hw : w ∈ D
      · rw [indicator_of_mem hw]
        congr 1; funext w'
        by_cases hw' : w' ∈ aliveInf
        · rw [indicator_of_mem hw', hin _ ⟨(hsD w).2 hw, hw'⟩]
          simp only [hst]
        · rw [indicator_of_notMem hw']
          exact hout _ fun h => hw' h.2
      · rw [indicator_of_notMem hw]
        have : (fun w' => G (stopPath t w, w')) = fun _ => 0 := by
          funext w'
          exact hout _ fun h => hw ((hsD w).1 h.1)
        rw [this, E1, lintegral_zero]
    simp only [h1, h2] at h
    exact h
  have e1 := key (fun p => (F p.2 : ℝ≥0∞)) ((measurable_coeF F).comp measurable_snd)
  have e2 := key (fun p => phi v d F p.1) ((continuous_phi v d F).measurable.comp measurable_fst)
  dsimp only at e1 e2
  rw [e1, e2]
  simp only [E1_phi hv hd F]

/-! ## The last zero -/

/-- What holds for almost every path: it starts at zero and is finally positive. -/
def Fin0 (w : HalfPath) : Prop := w 0 = 0 ∧ ∃ T : ℝ≥0, ∀ t, T ≤ t → 0 < w t

theorem ae_Fin0 {v d : ℝ} (hd : 0 < d) : ∀ᵐ w ∂Lev.wiener, Fin0 (lin v d 0 w) := by
  filter_upwards [ae_wiener_zero, QuantumZipper.Williams.ae_eventually_gt goodBM (σ := √v) hd 0] with w h0 h1
  refine ⟨by simp [lin, h0], ?_⟩
  obtain ⟨T, hT⟩ := h1
  refine ⟨T, fun t ht => ?_⟩
  have := hT t ht
  simp only [QuantumZipper.Williams.dpath, h0, sub_zero] at this
  simpa [lin] using this

theorem lastVisit_spec {w : HalfPath} (hw : Fin0 w) :
    w (Lev.lastVisit w 0) = 0 ∧ ∀ t, Lev.lastVisit w 0 < t → 0 < w t := by
  obtain ⟨h0, T, hT⟩ := hw
  have hne : {t | w t = 0}.Nonempty := ⟨0, h0⟩
  have hbd : BddAbove {t | w t = 0} := ⟨T, fun t ht => by
    by_contra h
    exact (hT t (not_le.1 h).le).ne' ht⟩
  have hcl : IsClosed {t | w t = 0} := isClosed_eq w.continuous continuous_const
  refine ⟨hcl.csSup_mem hne hbd, fun t ht => ?_⟩
  by_contra hneg
  have hTt : t ≤ T := by
    by_contra h
    exact hneg (hT t (not_le.1 h).le)
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hTt w.continuous.continuousOn ⟨not_lt.1 hneg, (hT T le_rfl).le⟩
  exact absurd (le_csSup hbd (show s ∈ {t | w t = 0} from hs0)) (not_le.2 (ht.trans_le hs.1))

/-- The index of the cell of the last zero. -/
def idx (n : ℕ) (w : HalfPath) : ℕ := ⌊Lev.lastVisit w 0 / gr n⌋₊

theorem gr_pos (n : ℕ) : 0 < gr n := by unfold gr; positivity

theorem idx_spec (n : ℕ) (w : HalfPath) :
    (idx n w : ℝ≥0) * gr n ≤ Lev.lastVisit w 0 ∧ Lev.lastVisit w 0 < (idx n w + 1) * gr n :=
  ⟨(le_div_iff₀ (gr_pos n)).1 (Nat.floor_le zero_le), (div_lt_iff₀ (gr_pos n)).1 (Nat.lt_floor_add_one _)⟩

theorem mem_cell_iff {w : HalfPath} (hw : Fin0 w) (n k : ℕ) : w ∈ cell (gr n) k ↔ k = idx n w := by
  obtain ⟨h1, h2⟩ := lastVisit_spec hw
  obtain ⟨h3, h4⟩ := idx_spec n w
  set L := Lev.lastVisit w 0
  constructor
  · rintro ⟨ha, hb⟩
    have h5 : L < (k + 1) * gr n := by
      by_contra h
      have := hb (L - (k + 1) * gr n)
      simp only [shiftPath, ContinuousMap.coe_mk, add_tsub_cancel_of_le (not_lt.1 h), h1] at this
      exact lt_irrefl _ this
    have h6 : (k : ℝ≥0) * gr n ≤ L := by
      by_contra h
      exact ha fun s _ => h2 _ ((not_le.1 h).trans_le le_self_add)
    have h7 : (k : ℝ≥0) < idx n w + 1 := lt_of_mul_lt_mul_right (h6.trans_lt h4) (gr_pos n).le
    have h8 : (idx n w : ℝ≥0) < k + 1 := lt_of_mul_lt_mul_right (h3.trans_lt h5) (gr_pos n).le
    have h9 : k < idx n w + 1 := by exact_mod_cast h7
    have h10 : idx n w < k + 1 := by exact_mod_cast h8
    omega
  · rintro rfl
    refine ⟨fun h => ?_, fun s => h2 _ (h4.trans_le le_self_add)⟩
    have h5 : L - idx n w * gr n ≤ gr n := by
      rw [tsub_le_iff_left]
      calc L ≤ _ := h4.le
        _ = _ := by ring
    have := h _ h5
    simp only [shiftPath, ContinuousMap.coe_mk, add_tsub_cancel_of_le h3, h1] at this
    exact lt_irrefl _ this

/-- The grid point after the last zero. -/
def nxt (n : ℕ) (w : HalfPath) : ℝ≥0 := (idx n w + 1) * gr n

theorem tendsto_nxt (w : HalfPath) : Tendsto (fun n => nxt n w) atTop (𝓝 (Lev.lastVisit w 0)) := by
  have hg : Tendsto gr atTop (𝓝 0) := by
    have h : gr = fun n => (2⁻¹ : ℝ≥0) ^ n := by funext n; simp [gr]
    rw [h]
    exact NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  have h2 : Tendsto (fun n => Lev.lastVisit w 0 + gr n) atTop (𝓝 (Lev.lastVisit w 0)) := by
    simpa using hg.const_add (Lev.lastVisit w 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => (idx_spec n w).2.le) fun n => ?_
  have := (idx_spec n w).1
  simp only [nxt, add_mul, one_mul]
  gcongr

theorem lintegral_cells {v d : ℝ} (hd : 0 < d) (n : ℕ) {H : ℕ → HalfPath → ℝ≥0∞} (hH : ∀ k, Measurable (H k)) :
    E1 v d 0 (fun w => H (idx n w) w) = ∑' k, E1 v d 0 ((cell (gr n) k).indicator (H k)) := by
  unfold E1
  have hm : ∀ k, Measurable fun w => (cell (gr n) k).indicator (H k) (lin v d 0 w) := fun k =>
    ((hH k).indicator (measurableSet_cell _ k)).comp (measurable_lin_right v d 0)
  rw [← lintegral_tsum fun k => (hm k).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_Fin0 (v := v) hd] with w hw
  rw [tsum_eq_single (idx n (lin v d 0 w)) fun k hk => indicator_of_notMem (fun h => hk ((mem_cell_iff hw n k).1 h)) _,
    indicator_of_mem ((mem_cell_iff hw n _).2 rfl)]

/-- The identity on the grid. -/
theorem E1_grid {v d : ℝ} (hv : 0 < v) (hd : 0 < d) (F : HalfPath →ᵇ ℝ≥0) (n : ℕ) :
    E1 v d 0 (fun w => (F (shiftPath (nxt n w) w) : ℝ≥0∞)) = E1 v d 0 fun w => phi v d F (w (nxt n w)) := by
  have h1 := lintegral_cells (v := v) hd n (H := fun k w => (F (shiftPath ((k + 1) * gr n) w) : ℝ≥0∞))
    fun k => (measurable_coeF F).comp (measurable_shiftPath _)
  have h2 := lintegral_cells (v := v) hd n (H := fun k w => phi v d F (w ((k + 1) * gr n)))
    fun k => (continuous_phi v d F).measurable.comp (measurable_eval _)
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact tsum_congr fun k => E1_cell hv hd F (gr n) k

theorem continuous_shift2 : Continuous fun p : ℝ≥0 × HalfPath => shiftPath p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have : Continuous fun q : (ℝ≥0 × HalfPath) × ℝ≥0 => q.1.2 (q.1.1 + q.2) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk ((continuous_fst.comp continuous_fst).add continuous_snd))
  exact this

theorem measurable_lastVisit (v d y : ℝ) : Measurable fun w => Lev.lastVisit (lin v d y w) 0 :=
  QuantumZipper.Williams.measurable_lastPass (f := fun w t => lin v d y w t) (fun w => (lin v d y w).continuous)
    fun t => (measurable_eval t).comp (measurable_lin_right v d y)

theorem measurable_nxt (v d y : ℝ) (n : ℕ) : Measurable fun w => nxt n (lin v d y w) := by
  have h : Measurable fun w => idx n (lin v d y w) := Nat.measurable_floor.comp ((measurable_lastVisit v d y).div_const _)
  have h2 : Measurable fun w => ((idx n (lin v d y w) : ℕ) : ℝ≥0) := (measurable_from_top (f := fun k : ℕ => (k : ℝ≥0))).comp h
  exact (h2.add_const 1).mul_const _

theorem measurable_shift_at {v d y : ℝ} {T : HalfPath → ℝ≥0} (hT : Measurable T) :
    Measurable fun w => shiftPath (T w) (lin v d y w) :=
  continuous_shift2.measurable.comp (hT.prodMk (measurable_lin_right v d y))

theorem map_after_lastZero' {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    (Lev.driftLaw v d 0).map (fun w : HalfPath => shiftPath (Lev.lastVisit w 0) w) = condPosFrom v d 0 := by
  have hm := measurable_shift_at (v := v) (d := d) (y := 0) (measurable_lastVisit v d 0)
  have hT : Measurable fun w : HalfPath => Lev.lastVisit w 0 :=
    QuantumZipper.Williams.measurable_lastPass (f := fun (w : HalfPath) t => w t) (fun w => w.continuous) measurable_eval
  have hsh : Measurable fun w : HalfPath => shiftPath (Lev.lastVisit w 0) w := continuous_shift2.measurable.comp (hT.prodMk measurable_id)
  rw [driftLaw_eq, Measure.map_map hsh (measurable_lin_right v d 0)]
  have := isProbabilityMeasure' v d 0
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun F => ?_
  have hC : ∫⁻ _, (nndist F 0 : ℝ≥0∞) ∂Lev.wiener ≠ ∞ := by simp
  have hmc : Measurable ((fun w : HalfPath => shiftPath (Lev.lastVisit w 0) w) ∘ lin v d 0) := hm
  rw [lintegral_map (measurable_coeF F) hmc]
  have l1 : Tendsto (fun n => E1 v d 0 fun w => (F (shiftPath (nxt n w) w) : ℝ≥0∞)) atTop
      (𝓝 (∫⁻ w, (F (shiftPath (Lev.lastVisit (lin v d 0 w) 0) (lin v d 0 w)) : ℝ≥0∞) ∂Lev.wiener)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist F 0 : ℝ≥0∞))
      (fun n => (measurable_coeF F).comp (measurable_shift_at (measurable_nxt v d 0 n))) (fun n => ae_of_all _ fun w => F_le F _) hC
      (ae_of_all _ fun w => ?_)
    have h1 : Tendsto (fun n => shiftPath (nxt n (lin v d 0 w)) (lin v d 0 w)) atTop
        (𝓝 (shiftPath (Lev.lastVisit (lin v d 0 w) 0) (lin v d 0 w))) :=
      (continuous_shift2.tendsto (Lev.lastVisit (lin v d 0 w) 0, lin v d 0 w)).comp
        ((tendsto_nxt (lin v d 0 w)).prodMk_nhds tendsto_const_nhds)
    exact ENNReal.tendsto_coe.2 ((F.continuous.tendsto _).comp h1)
  have l2 : Tendsto (fun n => E1 v d 0 fun w => phi v d F (w (nxt n w))) atTop (𝓝 (∫⁻ _, phi v d F 0 ∂Lev.wiener)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist F 0 : ℝ≥0∞)) (fun n => ?_)
      (fun n => ae_of_all _ fun w => phi_le v d F _) hC ?_
    · have h : Measurable fun w => lin v d 0 w (nxt n (lin v d 0 w)) :=
        measurable_eval_path.comp ((measurable_lin_right v d 0).prodMk (measurable_nxt v d 0 n))
      exact (continuous_phi v d F).measurable.comp h
    · filter_upwards [ae_Fin0 (v := v) hd] with w hw
      have h1 := ((lin v d 0 w).continuous.tendsto _).comp (tendsto_nxt (lin v d 0 w))
      rw [(lastVisit_spec hw).1] at h1
      exact ((continuous_phi v d F).tendsto 0).comp h1
  simp only [E1_grid hv hd F] at l1
  have h := tendsto_nhds_unique l1 l2
  rw [lintegral_const, measure_univ, mul_one] at h
  exact h

end MoT.S04L1
