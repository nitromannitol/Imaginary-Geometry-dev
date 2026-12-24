import IGBlueprint.Lib.N78_KmeVal
import IGBlueprint.Lib.N78_KmvUnq
import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.N78_MucTxt
import InteractingSLE.Spec.Sec7.Lemma725RefFullDil

/-!
# Node 78.1, `FlowScale`: `flowMean` does not see a dilation of the chart

The dilated run is a run of the dilated word; its mean at the time `t` and the point `a z` is the mean of the run at the time `c t` and `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mug

open IGBlueprint IGBlueprint.E3 QuantumZipper InteractingSLE
open N61_1 (wdil sdil)
open N78_Kme (expl Solves)
open InteractingSLE.Sec7.Dilation (dilPath)

local notation "QH" => QuantumZipper.H

/-! ### Dilated words -/

theorem wdil_len (k : ℝ) (w : Word) (s : Side) : ((wdil k w).atSide s).length = (w.atSide s).length := N61_1.length_atSide k w s

theorem wdil_getD (k : ℝ) (w : Word) (s : Side) (i : ℕ) :
    ((wdil k w).atSide s).getD i (0, 0) = (k * ((w.atSide s).getD i (0, 0)).1, ((w.atSide s).getD i (0, 0)).2) := by
  have h : ((0, 0) : ℝ × ℝ) = (fun p : ℝ × ℝ => (k * p.1, p.2)) (0, 0) := by simp
  cases s
  · show (w.left.map fun p : ℝ × ℝ => (k * p.1, p.2)).getD i (0, 0) = _
    rw [h, List.getD_map]; simp [Word.atSide, Side.select]
  · show (w.right.map fun p : ℝ × ℝ => (k * p.1, p.2)).getD i (0, 0) = _
    rw [h, List.getD_map]; simp [Word.atSide, Side.select]

theorem wdil_inv {k : ℝ} (hk : k ≠ 0) (w : Word) : wdil k⁻¹ (wdil k w) = w := by
  cases w
  simp [wdil, Function.comp_def, hk]

/-! ### The explicit extension -/

theorem arg_mul {k : ℝ} (hk : 0 < k) (v : ℂ) (x : ℝ) : Complex.arg ((k : ℂ) * v - ((k * x : ℝ) : ℂ)) = Complex.arg (v - (x : ℂ)) := by
  rw [Complex.ofReal_mul, ← mul_sub, Complex.arg_real_mul _ hk]

theorem expl_dil (q : ℝ) (w : Word) {k : ℝ} (hk : 0 < k) (x y : ℕ → ℝ) (v : ℂ) :
    expl q (wdil k w) (fun i => k * x i) (fun i => k * y i) ((k : ℂ) * v) = expl q w x y v := by
  have hl : (wdil k w).left.length = w.left.length := wdil_len k w .left
  have hr : (wdil k w).right.length = w.right.length := wdil_len k w .right
  have hL : ∀ i, ((wdil k w).left.getD i (0, 0)).2 = (w.left.getD i (0, 0)).2 := fun i => by
    have h := congrArg Prod.snd (wdil_getD k w .left i); exact h
  have hR : ∀ i, ((wdil k w).right.getD i (0, 0)).2 = (w.right.getD i (0, 0)).2 := fun i => by
    have h := congrArg Prod.snd (wdil_getD k w .right i); exact h
  have hm : ∀ u : ℝ, min 0 (k * u) = k * min 0 u := fun u => by rw [mul_min_of_nonneg _ _ hk.le, mul_zero]
  have hM : ∀ u : ℝ, max 0 (k * u) = k * max 0 u := fun u => by rw [mul_max_of_nonneg _ _ hk.le, mul_zero]
  unfold expl
  simp only [hl, hr, hL, hR, hm, hM, arg_mul hk, Complex.arg_real_mul _ hk]

theorem mem_dil {k : ℝ} (hk : 0 < k) (z : ℂ) : (k : ℂ) * z ∈ QH ↔ z ∈ QH := by
  show 0 < ((k : ℂ) * z).im ↔ 0 < z.im
  rw [Complex.im_ofReal_mul]
  exact mul_pos_iff_of_pos_left hk

theorem mean_dil (q : ℝ) (w : Word) {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ∈ QH) : (wdil k w).mean q ((k : ℂ) * z) = w.mean q z := by
  rw [N78_Kme.mean_eq q w hz, N78_Kme.mean_eq q _ ((mem_dil hk z).2 hz)]
  simp only [wdil_getD]
  exact expl_dil q w hk _ _ z

/-! ### The dilated run -/

variable {c : ℝ≥0}

theorem solves_dil (hc : c ≠ 0) {σ x : ℝ} {T : ℝ≥0∞} {W V : ℝ≥0 → ℝ} (h : Solves σ x T W V) :
    Solves σ ((√(c : ℝ))⁻¹ * x) (T / c) (dilPath c W) (dilPath c V) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hk : 0 < (√(c : ℝ))⁻¹ := inv_pos.2 (Sec7.Dilation.sqrt_pos_of_ne hc)
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h1 (c * t) ((Sec7.Dilation.coe_lt_div_iff hc).1 ht)
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ σ * ((√(c : ℝ))⁻¹ * V (c * t) - (√(c : ℝ))⁻¹ * W (c * t))
      rw [← mul_sub, mul_left_comm]
      exact mul_nonneg hk.le a1
    · simp only [Sec7.Dilation.dilPath_toNNReal, Sec7.Dilation.inv_dil_sub hc]
      exact Sec7.Dilation.intervalIntegrable_comp_mul hc (F := fun s => (W s.toNNReal - V s.toNNReal)⁻¹) (by rwa [NNReal.coe_mul] at a2)
    · simp only [Sec7.Dilation.dilPath_toNNReal, Sec7.Dilation.div_dil_sub hc]
      rw [Sec7.Dilation.integral_sqrt_mul_comp hc (fun s => 2 / (V s.toNNReal - W s.toNNReal)), ← NNReal.coe_mul, ← mul_add, ← a3]
      rfl
  · show (√(c : ℝ))⁻¹ * V (c * 0) = _
    rw [mul_zero, h2]
  · have e : {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < T / c ∧ dilPath c W s.toNNReal = dilPath c V s.toNNReal} =
        (fun s => (c : ℝ) * s) ⁻¹' {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < T ∧ W s.toNNReal = V s.toNNReal} := by
      ext s
      simp only [mem_ofPred_eq, mem_preimage]
      rw [Sec7.Dilation.coe_lt_div_iff hc, Sec7.Dilation.mul_toNNReal, Sec7.Dilation.dilPath_toNNReal, Sec7.Dilation.dilPath_toNNReal,
        mul_right_inj' hk.ne', mul_nonneg_iff_of_pos_left (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))]
    rw [e, Real.volume_preimage_mul_left hc', h3, mul_zero]

theorem run_dil (hc : c ≠ 0) {w : Word} {d : Curve} {a : Stage} (h : IsRunOf w d a) :
    IsRunOf (wdil (√(c : ℝ))⁻¹ w) (d.map (dilation (√(c : ℝ))⁻¹)) (sdil c a) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨N61_1.frozen_sdil hc h1, N61_1.generated_sdil hc h2, ?_, by rw [N61_1.path_sdil hc h2, h4]⟩
  rw [N78_Kme.forceFlow_iff] at h3 ⊢
  refine ⟨?_, fun s i hi => ?_⟩
  · show (√(c : ℝ))⁻¹ * a.W (c * 0) = 0
    rw [mul_zero, h3.1, mul_zero]
  · rw [wdil_len] at hi
    rw [wdil_getD]
    exact solves_dil hc (h3.2 s i hi)

/-! ### The mean of the dilated run -/

/-- The driver on the reals. -/
def rd (a : Stage) (s : ℝ) : ℝ := a.W s.toNNReal

theorem rd_dil (hc : c ≠ 0) (a : Stage) : rd (sdil c a) = Sec7.Lemma725RefFull.dilDrv (√(c : ℝ)) (rd a) := by
  funext s
  show dilPath c a.W s.toNNReal = a.W ((√(c : ℝ)) ^ 2 * s).toNNReal / √(c : ℝ)
  rw [Sec7.Dilation.dilPath_toNNReal, Real.sq_sqrt c.coe_nonneg]
  field_simp

theorem dil_pt (hc : c ≠ 0) (z : ℂ) : Sec7.Lemma725RefFull.dil (√(c : ℝ)) ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z) = z := by
  show ((√(c : ℝ) : ℝ) : ℂ) * ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z) = z
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Sec7.Dilation.sqrt_ne_zero_of_ne hc), Complex.ofReal_one, one_mul]

theorem sq_time (c t : ℝ≥0) : (√(c : ℝ)) ^ 2 * (t : ℝ) = ((c * t : ℝ≥0) : ℝ) := by
  rw [Real.sq_sqrt c.coe_nonneg, NNReal.coe_mul]

theorem hull_dil (hc : c ≠ 0) (a : Stage) (t : ℝ≥0) (z : ℂ) :
    (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z ∈ fwdHull (rd (sdil c a)) t ↔ z ∈ fwdHull (rd a) (c * t : ℝ≥0) := by
  rw [rd_dil hc]
  refine (QuantumZipper.LoewnerAlgebra.mem_fwdHull_scale_iff (rd a) (Sec7.Dilation.sqrt_pos_of_ne hc) t.coe_nonneg _).trans ?_
  rw [sq_time]
  exact iff_of_eq (congrArg (· ∈ fwdHull (rd a) _) (dil_pt hc z))

theorem map_dil (hc : c ≠ 0) (a : Stage) (t : ℝ≥0) (z : ℂ) : fwdMap (rd (sdil c a)) t ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z) =
    (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * fwdMap (rd a) (c * t : ℝ≥0) z := by
  rw [rd_dil hc, Sec7.Lemma725RefFull.fwdMap_dilDrv (Sec7.Dilation.sqrt_pos_of_ne hc) _ t.coe_nonneg, sq_time, dil_pt hc]
  rw [Complex.ofReal_inv, div_eq_inv_mul]

theorem log_dil (hc : c ≠ 0) (a : Stage) (t : ℝ≥0) (z : ℂ) : logDerivFwd (rd (sdil c a)) t ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z) =
    logDerivFwd (rd a) (c * t : ℝ≥0) z := by
  rw [rd_dil hc, Sec7.Lemma725RefFull.logDerivFwd_dilDrv (Sec7.Dilation.sqrt_pos_of_ne hc) _ t.coe_nonneg, sq_time, dil_pt hc]

theorem at_eq (q : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) {z : ℂ} (hv : fwdMap (rd a) t z ∈ QH) : runMeanAt q w a t z =
    expl q w (fun i => a.V .left i t - a.W t) (fun i => a.V .right i t - a.W t) (fwdMap (rd a) t z) - chiC q * (logDerivFwd (rd a) t z).im := by
  rw [← N78_Kme.ext_eq q w _ _ hv]
  rfl

theorem at_dil (hc : c ≠ 0) (q : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) {z : ℂ} (hv : fwdMap (rd a) (c * t : ℝ≥0) z ∈ QH) :
    runMeanAt q (wdil (√(c : ℝ))⁻¹ w) (sdil c a) t ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z) = runMeanAt q w a (c * t) z := by
  have hk : 0 < (√(c : ℝ))⁻¹ := inv_pos.2 (Sec7.Dilation.sqrt_pos_of_ne hc)
  rw [at_eq q w a _ hv, at_eq q _ _ t (by rw [map_dil hc]; exact (mem_dil hk _).2 hv), map_dil hc, log_dil hc, ← expl_dil q w hk]
  congr 2 <;> (funext i; exact (mul_sub _ _ _).symm)

theorem alive_dil (hc : c ≠ 0) (a : Stage) (z : ℂ) (t : ℝ≥0) :
    t ∈ aliveTimes (sdil c a) ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z) ↔ c * t ∈ aliveTimes a z := by
  refine or_congr (by simp [hc]) (and_congr (Sec7.Dilation.coe_lt_div_iff hc) (not_congr (hull_dil hc a t z)))

/-- The change of time as an order isomorphism of the alive times. -/
def tim (hc : c ≠ 0) (a : Stage) (z : ℂ) : aliveTimes (sdil c a) ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z) ≃o aliveTimes a z where
  toFun t := ⟨c * t, (alive_dil hc a z t).1 t.2⟩
  invFun t := ⟨c⁻¹ * t, (alive_dil hc a z _).2 (by rw [mul_inv_cancel_left₀ hc]; exact t.2)⟩
  left_inv t := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv t := Subtype.ext (mul_inv_cancel_left₀ hc _)
  map_rel_iff' := by
    intro s t
    exact mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 hc)

theorem runMean_dil (hc : c ≠ 0) (q : ℝ) (w : Word) {a : Stage} (hW : Continuous a.W) {z : ℂ} (hz : z ∈ QH) :
    runMean q (wdil (√(c : ℝ))⁻¹ w) (sdil c a) ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z) = runMean q w a z := by
  have hr : Continuous (rd a) := hW.comp continuous_real_toNNReal
  have hv : ∀ t ∈ aliveTimes a z, fwdMap (rd a) t z ∈ QH := by
    rintro t (rfl | ⟨-, ht⟩)
    · refine Ito.im_fwdMap_pos hr le_rfl ⟨hz, ?_⟩ ⟨le_rfl, le_rfl⟩
      rw [QuantumZipper.RS.fwdHull_zero_eq_empty hr]; exact fun h => h
    · exact Ito.im_fwdMap_pos hr t.coe_nonneg ⟨hz, ht⟩ ⟨t.coe_nonneg, le_rfl⟩
  have e : (fun t : aliveTimes (sdil c a) ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z) => runMeanAt q (wdil (√(c : ℝ))⁻¹ w) (sdil c a) t ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * z)) =
      (fun t : aliveTimes a z => runMeanAt q w a t z) ∘ tim hc a z := funext fun t => at_dil hc q w a t.1 (hv _ (tim hc a z t).2)
  unfold runMean limUnder
  rw [e, ← Filter.map_map, (tim hc a z).map_atTop]

/-! ### The statement -/

theorem sqrt_scale {a : ℝ} (ha : 0 < a) : ∃ c : ℝ≥0, c ≠ 0 ∧ (√(c : ℝ))⁻¹ = a := by
  refine ⟨((a ^ 2)⁻¹).toNNReal, by positivity, ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.sqrt_inv, Real.sqrt_sq ha.le, inv_inv]

theorem flowScale : N78_Muc.FlowScale := by
  intro q _ _ w _ d a ha z
  obtain ⟨c, hc, rfl⟩ := sqrt_scale ha
  have key : ∀ (w : Word) (d : Curve), (∃ b, IsRunOf w d b) →
      ∃ b, IsRunOf (wdil (√(c : ℝ))⁻¹ w) (d.map (dilation (√(c : ℝ))⁻¹)) b := fun w d ⟨b, hb⟩ => ⟨_, run_dil hc hb⟩
  by_cases hz : z ∈ QH
  · have hz' := (mem_dil ha z).2 hz
    by_cases h : ∃ b, IsRunOf w d b
    · obtain ⟨b, hb⟩ := h
      rw [flowMean_eq_runMean q w d b hb z hz, flowMean_eq_runMean q _ _ _ (run_dil hc hb) _ hz']
      exact runMean_dil hc q w hb.1.1 hz
    · have h' : ¬ ∃ b, IsRunOf (wdil (√(c : ℝ))⁻¹ w) (d.map (dilation (√(c : ℝ))⁻¹)) b := by
        rintro ⟨b, hb⟩
        obtain ⟨c', hc', e⟩ := sqrt_scale (inv_pos.2 ha)
        have h1 := run_dil hc' hb
        rw [e, N61_1.map_map_dil ha, wdil_inv ha.ne'] at h1
        exact h ⟨_, h1⟩
      unfold flowMean
      rw [ite_eq_left hz, ite_eq_left hz', dite_eq_right h, dite_eq_right h']
      exact mean_dil q w ha hz
  · unfold flowMean
    rw [ite_eq_right hz, ite_eq_right fun h => hz ((mem_dil ha z).1 h)]

end IGBlueprint.Lib.N78_Mug
