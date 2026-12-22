import IGBlueprint.Lib.N11_1RepConvMk
import IGBlueprint.Lib.N11_1RepConvVal
import IGBlueprint.Lib.N11_1FinMean

/-! # Node 11.1, `Conv`, part (4): the active means near a free point of the line -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Classical
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap logDerivFwd)

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N4_1Diff (activeMean mean_reword_eq)

variable {w : Word} {a : Stage} {T : ℝ≥0∞} {k : ℝ}

theorem comb_close (k : ℝ) (w : Word) : ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (A0 A0' : ℝ) (AL AL' : Fin w.left.length → ℝ)
    (AR AR' : Fin w.right.length → ℝ), |A0 - A0'| ≤ ε → (∀ i, |AL i - AL' i| ≤ ε) → (∀ i, |AR i - AR' i| ≤ ε) →
    |comb k w A0 AL AR - comb k w A0' AL' AR'| ≤ C * ε := by
  obtain ⟨c, c0, cL, cR, h⟩ := comb_lin k w
  refine ⟨|c0| + ∑ i, |cL i| + ∑ i, |cR i|, by positivity, fun ε A0 A0' AL AL' AR AR' h0 hL hR => ?_⟩
  have e : comb k w A0 AL AR - comb k w A0' AL' AR' =
      c0 * (A0 - A0') + ∑ i, cL i * (AL i - AL' i) + ∑ i, cR i * (AR i - AR' i) := by
    simp only [h, mul_sub, Finset.sum_sub_distrib]; ring
  have hs : ∀ {n : ℕ} (c B : Fin n → ℝ), (∀ i, |B i| ≤ ε) → |∑ i, c i * B i| ≤ (∑ i, |c i|) * ε := fun c B hB => by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)
  rw [e, add_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ (hs _ _ hL))) (hs _ _ hR))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)

/-- The angles and the lift at `z` after the time `s` are within `ε` of the initial ones. -/
structure Close (w : Word) (W : ℝ → ℝ) (s : ℝ) (z : ℂ) (ε : ℝ) : Prop where
  tip : |(fwdMap W s z).arg - z.arg| ≤ ε
  left : ∀ i, |(fwdMap W s z - ((-rightImg (fun s => -W s) (-w.xL i) s - W s : ℝ) : ℂ)).arg - (z - (w.xL i : ℝ)).arg| ≤ ε
  right : ∀ j, |(fwdMap W s z - ((rightImg W (w.xR j) s - W s : ℝ) : ℂ)).arg - (z - (w.xR j : ℝ)).arg| ≤ ε
  lift : |(logDerivFwd W s z).im| ≤ ε

theorem driver_cont (ha : Fine w a) : Continuous a.toDrive.realDriver := ha.traced.frozen.1.comp continuous_real_toNNReal

theorem driver_zero (ha : Fine w a) : a.toDrive.realDriver 0 = 0 := by
  show a.W (Real.toNNReal 0) = 0
  rw [Real.toNNReal_zero]; exact ha.traced.zero

theorem mean_close (k : ℝ) (w : Word) (ho : w.ordered) : ∃ C, 0 < C ∧ ∀ (a : Stage) (s : ℝ≥0) (z : ℂ) (ε : ℝ), Fine w a →
    (s : ℝ≥0∞) < a.life → z ∈ H → z ∉ a.toDrive.hull s → Close w a.toDrive.realDriver s z ε →
    |activeMean k w a s z - w.mean k z| ≤ C * ε := by
  obtain ⟨C, hC, h⟩ := comb_close k w
  refine ⟨C + |QuantumZipper.chiC k| + 1, by positivity, fun a s z ε ha hs hz hzs hc => ?_⟩
  have hW := driver_cont ha
  have hε : 0 ≤ ε := (abs_nonneg _).trans hc.tip
  have h6 : ∀ s : ℝ≥0, a.toDrive.realDriver s = a.W s := fun s => by simp [Drive.realDriver]
  have e0 : w.mean k z = comb k w z.arg (fun i => (z - (w.xL i : ℝ)).arg) fun j => (z - (w.xR j : ℝ)).arg := by
    have h1 := mean_reword_eq k w a 0 hz
    rw [reword_zero ha] at h1
    rw [h1, comb]
    simp only [ha.traced.left, ha.traced.right, ha.traced.zero, sub_zero, min_eq_right (ho.2.1 _), max_eq_right (ho.2.2.2 _)]
  have e1 : (a.reword w s).mean k (a.toDrive.centered s z) = comb k w (fwdMap a.toDrive.realDriver s z).arg
      (fun i => (fwdMap a.toDrive.realDriver s z -
        ((-rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s - a.toDrive.realDriver s : ℝ) : ℂ)).arg)
      fun j => (fwdMap a.toDrive.realDriver s z - ((rightImg a.toDrive.realDriver (w.xR j) s - a.toDrive.realDriver s : ℝ) : ℂ)).arg := by
    rw [mean_reword_eq k w a s (N4_1Diff.im_centered_pos ha.traced.frozen.1 hz hzs), comb]
    have hl : ∀ i, min 0 (a.toDrive.left w i s - a.W s) =
        -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s - a.toDrive.realDriver s := fun i => by
      have h5 : -a.toDrive.realDriver s ≤ rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s := (Sec5.Aux61Cpt.le_rightImg_zero hW.neg s.coe_nonneg).trans
        (rightImg_mono_index hW.neg s.coe_nonneg (neg_nonneg.2 (ho.2.1 i)))
      rw [N42_1Fin.left_img ha.traced.frozen.1 ha.traced.transports hs i, ← h6, min_eq_right (by linarith)]
    have hr : ∀ j, max 0 (a.toDrive.right w j s - a.W s) = rightImg a.toDrive.realDriver (w.xR j) s - a.toDrive.realDriver s := fun j => by
      have h5 := le_rightImg hW (w.xR j) s.coe_nonneg
      rw [N42_1Fin.right_img ha.traced.frozen.1 ha.traced.zero ha.traced.transports hs j, ← h6, max_eq_right (by linarith)]
    simp only [hl, hr]
    rfl
  have h1 := h ε _ _ _ _ _ _ hc.tip hc.left hc.right
  have h2 : activeMean k w a s z - w.mean k z = ((a.reword w s).mean k (a.toDrive.centered s z) - w.mean k z) -
      QuantumZipper.chiC k * (logDerivFwd a.toDrive.realDriver s z).im := by
    unfold activeMean couplingMean
    show (a.reword w s).mean k (a.toDrive.centered s z) - _ - _ = _
    ring
  rw [h2, e1, e0]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h3 := mul_le_mul_of_nonneg_left hc.lift (abs_nonneg (QuantumZipper.chiC k))
  nlinarith

/-- A ball around a free point. -/
theorem free_ball (ha : Fine w a) (hT : T ≤ a.life) {x : ℝ} (hx : pt x ∉ (cutE a T).trace) : ∃ r > 0,
    (0 : ℂ) ∉ ball (x : ℂ) r ∧ ball (x : ℂ) r ∩ H ⊆ off (cutE a T) ∧ ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → ∀ z ∈ ball (x : ℂ) r ∩ H,
      z ∉ a.toDrive.hull s → Free₀ a.toDrive.realDriver s x r := by
  have h1 : IsClosed (pt ⁻¹' (cutE a T).trace) := (N19_2.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe
  obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 h1.isOpen_compl (x : ℂ) hx
  have h3 : ball (x : ℂ) r ∩ H ⊆ off (cutE a T) := fun z hz => ⟨hz.2, h2 hz.1⟩
  refine ⟨r, hr, fun h => h2 h ((pt_mem_cut ha hT 0).2 ⟨0, by simp, ha.traced.generated.1.1⟩), h3, fun s hs z hz hzs => ?_⟩
  refine ⟨driver_cont ha, driver_zero ha, s.coe_nonneg, ?_⟩
  have hK : IsPreconnected (ball (x : ℂ) r ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have h4 := N11_1FinRec.disj ha.traced.generated hK (hs.trans_le hT) (fun y hy => ⟨hy.2, ?_⟩) hz hzs
  · exact Set.disjoint_left.2 fun y hy hys => Set.disjoint_left.1 h4 ⟨hy, hys.1⟩ hys
  · rintro ⟨t, ht, e⟩
    exact ((mem_off ha hT y).1 (h3 hy)).2 t ((ENNReal.coe_le_coe.2 ht.2).trans hs.le) e

theorem close_near (hw : w.ordered) {x r ε : ℝ} (hr : 0 < r) (h00 : (0 : ℂ) ∉ ball (x : ℂ) r) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), ∀ (W : ℝ → ℝ) (s : ℝ), Free₀ W s x r → Close w W s z ε := by
  set θ := min (1 / 2) (ε / 2)
  have hθ : 0 < θ := lt_min (by norm_num) (half_pos hε)
  filter_upwards [near_tip hr h00 hε, eventually_all.2 fun i => near_left hr h00 (hw.2.1 i) hε,
    eventually_all.2 fun j => near_right hr h00 (hw.2.2.2 j) hε, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) (rad_pos (half_pos hr) hθ))] with z h1 h2 h3 h4 h5 W s h
  refine ⟨h1 W s h, fun i => h2 i W s h, fun j => h3 j W s h, (near_log hr h00 hθ (min_le_left _ _) h h5 h4).trans ?_⟩
  have : θ ≤ ε / 2 := min_le_right _ _
  linarith

theorem calm : Calm := by
  intro k w a T hk hw ha hT hTl x hx ε hε
  obtain ⟨C, hC, h⟩ := mean_close k w hw.1
  obtain ⟨r, hr, h00, -, hf⟩ := free_ball ha hTl hx
  have hsub : off (cutE a T) ⊆ QuantumZipper.H := fun z hz => hz.1
  filter_upwards [nhdsWithin_mono _ hsub (close_near hw.1 hr h00 (div_pos hε hC)), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)] with z hz hzo hzb s hs hzs
  have := h a s z _ ha (hs.trans_le hTl) hzo.1 hzs (hz _ s (hf s hs z ⟨hzb, hzo.1⟩ hzs))
  rwa [mul_div_cancel₀ _ hC.ne'] at this

end IGBlueprint.Lib.N11_1Rep
