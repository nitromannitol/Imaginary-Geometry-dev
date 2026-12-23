import IGBlueprint.Lib.N79_1FopDet

/-!
# Node 79.1, `PathMoveStep`: the drift between the two marks, on one path

`dr φ r t`: the drift, read from the layer. While the tip is off the closed disc it is the difference of the two drifts (`dr_eq`), its energy is at most that of the
layer (`energy_dr`), it is continuous at almost every time (`ae_continuousAt_dr`), and with it the moved path is a segment for the mark `w'` (`through_moved`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fop

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fom IGBlueprint.Lib.N21_1Pair

/-- The drift read from the layer. -/
def dr (φ : ℕ → DiskTest) (r : Radial) (t : ℝ≥0) : ℝ := -limsup (fun n => against (r.poisson t) (φ n)) atTop

variable {q α β w w' v ε : ℝ} {r : Radial} {b : Angle} {φ : ℕ → DiskTest} {T : ℝ≥0} {V' : Angle}

theorem dr_eq (h : Good q α β w v r b) (h2 : KernelStep) (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π))
    (hd : |w' - w| < ε) (hT : Off r.W w ε T) (hφ : Layer q w w' ε φ) (hV : Flow r.W V' w' T) {t : ℝ≥0} (ht : t ≤ T) :
    dr φ r t = (Real.cot ((V' t - r.W t) / 2) - Real.cot ((r.V 1 t - r.W t) / 2)) / Real.sqrt q := by
  unfold dr
  rw [(h.tendsto_reading h2 hw hw' hd hT hφ hV ht).limsup_eq]
  ring

/-- **The energy of the drift is at most that of the layer.** -/
theorem energy_dr (h : Good q α β w v r b) (h2 : KernelStep) (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π))
    (hd : |w' - w| < ε) (hT : Off r.W w ε T) (hφ : Layer q w w' ε φ) (hV : Flow r.W V' w' T) {c : ℝ}
    (hc : Tendsto (fun n => greenCov D (φ n) (φ n)) atTop (𝓝 c)) :
    ∫⁻ u in Ioc (0 : ℝ) T, ENNReal.ofReal (dr φ r u.toNNReal ^ 2) ≤ ENNReal.ofReal c := by
  have hm (n : ℕ) : Measurable fun u : ℝ => ENNReal.ofReal (against (r.poisson u.toNNReal) (φ n) ^ 2) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ 2)
    have h1 : (fun u : ℝ => against (r.poisson u.toNNReal) (φ n)) =
        fun u : ℝ => diskTestPoissonRead (φ n) (InteractingSLE.Sec2.Assembly.enc r.W, u.toNNReal) :=
      funext fun u => (diskTestPoissonRead_eq h.cW _ _).symm
    rw [h1]
    exact (measurable_diskTestPoissonRead (φ n)).comp (measurable_const.prodMk continuous_real_toNNReal.measurable)
  have h3 : ∀ u ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (dr φ r u.toNNReal ^ 2) =
      liminf (fun n => ENNReal.ofReal (against (r.poisson u.toNNReal) (φ n) ^ 2)) atTop := fun u hu => by
    have h4 := h.tendsto_reading h2 hw hw' hd hT hφ hV (t := u.toNNReal) (Real.toNNReal_le_iff_le_coe.2 hu.2)
    have h5 : dr φ r u.toNNReal ^ 2 = ((Real.cot ((r.V 1 u.toNNReal - r.W u.toNNReal) / 2) - Real.cot ((V' u.toNNReal - r.W u.toNNReal) / 2)) / Real.sqrt q) ^ 2 := by
      unfold dr
      rw [h4.limsup_eq, neg_sq]
    rw [h5]
    exact (((ENNReal.continuous_ofReal.tendsto _).comp (h4.pow 2)).liminf_eq).symm
  rw [setLIntegral_congr_fun measurableSet_Ioc h3]
  refine (lintegral_liminf_le hm).trans ?_
  refine (liminf_le_liminf (Eventually.of_forall fun n => h.ener T (φ n))).trans ?_
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hc).liminf_eq.le

/-- **The drift is continuous at almost every time before `T`.** -/
theorem ae_continuousAt_dr (h : Good q α β w v r b) (h2 : KernelStep) (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π))
    (hd : |w' - w| < ε) (hT : Off r.W w ε T) (hφ : Layer q w w' ε φ) (hV : Flow r.W V' w' T) :
    ∀ᵐ u : ℝ, 0 < u → u.toNNReal < T → ContinuousAt (dr φ r) u.toNNReal := by
  have h1 := (ae_restrict_iff' measurableSet_Icc).1 ((h.flow1 T).2 T le_rfl).2.1.1
  have h1' := (ae_restrict_iff' measurableSet_Icc).1 (hV.2 T le_rfl).2.1.1
  filter_upwards [h1, h1'] with u hu hu' h0 hlt
  have hmem : u ∈ Icc (0 : ℝ) T := ⟨h0.le, Real.toNNReal_le_iff_le_coe.1 hlt.le⟩
  have c1 : ContinuousAt (fun s => Real.cot ((r.V 1 s - r.W s) / 2)) u.toNNReal :=
    ContinuousAt.comp (f := fun s => r.V 1 s - r.W s) (g := fun z => Real.cot (z / 2)) (GapFatou.continuousAt_cot_half (hu hmem)) ((h.cV 1).sub h.cW).continuousAt
  have c2 : ContinuousAt (fun s => Real.cot ((V' s - r.W s) / 2)) u.toNNReal :=
    ContinuousAt.comp (f := fun s => V' s - r.W s) (g := fun z => Real.cot (z / 2)) (GapFatou.continuousAt_cot_half (hu' hmem)) (hV.1.sub h.cW).continuousAt
  refine ((c2.sub c1).div_const (Real.sqrt q)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hlt] with s hs
  exact dr_eq h h2 hw hw' hd hT hφ hV (le_of_lt hs)

theorem integral_dr (hq : 0 < q) (h : Good q α β w v r b) (h2 : KernelStep) (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π))
    (hd : |w' - w| < ε) (hT : Off r.W w ε T) (hφ : Layer q w w' ε φ) (hV : Flow r.W V' w' T) {t : ℝ≥0} (ht : t ≤ T) :
    Real.sqrt q * ∫ u in (0 : ℝ)..t, dr φ r u.toNNReal = cotInt (fun s => V' s - r.W s) t - cotInt (fun s => r.V 1 s - r.W s) t := by
  have h1 : ∫ u in (0 : ℝ)..t, dr φ r u.toNNReal =
      ∫ u in (0 : ℝ)..t, (Real.cot ((V' u.toNNReal - r.W u.toNNReal) / 2) - Real.cot ((r.V 1 u.toNNReal - r.W u.toNNReal) / 2)) / Real.sqrt q := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    exact dr_eq h h2 hw hw' hd hT hφ hV ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
  have i1 : IntervalIntegrable (fun u : ℝ => Real.cot ((V' u.toNNReal - r.W u.toNNReal) / 2)) volume 0 t :=
    GapContraction.intervalIntegrable_cot (X := fun s => V' s - r.W s) (hV.1.sub h.cW) (hV.2 t ht).2.1
  have i2 : IntervalIntegrable (fun u : ℝ => Real.cot ((r.V 1 u.toNNReal - r.W u.toNNReal) / 2)) volume 0 t :=
    GapContraction.intervalIntegrable_cot (X := fun s => r.V 1 s - r.W s) ((h.cV 1).sub h.cW) ((h.flow1 T).2 t ht).2.1
  rw [h1, intervalIntegral.integral_div, intervalIntegral.integral_sub i1 i2,
    mul_div_cancel₀ _ (Real.sqrt_pos.2 hq).ne']
  rfl

/-- A state of a force word with ordered gaps is above the threshold. -/
theorem cut_live (hα : -2 < α) (hβ : -2 < β) {Y : Radial} {t : ℝ≥0} (h01 : Y.V 0 t - Y.W t ≤ Y.V 1 t - Y.W t)
    (h12 : Y.V 1 t - Y.W t ≤ (Y.V 2 t + 2 * π) - Y.W t) : ¬(Y.atCut (forceWord w' v α β) t).killed := by
  have hz : ∀ z, (Y.atCut (forceWord w' v α β) t).atGap z =
      (if Y.gap (forceWord w' v α β) (0 : Fin 3) t = z then α else 0) +
      (if Y.gap (forceWord w' v α β) (1 : Fin 3) t = z then 2 else 0) +
      (if Y.gap (forceWord w' v α β) (2 : Fin 3) t = z then β else 0) := fun z =>
    (Fin.sum_univ_three (fun i : Fin 3 =>
      if Y.gap (forceWord w' v α β) i t = z then (forceWord w' v α β).ρ i else 0)).trans rfl
  have key : ∀ z, -2 < (Y.atCut (forceWord w' v α β) t).atGap z := fun z => by
    rw [hz, gapE.1, gapE.2.1, gapE.2.2]
    dsimp only
    split_ifs with g0 g1 g2 g2 g1 g2 g2 <;> first | linarith | (exact absurd (le_antisymm (g2 ▸ h12) (g0 ▸ h01)) g1)
  rintro (h | h)
  · exact absurd h (not_le.2 (key 0))
  · exact absurd h (not_le.2 (key (2 * π)))

theorem cut_ordered {Y : Radial} {t : ℝ≥0} (h0 : Y.V 0 t - Y.W t ∈ Icc 0 (2 * π)) (h1 : Y.V 1 t - Y.W t ∈ Icc 0 (2 * π))
    (h2 : (Y.V 2 t + 2 * π) - Y.W t ∈ Icc 0 (2 * π)) (h01 : Y.V 0 t ≤ Y.V 1 t) (h12 : Y.V 1 t ≤ Y.V 2 t + 2 * π) :
    (Y.atCut (forceWord w' v α β) t).ordered := by
  have g0 : Y.gap (forceWord w' v α β) (0 : Fin 3) t = Y.V 0 t - Y.W t := congrFun gapE.1 t
  have g1 : Y.gap (forceWord w' v α β) (1 : Fin 3) t = Y.V 1 t - Y.W t := congrFun gapE.2.1 t
  have g2 : Y.gap (forceWord w' v α β) (2 : Fin 3) t = (Y.V 2 t + 2 * π) - Y.W t := congrFun gapE.2.2 t
  have hmem : ∀ i : Fin 3, Y.gap (forceWord w' v α β) i t ∈ Icc 0 (2 * π) := by
    intro i
    fin_cases i
    · change Y.gap (forceWord w' v α β) (0 : Fin 3) t ∈ _; rwa [g0]
    · change Y.gap (forceWord w' v α β) (1 : Fin 3) t ∈ _; rwa [g1]
    · change Y.gap (forceWord w' v α β) (2 : Fin 3) t ∈ _; rwa [g2]
  have hg : ∀ i : Fin 3, (Y.atCut (forceWord w' v α β) t).gap i = Y.gap (forceWord w' v α β) i t := by
    intro i
    fin_cases i <;> rfl
  suffices hm : Monotone fun i : Fin 3 => Y.gap (forceWord w' v α β) i t by
    refine ⟨?_, ?_⟩
    · change Monotone fun i : Fin 3 => (Y.atCut (forceWord w' v α β) t).gap i
      simpa only [hg] using hm
    · change ∀ i : Fin 3, (Y.atCut (forceWord w' v α β) t).gap i ∈ _
      intro i
      rw [hg]
      exact hmem i
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  fin_cases i
  · change Y.gap (forceWord w' v α β) (0 : Fin 3) t ≤ Y.gap (forceWord w' v α β) (1 : Fin 3) t
    rw [g0, g1]; linarith
  · change Y.gap (forceWord w' v α β) (1 : Fin 3) t ≤ Y.gap (forceWord w' v α β) (2 : Fin 3) t
    rw [g1, g2]; linarith

/-- **The moved path is a segment for the mark `w'`, up to every time before which the tip is off the closed disc.** -/
theorem through_moved (hq : 0 < q) (hα : -2 < α) (hβ : -2 < β) (h : Good q α β w v r b) (h2 : KernelStep) (h3 : FlowStep)
    (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π)) (hd : |w' - w| < ε) (hT : Off r.W w ε T) (hφ : Layer q w w' ε φ)
    {Y : Radial} {b' : Angle} {I : Angle} (hI : ∀ t ≤ T, I t = ∫ u in (0 : ℝ)..t, dr φ r u.toNNReal)
    (hb : ∀ t ≤ T, b' t = b t + I t) (yW : ∀ t ≤ T, Y.W t = r.W t) (y0 : ∀ t ≤ T, Y.V 0 t = r.V 0 t)
    (y1 : ∀ t ≤ T, Y.V 1 t = w' - w + r.V 1 t + Real.sqrt q * I t) (y2 : ∀ t ≤ T, Y.V 2 t = r.V 2 t) :
    RawThrough q 0 (forceWord w' v α β) b' (wordRawStart (forceWord w' v α β)) Y T := by
  obtain ⟨V', hV, ho⟩ := h.exists_flow h3 hw hw' hd hT
  have e1 : ∀ t ≤ T, Y.V 1 t = V' t := fun t ht => by
    rw [y1 t ht, hI t ht, integral_dr hq h h2 hw hw' hd hT hφ hV ht, (hV.2 t ht).2.2]
    have := ((h.flow1 T).2 t ht).2.2
    linarith
  intro t ht
  have hu (u : ℝ≥0) (hu : u ≤ t) : u ≤ T := hu.trans ht
  have f0 := (h.flow0 T).2 t ht
  have f1 := hV.2 t ht
  have f2 := (h.flow2 T).2 t ht
  have k0 : ∀ u ≤ t, r.V 0 u - r.W u = Y.gap (forceWord w' v α β) (0 : Fin 3) u := fun u h' => by
    rw [gapE.1]; dsimp only; rw [yW u (hu u h'), y0 u (hu u h')]
  have k1 : ∀ u ≤ t, V' u - r.W u = Y.gap (forceWord w' v α β) (1 : Fin 3) u := fun u h' => by
    rw [gapE.2.1]; dsimp only; rw [yW u (hu u h'), e1 u (hu u h')]
  have k2 : ∀ u ≤ t, (r.V 2 u + 2 * π) - r.W u = Y.gap (forceWord w' v α β) (2 : Fin 3) u := fun u h' => by
    rw [gapE.2.2]; dsimp only; rw [yW u (hu u h'), y2 u (hu u h')]
  have h01 : Y.V 0 t ≤ Y.V 1 t := by rw [y0 t ht, e1 t ht]; exact (ho t ht).1
  have h12 : Y.V 1 t ≤ Y.V 2 t + 2 * π := by rw [y2 t ht, e1 t ht]; exact (ho t ht).2
  refine ⟨cut_ordered ?_ ?_ ?_ h01 h12, fun _ => cut_live hα hβ (by linarith) (by linarith), ?_, ?_⟩
  · rw [y0 t ht, yW t ht]; exact f0.1
  · rw [e1 t ht, yW t ht]; exact f1.1
  · rw [y2 t ht, yW t ht]; exact f2.1
  · change ∀ i : Fin 3, _
    intro i
    fin_cases i
    · refine ⟨noCollisionTime_congr_on k0 f0.2.1, ?_⟩
      change Y.V 0 t = v + cotInt (Y.gap (forceWord w' v α β) (0 : Fin 3)) t
      rw [← cotInt_congr_on k0, y0 t ht]; exact f0.2.2
    · refine ⟨noCollisionTime_congr_on k1 f1.2.1, ?_⟩
      change Y.V 1 t = w' + cotInt (Y.gap (forceWord w' v α β) (1 : Fin 3)) t
      rw [← cotInt_congr_on k1, e1 t ht]; exact f1.2.2
    · refine ⟨noCollisionTime_congr_on k2 f2.2.1, ?_⟩
      change Y.V 2 t = v + cotInt (Y.gap (forceWord w' v α β) (2 : Fin 3)) t
      rw [← cotInt_congr_on k2, y2 t ht]
      have := f2.2.2
      linarith
  · have hs : ∑ i : (forceWord w' v α β).Idx, (forceWord w' v α β).ρ i * cotInt (Y.gap (forceWord w' v α β) i) t =
        α * cotInt (fun s => r.V 0 s - r.W s) t + 2 * cotInt (fun s => V' s - r.W s) t + β * cotInt (fun s => (r.V 2 s + 2 * π) - r.W s) t := by
      refine (Fin.sum_univ_three (fun i : Fin 3 => (forceWord w' v α β).ρ i * cotInt (Y.gap (forceWord w' v α β) i) t)).trans ?_
      rw [← cotInt_congr_on k0, ← cotInt_congr_on k1, ← cotInt_congr_on k2]
      rfl
    rw [hs, yW t ht, hb t ht, h.driver t, hI t ht]
    have h5 := integral_dr hq h h2 hw hw' hd hT hφ hV ht
    change _ = v + _ + _ - _
    linear_combination (-1 : ℝ) * h5

end IGBlueprint.Lib.N79_1Fop
