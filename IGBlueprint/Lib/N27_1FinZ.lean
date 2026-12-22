import IGBlueprint.Lib.N27_1FinPair
import IGBlueprint.Lib.N27_1FinRegion
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_5B
import IGBlueprint.S05

/-!
# Node 27.1: the reference chord lands in the corridor

`chord_event`: with positive probability the chord with the single force `k - 4` runs from `0`
through the two-ended region to a point near the target, directly and simply.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1

local notation "I" => unitInterval

theorem w0_cum (e : Side) (k : ℝ) :
    (∀ r, (w0 e k).cum e.opp r = 0) ∧ (∀ s, (w0 e k).cum s 0 = 0) ∧
      ∀ r, 1 / 2 ≤ r → (w0 e k).cum e r = k - 4 := by
  refine ⟨fun r => ?_, fun s => ?_, fun r hr => ?_⟩
  · cases e <;> exact Fin.sum_univ_zero _
  · cases e <;> cases s
    · simp [w0, Word.one, Word.cum, Word.atSide, Side.select, Side.sign]
    · exact Fin.sum_univ_zero _
    · exact Fin.sum_univ_zero _
    · simp [w0, Word.one, Word.cum, Word.atSide, Side.select, Side.sign]
  · have key : ∀ x : ℝ, |x| = 1 / 2 →
        (∑ i : Fin 1, if |(([(x, k - 4)] : List (ℝ × ℝ)).get i).1| ≤ r then
          (([(x, k - 4)] : List (ℝ × ℝ)).get i).2 else 0) = k - 4 := fun x hx => by
      rw [Fin.sum_univ_one]
      show (if |x| ≤ r then k - 4 else 0) = k - 4
      rw [ite_eq_left (hx ▸ hr)]
    cases e
    · exact key _ (by norm_num [Side.sign])
    · exact key _ (by norm_num [Side.sign])

/-- The half circle from `0` to `s`. -/
def bow (s : ℝ) (t : ℝ) : ℂ := ⟨s / 2 * (1 - Real.cos (π * t)), Real.sin (π * t) / 2⟩

theorem bow_mem {s r : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    bow s t ∈ Rg s r := by
  have h1 : 0 < π * t := mul_pos Real.pi_pos ht.1
  have h2 : π * t < π := by nlinarith [Real.pi_pos, ht.2]
  have h3 : 0 < Real.sin (π * t) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have h4 := Real.sin_le_one (π * t)
  have h5 := Real.cos_le_one (π * t)
  have h6 := Real.neg_one_le_cos (π * t)
  have h7 := Real.sin_sq_add_cos_sq (π * t)
  have h8 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have him : (bow s t).im = Real.sin (π * t) / 2 := rfl
  have hre : (bow s t).re = s / 2 * (1 - Real.cos (π * t)) := rfl
  rcases le_total 0 (Real.cos (π * t)) with h9 | h9
  · left
    refine ⟨by rw [him]; linarith, by rw [him]; linarith, ?_⟩
    rw [hre, him, sub_zero, abs_mul, abs_div, h8, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.cos (π * t)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  · right
    refine ⟨by rw [him]; linarith, by rw [him]; linarith, ?_⟩
    have h10 : s / 2 * (1 - Real.cos (π * t)) - s = -(s / 2 * (1 + Real.cos (π * t))) := by ring
    rw [hre, him, h10, abs_neg, abs_mul, abs_div, h8, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.cos (π * t)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith

theorem bow_crosscut {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ a : Curve, Crosscut half a ∧ a.start = pt 0 ∧ a.finish = pt s ∧
      ∀ p ∈ a.trace, p = pt 0 ∨ p = pt s ∨ ∃ t ∈ Ioo (0 : ℝ) 1, p = pt (bow s t) := by
  have hc : Continuous (bow s) := by
    have : bow s = fun t : ℝ => ((s / 2 * (1 - Real.cos (π * t)) : ℝ) : ℂ) +
        ((Real.sin (π * t) / 2 : ℝ) : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp only [bow, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
        sub_zero, add_zero, zero_add]
    rw [this]; fun_prop
  let p : RawCurve := ⟨fun u => pt (bow s u), OnePoint.continuous_coe.comp (hc.comp continuous_subtype_val)⟩
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hpi : Function.Injective p := fun u v huv => by
    have h1 : bow s u = bow s v := OnePoint.coe_injective huv
    have h2 : s / 2 * (1 - Real.cos (π * u)) = s / 2 * (1 - Real.cos (π * v)) := congrArg Complex.re h1
    have h3 : Real.cos (π * u) = Real.cos (π * v) := by
      have := mul_left_cancel₀ (div_ne_zero hs0 two_ne_zero) h2; linarith
    have hmem : ∀ u : I, π * (u : ℝ) ∈ Icc 0 π := fun u =>
      ⟨mul_nonneg Real.pi_pos.le u.2.1, mul_le_of_le_one_right Real.pi_pos.le u.2.2⟩
    have h4 := Real.injOn_cos (hmem u) (hmem v) h3
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero h4)
  have h0 : p 0 = pt 0 := by
    show pt (bow s ((0 : I) : ℝ)) = _
    congr 1; apply Complex.ext <;> simp [bow]
  have h1 : p 1 = pt s := by
    show pt (bow s ((1 : I) : ℝ)) = _
    congr 1; apply Complex.ext <;> simp [bow]
    ring
  have hsimp := N4_5B.simple_ofRaw hpi
  have htr : ∀ q ∈ (Curve.ofRaw p).trace, q = pt 0 ∨ q = pt s ∨ ∃ t ∈ Ioo (0 : ℝ) 1, q = pt (bow s t) := by
    rw [N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    rcases eq_or_lt_of_le u.2.1 with h2 | h2
    · left; rw [← h0]; congr 1; exact Subtype.ext h2.symm
    · rcases eq_or_lt_of_le u.2.2 with h3 | h3
      · right; left; rw [← h1]; congr 1; exact Subtype.ext h3
      · right; right; exact ⟨u, ⟨h2, h3⟩, rfl⟩
  refine ⟨Curve.ofRaw p, ⟨hsimp, ?_, ?_, ?_⟩, by rw [N4_3Rep.start_ofRaw, h0],
    by rw [N4_3Rep.finish_ofRaw, h1], htr⟩
  · rw [N9_3Fin.openTrace_simple hsimp, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw, h0, h1]
    rintro q ⟨hq, hq'⟩
    rcases htr q hq with h2 | h2 | ⟨t, ht, rfl⟩
    · exact absurd (Or.inl h2) hq'
    · exact absurd (Or.inr h2) hq'
    · exact ⟨_, Rg_sub (bow_mem hs one_pos ht), rfl⟩
  · rw [N4_3Rep.start_ofRaw, h0]
    have := N17_2Far.pt_real_mem 0; rwa [Complex.ofReal_zero] at this
  · rw [N4_3Rep.finish_ofRaw, h1]; exact N17_2Far.pt_real_mem s

/-- **The landing event of the reference chord.** -/
theorem chord_event {k : ℝ} (hk : flowing k) (d : Side) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ Z : Set Curve, MeasurableSet Z ∧ chordal k (w0 d k) Z ≠ 0 ∧ ∀ c ∈ Z, c.Simple ∧ c.start = pt 0 ∧
      ∃ t ∈ Ioc (0 : ℝ) 1, ∃ x : ℝ, |x - d.sign| < ε ∧ c.run t = pt x ∧
        ∀ u ∈ Ioo 0 t, ∃ z ∈ Rg d.sign r, c.run u = pt z := by
  have hs := sign_cases d
  set ε' := min ε (1 / 2) with hε'
  have hε0 : 0 < ε' := lt_min hε (by norm_num)
  set J : Set ℝ := Ioo (d.sign - ε') (d.sign + ε') with hJ
  have hJabs : ∀ x ∈ J, |x - d.sign| < ε' := fun x hx => abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hhalf : ∀ x ∈ J, |x - d.sign| < 1 / 2 := fun x hx => (hJabs x hx).trans_le (min_le_right _ _)
  set O : Set ℂ := Rg d.sign r ∪ ball ((0 : ℝ) : ℂ) (min r 1) ∪ ball (d.sign : ℂ) (min r 1) with hO
  have hm : 0 < min r 1 := lt_min hr one_pos
  have hOo : IsOpen O := ((isOpen_Rg _ _).union isOpen_ball).union isOpen_ball
  have hOH : ∀ z ∈ O, 0 < z.im → z ∈ Rg d.sign r := by
    rintro z ((hz | hz) | hz) hz'
    · exact hz
    · exact (halfdisc_Rg (s := d.sign) (r := r)).1 ⟨hz', hz⟩
    · exact (halfdisc_Rg (s := d.sign) (r := r)).2 ⟨hz', hz⟩
  obtain ⟨a, ha, ha0, ha1, htr⟩ := bow_crosscut hs
  have hcum := w0_cum d k
  have hopen : OpenReading (w0 d k) d J (k - 4) := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x hx => ?_, fun x hx => hcum.2.2 _ ?_⟩
    · have h1 := abs_lt.1 (hhalf x hx)
      show 0 < d.sign * x
      rcases hs with h2 | h2 <;> rw [h2] at h1 ⊢ <;> linarith [h1.1, h1.2]
    · have h1 := abs_lt.1 (hhalf x hx)
      rw [le_abs]
      rcases hs with h2 | h2 <;> rw [h2] at h1
      · left; linarith [h1.1]
      · right; linarith [h1.2]
  have h54 := IGBlueprint.n5_4 k (w0 d k) hk (w0_ready d k) d J (k - 4) hopen
    (Set.disjoint_left.2 fun x hx => (w0_target d k (hhalf x hx)).2)
    ⟨by unfold crit; linarith [hk.1], by unfold avoid; linarith [hk.2]⟩ a ha ha0
    (by rw [ha1]; exact ⟨d.sign, ⟨by linarith, by linarith⟩, rfl⟩) (pt '' O) univ
    ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap O hOo)
    (fun p hp => by
      rcases htr p hp with rfl | rfl | ⟨t, ht, rfl⟩
      · exact ⟨0, Or.inl (Or.inr (by rw [Complex.ofReal_zero]; exact mem_ball_self hm)), rfl⟩
      · exact ⟨_, Or.inr (mem_ball_self hm), rfl⟩
      · exact ⟨_, Or.inl (Or.inl (bow_mem hs hr ht)), rfl⟩) univ_mem
  obtain ⟨B, hBm, hB, hB0⟩ := h54
  have hae : ∀ᵐ c ∂chordal k (w0 d k), c.Simple ∧ c.start = pt 0 := by
    have h1 := N8_1Fin.ae_simple (s := d) ⟨hk.1, hk.2.le⟩ (w0_ready d k)
      (fun r _ => by rw [hcum.1]; norm_num)
    have h2 := N4_1.ae_paired_geom hk.1 (w0_ready d k).1
    have h3 : ∀ᵐ c ∂(paired k (w0 d k)).map Prod.fst, c.start = pt 0 :=
      (ae_map_iff measurable_fst.aemeasurable (N4_3Start.measurableSet_start (pt 0))).2
        (h2.mono fun x hx => hx.1)
    rw [N15_6.paired_fst (by first | exact hk.1 | exact hk) (by first | exact w0_ready d k | exact (w0_ready d k).1)] at h3
    exact h1.and h3
  set N := toMeasurable (chordal k (w0 d k)) {c | ¬ (c.Simple ∧ c.start = pt 0)}
  have hN : chordal k (w0 d k) N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hae
  refine ⟨B \ N, hBm.diff (measurableSet_toMeasurable _ _), ?_, fun c hc => ?_⟩
  · rw [measure_sdiff_null hN]; exact hB0.ne'
  · have h1 : c.Simple ∧ c.start = pt 0 := by
      by_contra h2; exact hc.2 (subset_toMeasurable _ _ h2)
    obtain ⟨t, ht, ⟨x, hx, hxt⟩, h2, -, h3⟩ := hB hc.1
    refine ⟨h1.1, h1.2, t, ht, x, (hJabs x hx).trans_le (min_le_left _ _), hxt.symm, fun u hu => ?_⟩
    obtain ⟨z, hz, hz'⟩ := h3 hcum.2.1 ⟨u, hu, rfl⟩
    obtain ⟨z₂, hz₂, hz₂'⟩ := h2 ⟨u, Ioo_subset_Icc_self hu, rfl⟩
    have h4 : z₂ = z := OnePoint.coe_injective (hz₂'.trans hz'.symm)
    exact ⟨z, hOH z (h4 ▸ hz₂) hz, hz'.symm⟩

end IGBlueprint.Lib.N27_1Fin
