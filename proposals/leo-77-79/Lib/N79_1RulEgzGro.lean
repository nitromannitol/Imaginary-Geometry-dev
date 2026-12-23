import IGBlueprint.Lib.N79_1RulEgzRng

/-!
# Node 79.1, `GrowZero`: the mean off the held line grows at most like a logarithm

The bound on the ring is a bound in the strip: a disc of radius `d` in the strip covers a disc of radius `c d` on the ring.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Rul.Egz

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N79_1PosSta (map_facts)

variable {p : PairParameters} {I : AnnularCut} {A : Curve}

/-- The point of the ring of a point of the strip. -/
def toRing (I : AnnularCut) (w : ℂ) : ℂ := Complex.exp (w - (I.modulus : ℂ))

theorem isOpen_clear (hI : I.marked) (A : Curve) : IsOpen (clear I A) :=
  (map_facts hI).1.continuousOn.isOpen_inter_preimage (isOpen_Ioo.preimage Complex.continuous_re) (off I A).isOpen

theorem toRing_mem (hI : I.marked) {w : ℂ} (hw : w ∈ clear I A) : toRing I w ∈ points (ringOf I (off I A)) := by
  rw [points_ringOf hI]
  exact ⟨N79_2.exp_mem_ringSet hw.1, hw.2⟩

/-- A disc on the ring is covered by a disc in the strip. -/
theorem ring_dist (hI : I.marked) {w : ℂ} (hw : w ∈ clear I A) :
    Real.exp (-I.modulus) / (2 * (1 + I.modulus)) * infDist w (clear I A)ᶜ ≤ infDist (toRing I w) (points (ringOf I (off I A)))ᶜ := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hne : ((points (ringOf I (off I A)))ᶜ : Set ℂ).Nonempty := ⟨2, fun h => by
    have h1 := Gro.ringW_sub I (ringOf_le I _ h)
    rw [mem_ball_zero_iff] at h1
    norm_num at h1⟩
  set d := infDist w (clear I A)ᶜ with hd
  have hd0 : 0 ≤ d := infDist_nonneg
  have hdM : d ≤ I.modulus := by
    have h1 : ((w.im : ℂ) * Complex.I) ∈ (clear I A)ᶜ := fun h => by
      have h2 : 0 < ((w.im : ℂ) * Complex.I).re := h.1.1
      simp at h2
    refine (infDist_le_dist_of_mem h1).trans ?_
    have e : w - (w.im : ℂ) * Complex.I = (w.re : ℂ) := Complex.ext (by simp) (by simp)
    rw [dist_eq_norm, e, Complex.norm_real, Real.norm_of_nonneg hw.1.1.le]
    exact hw.1.2.le
  have hz : Real.exp (-I.modulus) ≤ ‖toRing I w‖ := by
    unfold toRing
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    exact Real.exp_le_exp.2 (by linarith [hw.1.1])
  have hz0 : 0 < ‖toRing I w‖ := (Real.exp_pos _).trans_le hz
  refine (le_infDist hne).2 fun z' hz' => ?_
  by_contra hlt
  rw [not_le, dist_comm, dist_eq_norm] at hlt
  refine hz' ?_
  have hd1 : 0 < d := by
    by_contra h
    rw [le_antisymm (not_lt.1 h) hd0, mul_zero] at hlt
    exact absurd (norm_nonneg _) (not_le.2 hlt)
  set ζ := (z' - toRing I w) / toRing I w with hζ
  have hζn : ‖ζ‖ < d / (2 * (1 + I.modulus)) := by
    rw [hζ, norm_div, div_lt_iff₀ hz0]
    refine hlt.trans_le ?_
    have h1 := mul_le_mul_of_nonneg_left hz (show 0 ≤ d / (2 * (1 + I.modulus)) by positivity)
    refine le_trans (le_of_eq ?_) h1
    ring
  have h2 : d / (2 * (1 + I.modulus)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h3 : d / (2 * (1 + I.modulus)) ≤ d / 2 := div_le_div_of_nonneg_left hd0 (by norm_num) (by linarith)
  have h4 := Complex.norm_log_one_add_half_le_self (hζn.le.trans h2)
  have hw' : w + Complex.log (1 + ζ) ∈ clear I A := by
    by_contra h
    have h5 : d ≤ dist w (w + Complex.log (1 + ζ)) := infDist_le_dist_of_mem h
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg] at h5
    linarith
  have hne1 : (1 + ζ) ≠ 0 := fun h => by
    have h5 : ζ = -1 := by linear_combination h
    rw [h5, norm_neg, norm_one] at hζn
    linarith
  have h6 := toRing_mem hI hw'
  have e : toRing I (w + Complex.log (1 + ζ)) = z' := by
    unfold toRing
    rw [show w + Complex.log (1 + ζ) - (I.modulus : ℂ) = (w - (I.modulus : ℂ)) + Complex.log (1 + ζ) by ring, Complex.exp_add,
      Complex.exp_log hne1]
    show toRing I w * (1 + ζ) = z'
    have h7 : toRing I w ≠ 0 := norm_pos_iff.1 hz0
    rw [hζ]; field_simp; ring
  rwa [e] at h6

/-- From the bound on the ring to the bound in the strip. -/
theorem slow_of (hI : I.marked) {g : ℂ → ℝ} (h : N26_2.logBound (rest p I g) (points (ringOf I (off I A))) (points (ringOf I (off I A)))ᶜ) :
    Slow I A (fun z => g z - I.physicalMean p z) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨C, hC, hb⟩ := h
  set c := Real.exp (-I.modulus) / (2 * (1 + I.modulus)) with hc
  have hc0 : 0 < c := by have := Real.exp_pos (-I.modulus); positivity
  refine ⟨C * (1 + |Real.log c|), fun w hw => ?_⟩
  have h1 := toRing_mem hI hw
  have h2 : |g (look I w) - I.physicalMean p (look I w)| ≤ _ := hb _ ⟨h1, fun h => h h1⟩
  have hne : ((clear I A)ᶜ : Set ℂ).Nonempty := ⟨0, fun h => by
    have h2 : 0 < (0 : ℂ).re := h.1.1
    simp at h2⟩
  have hd : 0 < infDist w (clear I A)ᶜ := (((isOpen_clear hI A).isClosed_compl).notMem_iff_infDist_pos hne).1 fun h => h hw
  have h3 := Real.log_le_log (mul_pos hc0 hd) (ring_dist hI hw)
  rw [Real.log_mul hc0.ne' hd.ne'] at h3
  set l := Real.log (infDist w (clear I A)ᶜ)
  have h4 : max 0 (-Real.log (infDist (toRing I w) (points (ringOf I (off I A)))ᶜ)) ≤ |Real.log c| + |l| :=
    max_le (by positivity) (by linarith [neg_abs_le (Real.log c), neg_abs_le l])
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add_right h4 1).trans ?_) hC.le
  nlinarith [mul_nonneg (abs_nonneg (Real.log c)) (abs_nonneg l)]

/-- **Growth.** -/
theorem growZero : GrowZero := by
  intro p hp hL I hI hs hma second E hE M hM
  filter_upwards [ring_data p hp hL I hI hs hma second E hE M hM] with h h1 h2 h3
  exact slow_of hI (h1 h2 h3).2.1

end IGBlueprint.Lib.N79_1Rul.Egz
