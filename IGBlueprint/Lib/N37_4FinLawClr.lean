import IGBlueprint.Lib.N27_1FinZ
import IGBlueprint.Lib.N15_7FinProb
import IGBlueprint.Lib.N11_2FinGeoRay

/-!
# Node 37.4, SealStep: a chord avoids a compact set of the half-plane

`cross`: a path in the closed half-plane from a real point to infinity meets every path from a larger to a smaller real point.
`chord_clear`: for flowing `k`, a left weight above `-2` and a right weight in `(-2, avoid k)`, the chord with two adjacent forces misses
a given compact subset of the half-plane with positive probability. The chord first runs around the set in a corridor and lands on the
positive reals (5.4); after that it does not come back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N9_4Fin (kap kap_pt kap_pole kap_shut kap_inj kap_continuousOn mem_shut den_ne)

/-- **Two paths in the closed half-plane cross.** -/
theorem cross {P Q : ℝ → Sph} {b x y : ℝ} (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1))
    (hP' : ∀ s ∈ Icc (0 : ℝ) 1, P s ∈ closure half) (hQ' : ∀ s ∈ Icc (0 : ℝ) 1, Q s ∈ closure half)
    (h0 : P 0 = realPt b) (h1 : P 1 = pole) (q0 : Q 0 = realPt x) (q1 : Q 1 = realPt y) (hx : b < x) (hy : y < b) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, P s = Q t := by
  set ζ : ℂ := ⟨b, 1⟩ with hζ
  have hI : 0 < ζ.im := one_pos
  have hr (u : ℝ) : kap ζ (realPt u) = ⟨((u - b) ^ 2 - 1) / ((u - b) ^ 2 + 1), -(2 * (u - b)) / ((u - b) ^ 2 + 1)⟩ := by
    have h2 : ((u - b) ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    show kap ζ (pt (u : ℂ)) = _
    rw [kap_pt, div_eq_iff (den_ne hI (by simp))]
    apply Complex.ext
    · simp [hζ]
      field_simp
      ring
    · simp [hζ]
      field_simp
      ring
  have h3 (u : ℝ) : ‖kap ζ (realPt u)‖ = 1 := by
    have h2 : (0 : ℝ) < (u - b) ^ 2 + 1 := by positivity
    rw [hr, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp only
    field_simp
    ring
  have hp0 : kap ζ (P 0) = -1 := by
    rw [h0, hr]
    apply Complex.ext <;> simp
  obtain ⟨s, hs, t, ht, e⟩ := InteractingSLE.WangWu.disc_crossing
    (P := fun s => kap ζ (P s)) (Q := fun t => kap ζ (Q t))
    ((kap_continuousOn hI).comp hP hP') ((kap_continuousOn hI).comp hQ hQ')
    (fun s hs => kap_shut hI (hP' s hs)) (fun t ht => kap_shut hI (hQ' t ht)) hp0
    (by show kap ζ (P 1) = 1; rw [h1, kap_pole]) (by show ‖kap ζ (Q 0)‖ = 1; rw [q0, h3])
    (by
      show (kap ζ (Q 0)).im < 0
      rw [q0, hr]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity))
    (by show ‖kap ζ (Q 1)‖ = 1; rw [q1, h3])
    (by
      show 0 < (kap ζ (Q 1)).im
      rw [q1, hr]
      exact div_pos (by linarith) (by positivity))
  exact ⟨s, hs, t, ht, kap_inj hI (hP' s hs) (hQ' t ht) e⟩

/-- The slanted half ellipse from `0` to `m`. -/
def slant (β m t : ℝ) : ℂ := ⟨m / 2 * (1 - Real.cos (π * t)) - β * (m / 2 * Real.sin (π * t)), m / 2 * Real.sin (π * t)⟩

theorem slant_eq (β m t : ℝ) : ((slant β m t).re + β * (slant β m t).im - m / 2) ^ 2 + (slant β m t).im ^ 2 = (m / 2) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (π * t)
  simp only [slant]
  linear_combination (m / 2) ^ 2 * h

theorem slant_crosscut (β : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ a : Curve, Crosscut half a ∧ a.start = pt 0 ∧ a.finish = realPt m ∧ ∀ p ∈ a.trace, ∃ t, p = pt (slant β m t) := by
  have hc : Continuous (slant β m) := by
    have : slant β m = fun t : ℝ => ((m / 2 * (1 - Real.cos (π * t)) - β * (m / 2 * Real.sin (π * t)) : ℝ) : ℂ) +
        ((m / 2 * Real.sin (π * t) : ℝ) : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp only [slant, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
    rw [this]; fun_prop
  let p : RawCurve := ⟨fun u => pt (slant β m u), OnePoint.continuous_coe.comp (hc.comp continuous_subtype_val)⟩
  have hmem : ∀ u : unitInterval, π * (u : ℝ) ∈ Icc 0 π := fun u =>
    ⟨mul_nonneg Real.pi_pos.le u.2.1, mul_le_of_le_one_right Real.pi_pos.le u.2.2⟩
  have hpi : Function.Injective p := fun u v huv => by
    have h1 : slant β m u = slant β m v := OnePoint.coe_injective huv
    have h2 : m / 2 * (1 - Real.cos (π * u)) - β * (m / 2 * Real.sin (π * u)) =
        m / 2 * (1 - Real.cos (π * v)) - β * (m / 2 * Real.sin (π * v)) := congrArg Complex.re h1
    have h2' : m / 2 * Real.sin (π * u) = m / 2 * Real.sin (π * v) := congrArg Complex.im h1
    rw [h2'] at h2
    have h3 : Real.cos (π * u) = Real.cos (π * v) := by
      have := mul_left_cancel₀ (by positivity : m / 2 ≠ 0) (sub_left_injective h2); linarith
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hmem u) (hmem v) h3))
  have h0 : p 0 = pt 0 := by
    show pt (slant β m ((0 : unitInterval) : ℝ)) = _
    congr 1; apply Complex.ext <;> simp [slant]
  have h1 : p 1 = realPt m := by
    show pt (slant β m ((1 : unitInterval) : ℝ)) = pt (m : ℂ)
    congr 1; apply Complex.ext <;> simp [slant]
    ring
  have hsimp := N4_5B.simple_ofRaw hpi
  refine ⟨Curve.ofRaw p, ⟨hsimp, ?_, ?_, ?_⟩, by rw [N4_3Rep.start_ofRaw, h0],
    by rw [N4_3Rep.finish_ofRaw, h1], fun q hq => ?_⟩
  · rw [N4_5B.openTrace_ofRaw hpi]
    rintro _ ⟨u, hu, rfl⟩
    have h2 : 0 < π * (u : ℝ) := mul_pos Real.pi_pos hu.1
    have h3 : π * (u : ℝ) < π := by nlinarith [Real.pi_pos, hu.2]
    exact ⟨_, mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi h2 h3), rfl⟩
  · rw [N4_3Rep.start_ofRaw, h0, N17_2Far.isOpen_half.frontier_eq]
    have := N4_5B.realPt_mem_frontier 0
    simpa [realPt] using this
  · rw [N4_3Rep.finish_ofRaw, h1, N17_2Far.isOpen_half.frontier_eq]
    exact N4_5B.realPt_mem_frontier m
  · rw [N4_1.trace_ofRaw] at hq
    obtain ⟨u, rfl⟩ := hq
    exact ⟨u, rfl⟩

/-- **After a landing on the other side the chord does not come back** to the points which are joined to `b` off its past. -/
theorem no_return {c : Curve} (hc : c.Simple) (hc' : halfChord c) {b x t s : ℝ} {w : ℂ} (hb : 0 < b) (hx : b < x) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hxt : c.run t = realPt x) (hw : 0 < w.im) (hD : ∀ u ∈ Icc (0 : ℝ) 1, pt ((b : ℂ) + u * (w - b)) ∉ c.run '' Icc 0 t)
    (hs : s ∈ Icc (0 : ℝ) 1) (hsw : c.run s = pt w) : False := by
  have hcont : Continuous c.run := N17_2Window.continuous_run c
  have hts : t < s := by
    by_contra h
    exact hD 1 ⟨zero_le_one, le_rfl⟩ ⟨s, ⟨hs.1, not_lt.1 h⟩, by rw [hsw]; congr 1; push_cast; ring⟩
  have hin : ∀ u, c.run u ∈ closure half := fun u => hc'.2.2 (N9_8.run_mem_trace c u)
  let P : ℝ → Sph := fun u => if u ≤ 1 / 2 then pt ((b : ℂ) + ((2 * u : ℝ) : ℂ) * (w - b)) else c.run (s + (2 * u - 1) * (1 - s))
  have hP : Continuous P := by
    refine Continuous.if_le (OnePoint.continuous_coe.comp (by fun_prop)) (hcont.comp (by fun_prop)) continuous_id continuous_const ?_
    rintro u rfl
    show pt _ = c.run _
    rw [show s + (2 * (1 / 2) - 1) * (1 - s) = s by ring, hsw]
    congr 1; push_cast; ring
  obtain ⟨u, hu, v, hv, e⟩ := cross (P := P) (Q := fun v => c.run (t * (1 - v))) (b := b) (x := x) (y := 0) hP.continuousOn
    (hcont.comp (by fun_prop)).continuousOn
    (fun u hu => by
      by_cases h : u ≤ 1 / 2
      · simp only [P, h, ite_true]
        refine mem_shut.2 ?_
        simp
        exact mul_nonneg (by linarith [hu.1]) hw.le
      · simp only [P, h, ite_false]; exact hin _)
    (fun v _ => hin _) (by simp [P, realPt])
    (by
      show (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_right (by norm_num), show s + (2 * 1 - 1) * (1 - s) = 1 by ring]; exact hc'.2.1)
    (by show c.run (t * (1 - 0)) = _; rw [sub_zero, mul_one, hxt])
    (by show c.run (t * (1 - 1)) = _; rw [sub_self, mul_zero, show c.run 0 = pt 0 from hc'.1]; simp [realPt]) hx hb
  have hv' : t * (1 - v) ∈ Icc 0 t := ⟨mul_nonneg ht.1.le (by linarith [hv.2]), mul_le_of_le_one_right ht.1.le (by linarith [hv.1])⟩
  by_cases h : u ≤ 1 / 2
  · simp only [P, h, ite_true] at e
    exact hD (2 * u) ⟨by linarith [hu.1], by linarith⟩ ⟨_, hv', e.symm⟩
  · simp only [P, h, ite_false] at e
    have h1 : 0 ≤ (2 * u - 1) * (1 - s) := mul_nonneg (by linarith) (by linarith [hs.2])
    have h2 : (2 * u - 1) * (1 - s) ≤ 1 - s := mul_le_of_le_one_left (by linarith [hs.2]) (by linarith [hu.2])
    have h3 := hc ⟨by linarith [hs.1], by linarith⟩ ⟨hv'.1, hv'.2.trans ht.2⟩ e
    linarith [hv'.2]

/-- **A chord misses a compact subset of the half-plane with positive probability.** -/
theorem chord_clear {k l r : ℝ} (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : r < avoid k) {K : Set ℂ} (hK : IsCompact K)
    (hKH : ∀ z ∈ K, 0 < z.im) : adjLaw k l r {c | Disjoint c.trace (pt '' K)} ≠ 0 := by
  -- constants
  obtain ⟨R, δ, hR, hδ, hKR⟩ : ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ z ∈ K, |z.re| ≤ R ∧ δ ≤ z.im ∧ z.im ≤ R := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 1, one_pos, one_pos, fun z hz => hz.elim⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨z₀, hz₀, hm⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
    refine ⟨max R 1, z₀.im, by positivity, hKH _ hz₀, fun z hz => ⟨?_, hm hz, ?_⟩⟩
    · exact (Complex.abs_re_le_norm z).trans ((hR z hz).trans (le_max_left _ _))
    · exact ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans ((hR z hz).trans (le_max_left _ _))
  set β := 2 * R / δ with hβ
  have hβ0 : 0 < β := by positivity
  have hβδ : β * δ = 2 * R := by rw [hβ]; field_simp
  set m := 4 * ((1 + β) * R) with hm
  have hm0 : 0 < m := by positivity
  set F : ℂ → ℝ := fun z => (z.re + β * z.im - m / 2) ^ 2 + z.im ^ 2 with hF
  have hFK : ∀ z ∈ K, F z < (m / 2) ^ 2 := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hKR z hz
    have h4 := abs_le.1 h1
    have h5 : R ≤ z.re + β * z.im := by nlinarith [mul_le_mul_of_nonneg_left h2 hβ0.le]
    have h6 : z.re + β * z.im ≤ m / 4 := by
      have := mul_le_mul_of_nonneg_left h3 hβ0.le
      rw [hm]; linarith [h4.2]
    have h7 : z.im ^ 2 ≤ (z.re + β * z.im) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    simp only [hF]
    set X := z.re + β * z.im with hX
    nlinarith [mul_nonneg (show (0:ℝ) ≤ X by linarith) (sub_nonneg.2 h6), mul_pos hm0 (show (0:ℝ) < X by linarith)]
  -- the cone over the compact set
  set b : ℝ := m / 2 with hb
  set D : Set ℂ := (fun q : ℝ × ℂ => (b : ℂ) + (q.1 : ℂ) * (q.2 - b)) '' (Icc (0 : ℝ) 1 ×ˢ K) with hD
  have hDc : IsCompact D := (isCompact_Icc.prod hK).image (by fun_prop)
  have hFD : ∀ z ∈ D, F z < (m / 2) ^ 2 := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have h1 := hFK w hw
    have h2 : F ((b : ℂ) + (u : ℂ) * (w - b)) = u ^ 2 * F w := by
      simp only [hF, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero, zero_add, hb]
      ring
    show F ((b : ℂ) + (u : ℂ) * (w - b)) < _
    rw [h2]
    have h3 : 0 ≤ F w := by simp only [hF]; positivity
    have h4 : u ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
    nlinarith
  obtain ⟨a, ha, ha0, ha1, hat⟩ := slant_crosscut β hm0
  set T : Region := (pt '' D)ᶜ with hT
  have hTo : IsOpen T := (hDc.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have haT : a.trace ⊆ T := by
    rintro p hp ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ := hat _ hp
    have h1 : z = slant β m t := OnePoint.coe_injective ht
    have h2 := hFD z hz
    rw [h1] at h2
    exact absurd (slant_eq β m t) h2.ne
  have hread : OpenReading (Word.adjacent l r) .right (Ioi b) r := by
    refine ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => ?_, fun x _ => ?_⟩
    · show 0 < (1 : ℝ) * x
      have : b < x := hx
      have : 0 < b := by positivity
      linarith
    · exact N3_2.cum_adjacent_side l r .right (abs_nonneg x)
  have hb0 : 0 < b := by positivity
  obtain ⟨B, -, hB, hpos⟩ := N5_4Fin.n5_4 k _ hk (N15_7Fin.ready_adj hl hr) .right _ r hread
    (disjoint_left.2 fun x hx hm' => by
      have h1 := N15_5Fin.adjacent_marks l r hm'
      rw [mem_singleton_iff] at h1
      have h2 : b < x := hx
      linarith) ⟨by unfold crit; linarith [hk.2], h⟩ a ha ha0
    ⟨m, show b < m by rw [hb]; linarith, ha1.symm⟩ T univ hTo haT univ_mem
  refine (hpos.trans_le (measure_mono_ae ?_)).ne'
  filter_upwards [N3_2.good_adjacent ⟨hk.1, hk.2.le⟩ hl hr] with y hy hyB
  obtain ⟨t, ht, ⟨x, hx, hxe⟩, hin, -⟩ := hB hyB
  refine disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨w, hw, e⟩
  refine no_return hy.1 hy.2 hb0 hx ht hxe.symm (hKH w hw) (fun u hu hh => ?_) hs e.symm
  exact hin hh ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩

end IGBlueprint.Lib.N37_4Fin
