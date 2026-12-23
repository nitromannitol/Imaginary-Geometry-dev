import IGBlueprint.Lib.N59_2FinStem

/-!
# Node 59.2: the readings of the deck translates of a stem

`shift_read`: the translate by `T_n` of a stem with cover readings `b` has cover readings
`b - n * period k`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin


theorem sh_sh (n : ℤ) {w : ℂ} (hw : 0 < w.im) : sh n (sh (-n) w) = w := by
  have h := shift_neg' n (pt w)
  rw [shift_H _ hw, shift_H _ (sh_mem _ hw)] at h
  exact pt_inj h

theorem cv_sh {u : ℂ} (hu : u ∈ H) (n : ℤ) {v : ℂ} (hv : 0 < v.im) : cv u (sh n v) = cv u v := by
  have h1 := sh_mem n hv
  rw [cv_eq hu (ne_zero_of_im h1) (ne_one_of_norm (norm_ec_lt h1)), ec_sh n hv,
    cv_eq hu (ne_zero_of_im hv) (ne_one_of_norm (norm_ec_lt hv))]

/-- The denominator at a real point. -/
theorem den_real (n : ℤ) (v : ℝ) : (1 - 2 * π * n * (v:ℂ)) = ((1 - 2 * π * n * v : ℝ) : ℂ) := by
  push_cast; ring

theorem sh_real (n : ℤ) (v : ℝ) : sh n v = ((v / (1 - 2 * π * n * v) : ℝ) : ℂ) := by
  unfold sh; rw [den_real]; push_cast; ring

theorem continuousAt_sh (n : ℤ) {v : ℂ} (hv : 1 - 2 * π * n * v ≠ 0) : ContinuousAt (sh n) v :=
  (hasDerivAt_sh n hv).continuousAt

theorem tendsto_shArg (n : ℤ) {v : ℝ} (hv : 0 < 1 - 2 * π * n * v) :
    Tendsto (shArg n) (𝓝 (v:ℂ)) (𝓝 0) := by
  have h1 : 1 - 2 * π * n * (v:ℂ) ∈ Complex.slitPlane := by
    rw [den_real]; exact Complex.ofReal_mem_slitPlane.2 hv
  have h2 : ContinuousAt (fun v : ℂ => (1 - 2 * π * n * v).arg) (v:ℂ) :=
    ContinuousAt.comp (g := Complex.arg) (f := fun v : ℂ => 1 - 2 * π * n * v)
      (Complex.continuousAt_arg h1) (by fun_prop)
  have h3 := (h2.const_mul 2).neg
  have h4 : shArg n v = 0 := by
    unfold shArg
    rw [den_real, Complex.arg_ofReal_of_nonneg hv.le]; simp
  have h5 : ContinuousAt (shArg n) (v:ℂ) := h3
  rw [← h4]; exact h5

variable {A : Curve}

theorem finish_ne (hA : Stem A) : A.finish ≠ pole := fun h1 =>
  pole_notMem hA.trace_sub (h1 ▸ run_mem A zero_le_one le_rfl)

/-- **The translate of a stem and the stem are matched by the inverse translation.** -/
theorem shift_matched (hA : Stem A) (n : ℤ) :
    Matched (A.map (coverShift n)).driver A.driver (hf (A.map (coverShift n))) (hf A)
      (A.map (coverShift n)).hydroArg A.hydroArg (sh (-n)) (shArg (-n)) := by
  set A' := A.map (coverShift n) with hA'def
  have hA' : Stem A' := hA.map n
  have cA := hA'.chart
  have cB := hA.chart
  have htr : A'.trace = coverShift n '' A.trace := map_shift_trace A n
  -- the translation takes the exterior to the exterior
  have hiff : ∀ w : ℂ, 0 < w.im → (sh (-n) w ∈ A.finiteTrace ↔ w ∈ A'.finiteTrace) := by
    intro w hw
    show pt (sh (-n) w) ∈ A.trace ↔ pt w ∈ A'.trace
    rw [htr, ← shift_H _ hw]
    constructor
    · exact fun h => ⟨_, h, shift_neg' n _⟩
    · rintro ⟨x, hx, hx'⟩
      rw [← hx', coverShift_neg]; exact hx
  have hB : ext A = H \ A.finiteTrace := hA.ext_eq
  have hA2 : ext A' = H \ A'.finiteTrace := hA'.ext_eq
  have htipH := tip_mem hA'.exposed
  -- a ball at the tip
  obtain ⟨r, hr, hrH⟩ : ∃ r > 0, ∀ z ∈ ball (A'.driver : ℂ) r ∩ Hc, 0 < (hf A' z).im := by
    have h1 := (cA.cont A'.driver (ofReal_mem_Hc _)).eventually
      (by rw [cA.tip]; exact isOpen_uh.mem_nhds htipH)
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨r, hr, h2⟩
  -- the sign of the reference point
  obtain ⟨σ, hσ, hσn⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * n := by
    rcases le_total 0 n with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact_mod_cast h⟩
    · exact ⟨-1, Or.inr rfl, by
        have : (n:ℝ) ≤ 0 := by exact_mod_cast h
        linarith⟩
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hden : ∀ v : ℝ, 0 < σ * v → 0 < 1 - 2 * π * ((-n : ℤ) : ℝ) * v := by
    intro v hv
    have h1 : 0 ≤ (σ * n) * (σ * v) := mul_nonneg hσn hv.le
    have h2 : (σ * n) * (σ * v) = n * v := by linear_combination (n * v : ℝ) * hσσ
    rw [h2] at h1
    push_cast
    nlinarith [Real.pi_pos]
  have hsv : ∀ v : ℝ, 0 < σ * v → 0 < σ * (v / (1 - 2 * π * ((-n : ℤ) : ℝ) * v)) := by
    intro v hv
    rw [← mul_div_assoc]; exact div_pos hv (hden v hv)
  obtain ⟨N, hN⟩ := cA.far (big_ext hA'.trace_sub) hσ1 0
  obtain ⟨N', hN'⟩ := cB.far (big_ext hA.trace_sub) hσ1 0
  set q : ℝ := σ * (max (max N N') (max |A'.driver| |A.driver|) + 2) with hq
  have hσq : σ * q = max (max N N') (max |A'.driver| |A.driver|) + 2 := by
    rw [hq, ← mul_assoc, hσσ, one_mul]
  have hNq : N + 2 ≤ σ * q := by
    rw [hσq]; linarith [(le_max_left N N').trans (le_max_left _ (max |A'.driver| |A.driver|))]
  have hNq' : N' + 2 ≤ σ * q := by
    rw [hσq]; linarith [(le_max_right N N').trans (le_max_left _ (max |A'.driver| |A.driver|))]
  have hdA : |A'.driver| + 2 ≤ σ * q := by
    rw [hσq]; linarith [(le_max_left |A'.driver| |A.driver|).trans (le_max_right (max N N') _)]
  have hdB : |A.driver| + 2 ≤ σ * q := by
    rw [hσq]; linarith [(le_max_right |A'.driver| |A.driver|).trans (le_max_right (max N N') _)]
  -- real points near the reference point
  have hball : ∀ y : ℝ, (y:ℂ) ∈ ball (q:ℂ) 1 → N < σ * y := by
    intro y hy
    rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq] at hy
    simp only [Complex.ofReal_re] at hy
    have h1 : |σ * (y - q)| < 1 := by rw [abs_mul, hσ1, one_mul]; exact hy
    have := (abs_lt.1 h1).1
    rw [mul_sub] at this
    linarith
  have hreal : ∀ y : ℝ, N < σ * y → ∃ v : ℝ, hf A' y = v ∧ 0 < σ * v := by
    intro y hy
    obtain ⟨h1, h2, -⟩ := hN y hy
    exact ⟨(hf A' y).re, Complex.ext (by simp) (by simp [h1]), h2⟩
  have hqN : N < σ * q := by linarith
  obtain ⟨v, hv, hv0⟩ := hreal q hqN
  have hw : sh (-n) (hf A' q) = ((v / (1 - 2 * π * ((-n : ℤ) : ℝ) * v) : ℝ) : ℂ) := by
    rw [hv]; exact sh_real (-n) v
  -- real points of the correct sign are untouched
  have hunt : ∀ w : ℝ, 0 < σ * w → ∃ r > 0, ball (w:ℂ) r ∩ H ⊆ ext A := by
    intro w hw
    have h1 : (w:ℂ) ∉ A.finiteTrace := by
      intro h
      rcases hA.sub _ h with h2 | h2
      · have : w = 0 := by exact_mod_cast pt_inj h2
        rw [this] at hw; simp at hw
      · have := mem_half.1 h2; simp at this
    obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 (isCompact_slit hA.trace_sub).isClosed.isOpen_compl _ h1
    exact ⟨r, hr, fun z hz => by rw [hB]; exact ⟨hz.2, h2 hz.1⟩⟩
  refine exists_transfer (U := H) (r := r) (q := q) (s := 1) cA cB (lift_shift (-n)) isOpen_uh
    ((convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0).isPreconnected)
    Subset.rfl ?_ ?_ hr inter_subset_right ?_ ?_ ?_ one_pos inter_subset_right ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- into the exterior
    intro z hz
    have h1 := cA.maps hz
    rw [hA2] at h1
    rw [hB]
    exact ⟨sh_mem _ h1.1, fun h2 => h1.2 ((hiff _ h1.1).1 h2)⟩
  · intro z hz w hw h
    have h1 : 0 < (hf A' z).im := cA.sub (cA.maps hz)
    have h2 : 0 < (hf A' w).im := cA.sub (cA.maps hw)
    refine cA.injOn hz hw ?_
    rw [← sh_sh n h1, ← sh_sh n h2]
    exact congrArg (sh n) h
  · intro z hz
    exact ContinuousAt.comp_continuousWithinAt (continuousAt_sh _ (den_ne _ (hrH z hz)))
      ((cA.cont z hz.2).mono inter_subset_right)
  · have h1 : pt (sh (-n) (value A'.finish)) = A.finish := by
      rw [← shift_H _ htipH, pt_value (finish_ne hA'), hA'def, map_shift_finish, coverShift_neg]
    rw [← h1]; rfl
  · intro y hy h
    have h1 := hrH y ⟨hy, ofReal_mem_Hc y⟩
    rw [hB] at h
    refine cA.real_notMem y ?_
    rw [hA2]
    exact ⟨h1, fun h2 => h.2 ((hiff _ h1).2 h2)⟩
  · intro z hz
    refine ContinuousAt.comp_continuousWithinAt (continuousAt_sh _ ?_)
      ((cA.cont z hz.2).mono inter_subset_right)
    rcases (show (0:ℝ) ≤ z.im from hz.2).eq_or_lt with h | h
    · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have hb := hz.1
      rw [hz'] at hb ⊢
      obtain ⟨v', hv', hv0'⟩ := hreal _ (hball _ hb)
      rw [hv', den_real]
      exact Complex.ofReal_ne_zero.2 (hden v' hv0').ne'
    · exact den_ne _ (cA.sub (cA.maps h))
  · intro y hy h
    obtain ⟨v', hv', -⟩ := hreal _ (hball _ hy)
    have h1 : 0 < (sh (-n) (hf A' y)).im := cB.sub h
    rw [hv', sh_real, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  · exact cA.flat q (hN q hqN).1 (hN q hqN).2.2
  · have h1 := cA.tendsto_real q
    rw [hv] at h1
    exact (tendsto_shArg (-n) (hden v hv0)).comp h1
  · rw [hw]; exact Complex.ofReal_im _
  · rw [hw]; exact hunt _ (hsv v hv0)
  · intro y hy
    rw [hw] at hy
    have hqN' : N' < σ * q := by linarith
    obtain ⟨h1, h2, -⟩ := hN' q hqN'
    have h3 : hf A q = (((hf A q).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1])
    have hI : IsPreconnected {w : ℝ | 0 < σ * w} :=
      (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul σ) 0).isPreconnected
    have h4 := cB.same_side (tip_mem hA.exposed) hI hunt h2 (hsv v hv0) h3 hy
    have h5 : 0 < σ * (q - A'.driver) := by
      have : σ * A'.driver ≤ |A'.driver| := by
        refine (le_abs_self _).trans ?_; rw [abs_mul, hσ1, one_mul]
      rw [mul_sub]; linarith
    have h6 : 0 < σ * (q - A.driver) := by
      have : σ * A.driver ≤ |A.driver| := by
        refine (le_abs_self _).trans ?_; rw [abs_mul, hσ1, one_mul]
      rw [mul_sub]; linarith
    have h7 : 0 < σ * (y - A.driver) := by
      by_contra h8
      push Not at h8
      have : (σ * (q - A.driver)) * (σ * (y - A.driver)) = (q - A.driver) * (y - A.driver) := by
        linear_combination ((q - A.driver) * (y - A.driver)) * hσσ
      nlinarith
    have h8 : (σ * (q - A'.driver)) * (σ * (y - A.driver)) = (q - A'.driver) * (y - A.driver) := by
      linear_combination ((q - A'.driver) * (y - A.driver)) * hσσ
    rw [← h8]; exact mul_pos h5 h7

/-- **59.2, part 1, first clause.** -/
theorem shift_read (hA : Stem A) (n : ℤ) {k : ℝ} {u : ℂ} (hu : u ∈ H) {h : HField} {b : Side → ℝ}
    (hr : A.coverRead k u h b) :
    (A.map (coverShift n)).coverRead k u h (fun s => b s - n * period k) := by
  have hA' := hA.map n
  obtain ⟨-, ε, hε, h1⟩ := (readsAtTip_iff hA.trace_sub hA.start_im).1 hr
  refine (readsAtTip_iff hA'.trace_sub hA'.start_im).2 ⟨hA'.fresh, ?_⟩
  have hfA : MapsTo (hf (A.map (coverShift n))) H H := hA'.chart.maps.mono_right hA'.chart.sub
  obtain ⟨ε', hε', h2⟩ := transfer_read (shift_matched hA n) hfA (PA := localCoord (coverOut u))
    (PB := localCoord (coverOut u)) (αA := coverArgument) (αB := coverArgument) n
    (fun z hz => (cv_sh hu (-n) hz).symm)
    (fun z hz => by
      have := shift_argument (-n) (v := z) hz
      rwa [neg_neg] at this) hε h1
  refine ⟨ε', hε', ?_⟩
  have h3 : (fun s => b s - n * period k) = fun s => b s - chi k * (n * (2 * π)) := by
    funext s; unfold period; ring
  rw [h3]; exact h2

end IGBlueprint.Lib.N59_2Fin
