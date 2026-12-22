import IGBlueprint.Lib.N34_4PinchMatched

/-!
# 34.4: the two walls receive a line at an end of a room

`pinch_walls`: a line that comes from inside a room to its entry or exit, and obeys the meeting rule
with both walls as receivers, is at the exit and leaves along the wall of its own offset class.

Flatten a wall. The images of large points of the lens lie in one closed half plane, which fixes the
side from which the line arrives, and the winding lemma `pinch_core` identifies the integers of the
two branches. At the exit the two integers `n - m` of the walls agree, at the entry they differ by
one.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4

/-- The closed upper half plane without the origin. -/
def halfT : Set ℂ := {x | 0 ≤ x.im ∧ x ≠ 0}

lemma mem_halfT {x : ℂ} : x ∈ halfT ↔ 0 ≤ x.im ∧ x ≠ 0 := Iff.rfl

lemma ofReal_mem_halfT {x : ℝ} (hx : x ≠ 0) : (x : ℂ) ∈ halfT :=
  ⟨by simp, by exact_mod_cast hx⟩

lemma arg_continuousOn_halfT : ContinuousOn Complex.arg halfT := by
  rintro z ⟨him, h0⟩
  by_cases hs : z ∈ slitPlane
  · exact (Complex.continuousAt_arg hs).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_not] at hs
    have hre : z.re < 0 := lt_of_le_of_ne (not_lt.1 hs.1) fun h => h0 (Complex.ext h hs.2)
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2).mono fun w hw => hw.1

lemma polar_closed {I : Set ℝ} (hI : I ⊆ Ioi 0) :
    (fun p : ℝ × ℝ => (p.1 : ℂ) * cis p.2) '' (I ×ˢ Icc 0 π) = {z | z ∈ halfT ∧ ‖z‖ ∈ I} := by
  ext z
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    have hr0 : (0 : ℝ) < r := hI hr
    have hn : ‖(r : ℂ) * cis θ‖ = r := by
      rw [norm_mul, show ‖cis θ‖ = 1 from Complex.norm_exp_ofReal_mul_I θ, mul_one,
        Complex.norm_of_nonneg hr0.le]
    refine ⟨⟨?_, ?_⟩, by rw [hn]; exact hr⟩
    · rw [Complex.im_ofReal_mul, show (cis θ).im = Real.sin θ from Complex.exp_ofReal_mul_I_im θ]
      exact mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    · intro h
      rw [show (r : ℂ) * cis θ = 0 from h, norm_zero] at hn
      exact hr0.ne hn
  · rintro ⟨⟨him, h0⟩, hn⟩
    exact ⟨(‖z‖, z.arg), ⟨hn, Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi z⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩

lemma polar_preconnected {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J) :
    IsPreconnected ((fun p : ℝ × ℝ => (p.1 : ℂ) * cis p.2) '' (I ×ˢ J)) :=
  (hI.prod hJ).isPreconnected.image _ (by unfold cis; fun_prop)

lemma closed_preconnected {I : Set ℝ} (hI : Convex ℝ I) (h0 : I ⊆ Ioi 0) :
    IsPreconnected {z : ℂ | z ∈ halfT ∧ ‖z‖ ∈ I} := by
  rw [← polar_closed h0]
  exact polar_preconnected hI (convex_Icc _ _)

/-- A continuous function with values in full turns is constant on a connected set. -/
lemma const_turns_conn {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {g : X → ℝ} (hg : ContinuousOn g S) (h : ∀ x ∈ S, ∃ j : ℤ, g x = 2 * π * j) {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) : g a = g b := by
  have key : ∀ a ∈ S, ∀ b ∈ S, g a ≤ g b → g a = g b := by
    intro a ha b hb hab
    obtain ⟨i, hi⟩ := h a ha
    obtain ⟨j, hj⟩ := h b hb
    refine le_antisymm hab (le_of_not_gt fun hlt => ?_)
    have hij : i < j := by
      rw [hi, hj] at hlt
      exact_mod_cast lt_of_mul_lt_mul_left hlt Real.two_pi_pos.le
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have mid : g a + π ∈ Icc (g a) (g b) := by
      refine ⟨by linarith [Real.pi_pos], ?_⟩
      rw [hi, hj]
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le]
    obtain ⟨x, hx, ex⟩ := hS.intermediate_value ha hb hg mid
    obtain ⟨n, hn⟩ := h x hx
    rw [hn, hi] at ex
    have e2 : (2 * (n : ℝ)) * π = (2 * (i : ℝ) + 1) * π := by linear_combination ex
    have e3 : 2 * (n : ℝ) = 2 * (i : ℝ) + 1 := mul_right_cancel₀ Real.pi_ne_zero e2
    have e4 : 2 * n = 2 * i + 1 := by exact_mod_cast e3
    omega
  rcases le_total (g a) (g b) with h' | h'
  · exact key a ha b hb h'
  · exact (key b hb a ha h').symm

lemma argOf_conj {θ : ℝ} {z : ℂ} (h : ArgOf θ z) : ArgOf (-θ) ((starRingEnd ℂ) z) := by
  refine ⟨by simpa using h.1, ?_⟩
  have e : (starRingEnd ℂ) (cis θ) = cis (-θ) := by
    unfold cis
    rw [← Complex.exp_conj]
    simp
  have := congrArg (starRingEnd ℂ) h.2
  rw [map_mul, e, Complex.conj_ofReal] at this
  rwa [Complex.norm_conj]

lemma argOf_halfArg (e : Side) {z : ℂ} (hz : z ≠ 0) : ArgOf (Flattening.halfArg e z) z := by
  cases e
  · have h := argOf_conj (argOf_arg (z := (starRingEnd ℂ) z) (by simpa using hz))
    rw [Complex.conj_conj] at h
    exact h
  · exact argOf_arg hz

/-- The side of a flattened lens: the images of the large half circle around a point of a flattened
boundary segment turn by half a turn. -/
lemma side_sign {G : ℂ → ℂ} {Θ : ℂ → ℂ → ℝ}
    (hΘc : ContinuousOn (fun p : ℂ × ℂ => Θ p.1 p.2) {p | p.1 ∈ halfT ∧ p.2 ∈ halfT ∧ p.1 ≠ p.2})
    (harg : ∀ x ∈ halfT, ∀ y ∈ halfT, x ≠ y → ArgOf (Θ x y) ((G y - G x) / (y - x)))
    {x0 δ c0 : ℝ} (hδ : 0 < δ) (hx : δ < |x0|) (j : ℤ) (hc : c0 = j * π)
    (h0 : (G (x0 : ℂ)).im = 0) (h1 : Θ x0 ((x0 + δ : ℝ) : ℂ) = c0)
    (h2 : Θ x0 ((x0 - δ : ℝ) : ℂ) = c0)
    (hV : ∀ θ ∈ Ioo 0 π, (G (x0 + δ * cis θ)).im ≠ 0) :
    0 < Real.cos c0 * (G (x0 + δ * cis (π / 2))).im := by
  set y : ℝ → ℂ := fun θ => x0 + δ * cis θ with hy
  have hx0 : x0 ≠ 0 := fun h => by
    rw [h, abs_zero] at hx
    exact lt_asymm hδ hx
  have hxT : (x0 : ℂ) ∈ halfT := ofReal_mem_halfT hx0
  have hncis : ∀ θ : ℝ, ‖(δ : ℂ) * cis θ‖ = δ := fun θ => by
    rw [norm_mul, show ‖cis θ‖ = 1 from Complex.norm_exp_ofReal_mul_I θ, mul_one,
      Complex.norm_of_nonneg hδ.le]
  have hyim : ∀ θ, (y θ).im = δ * Real.sin θ := fun θ => by
    simp only [hy, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    rw [show (cis θ).im = Real.sin θ from Complex.exp_ofReal_mul_I_im θ]
  have hyT : ∀ θ ∈ Icc (0 : ℝ) π, y θ ∈ halfT := by
    intro θ hθ
    refine ⟨by rw [hyim]; exact mul_nonneg hδ.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2),
      fun h => ?_⟩
    have e : (δ : ℂ) * cis θ = -(x0 : ℂ) := by
      simp only [hy] at h
      linear_combination h
    have := congrArg norm e
    rw [hncis, norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hyne : ∀ θ, (x0 : ℂ) ≠ y θ := fun θ h => by
    have e : (δ : ℂ) * cis θ = 0 := by
      simp only [hy] at h
      linear_combination -h
    have := congrArg norm e
    rw [hncis, norm_zero] at this
    exact hδ.ne' this
  set φ : ℝ → ℝ := fun θ => Θ x0 (y θ) + θ with hφ
  have hφc : ContinuousOn φ (Icc 0 π) := by
    have hyc : Continuous y := by
      simp only [hy]
      unfold cis
      fun_prop
    exact (hΘc.comp (f := fun θ => ((x0 : ℂ), y θ)) (by fun_prop)
      (fun θ hθ => ⟨hxT, hyT θ hθ, hyne θ⟩)).add continuousOn_id
  have hφa : ∀ θ ∈ Icc (0 : ℝ) π, ArgOf (φ θ) (G (y θ) - G x0) := by
    intro θ hθ
    have A := harg x0 hxT (y θ) (hyT θ hθ) (hyne θ)
    have B : ArgOf θ (y θ - x0) := by
      rw [show y θ - x0 = (δ : ℂ) * cis θ by simp only [hy]; ring]
      exact argOf_polar hδ
    have C := argOf_times A B
    rwa [div_mul_cancel₀ _ (sub_ne_zero.2 (hyne θ).symm)] at C
  have him : ∀ θ ∈ Icc (0 : ℝ) π,
      (G (y θ)).im = ‖G (y θ) - G x0‖ * Real.sin (φ θ) := by
    intro θ hθ
    have h := congrArg Complex.im (hφa θ hθ).2
    rw [Complex.im_ofReal_mul,
      show (cis (φ θ)).im = Real.sin (φ θ) from Complex.exp_ofReal_mul_I_im _] at h
    rw [Complex.sub_im, h0, sub_zero] at h
    exact h
  have hsin : Real.sin c0 = 0 := by rw [hc]; exact Real.sin_int_mul_pi j
  have hne : ∀ θ ∈ Ioo (0 : ℝ) π, φ θ ≠ c0 ∧ φ θ ≠ c0 + π := by
    intro θ hθ
    have hθ' := Ioo_subset_Icc_self hθ
    have h := hV θ hθ
    change (G (y θ)).im ≠ 0 at h
    rw [him θ hθ'] at h
    constructor
    · intro e
      exact h (by rw [e, hsin, mul_zero])
    · intro e
      exact h (by rw [e, Real.sin_add_pi, hsin, neg_zero, mul_zero])
  have hφ0 : φ 0 = c0 := by
    have e : y 0 = ((x0 + δ : ℝ) : ℂ) := by simp [hy, cis]
    simp only [hφ, e, h1, add_zero]
  have hφπ : φ π = c0 + π := by
    have e : y π = ((x0 - δ : ℝ) : ℂ) := by
      simp only [hy, cis, Complex.exp_pi_mul_I]
      push_cast
      ring
    simp only [hφ, e, h2]
  have hpi := Real.pi_pos
  have hmid : π / 2 ∈ Ioo (0 : ℝ) π := ⟨by linarith, by linarith⟩
  have hmid' := Ioo_subset_Icc_self hmid
  have hlo : c0 < φ (π / 2) := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · obtain ⟨θ, hθ, e⟩ := intermediate_value_Icc (by linarith : π / 2 ≤ π)
        (hφc.mono (Icc_subset_Icc (by linarith) le_rfl))
        (show c0 ∈ Icc (φ (π / 2)) (φ π) from ⟨h.le, by rw [hφπ]; linarith⟩)
      refine (hne θ ⟨by linarith [hθ.1], lt_of_le_of_ne hθ.2 fun hθπ => ?_⟩).1 e
      rw [hθπ, hφπ] at e
      linarith
    · exact (hne _ hmid).1 h
  have hhi : φ (π / 2) < c0 + π := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · obtain ⟨θ, hθ, e⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ π / 2)
        (hφc.mono (Icc_subset_Icc le_rfl (by linarith)))
        (show c0 + π ∈ Icc (φ 0) (φ (π / 2)) from ⟨by rw [hφ0]; linarith, h.le⟩)
      refine (hne θ ⟨lt_of_le_of_ne hθ.1 fun hθ0 => ?_, by linarith [hθ.2]⟩).2 e
      rw [← hθ0, hφ0] at e
      linarith
    · exact (hne _ hmid).2 h.symm
  have hs : 0 < Real.sin (φ (π / 2) - c0) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsplit : Real.sin (φ (π / 2)) = Real.cos c0 * Real.sin (φ (π / 2) - c0) := by
    rw [show φ (π / 2) = (φ (π / 2) - c0) + c0 by ring, Real.sin_add, hsin, mul_zero, add_zero,
      add_sub_cancel_right]
    ring
  have hcos : Real.cos c0 ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq c0
    rw [hsin, h] at this
    norm_num at this
  have hnorm : 0 < ‖G (y (π / 2)) - G x0‖ := norm_pos_iff.2 (hφa _ hmid').1
  change 0 < Real.cos c0 * (G (y (π / 2))).im
  rw [him _ hmid', hsplit]
  have e : Real.cos c0 * (‖G (y (π / 2)) - G x0‖ * (Real.cos c0 * Real.sin (φ (π / 2) - c0)))
      = Real.cos c0 ^ 2 * (‖G (y (π / 2)) - G x0‖ * Real.sin (φ (π / 2) - c0)) := by ring
  rw [e]
  exact mul_pos (pow_two_pos_of_ne_zero hcos) (mul_pos hnorm hs)

/-- The winding lemma for a map whose large values have a continuous argument. -/
lemma pinch_core {G : ℂ → ℂ} {Θ : ℂ → ℂ → ℝ} {β : ℂ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hGc : ContinuousOn G halfT) (hG0 : ∀ x ∈ halfT, G x ≠ 0)
    (hlim : Tendsto G (cocompact ℂ ⊓ 𝓟 halfT) (𝓝 0))
    (hΘc : ContinuousOn (fun p : ℂ × ℂ => Θ p.1 p.2) {p | p.1 ∈ halfT ∧ p.2 ∈ halfT ∧ p.1 ≠ p.2})
    (harg : ∀ x ∈ halfT, ∀ y ∈ halfT, x ≠ y → ArgOf (Θ x y) ((G y - G x) / (y - x)))
    (hβc : ContinuousOn β {x | x ∈ halfT ∧ R < ‖x‖})
    (hβ : ∀ x ∈ halfT, R < ‖x‖ → ArgOf (β x) (-G x)) :
    ∃ k : ℤ, ∀ x ∈ halfT, R < ‖x‖ →
      Tendsto (fun M : ℝ => Θ x M) atTop (𝓝 (β x + 2 * π * k)) ∧
      Tendsto (fun M : ℝ => Θ x ((-M : ℝ) : ℂ)) atTop (𝓝 (β x - π + 2 * π * k)) := by
  have htop : Tendsto (fun M : ℝ => (M : ℂ)) atTop (cocompact ℂ ⊓ 𝓟 halfT) :=
    tendsto_inf.2 ⟨(Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).mono_left
      atTop_le_cocompact, tendsto_principal.2 ((eventually_gt_atTop 0).mono fun x hx =>
        ofReal_mem_halfT hx.ne')⟩
  have hbot : Tendsto (fun M : ℝ => ((-M : ℝ) : ℂ)) atTop (cocompact ℂ ⊓ 𝓟 halfT) :=
    tendsto_inf.2 ⟨(Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).mono_left
      (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact),
      tendsto_principal.2 ((eventually_gt_atTop 0).mono fun x hx =>
        ofReal_mem_halfT (neg_ne_zero.2 hx.ne'))⟩
  have annulus : ∀ r1 r2 : ℝ, R < r1 → r1 ≤ r2 → ∃ k : ℤ, ∀ x ∈ halfT, ‖x‖ ∈ Icc r1 r2 →
      Tendsto (fun M : ℝ => Θ x M) atTop (𝓝 (β x + 2 * π * k)) ∧
      Tendsto (fun M : ℝ => Θ x ((-M : ℝ) : ℂ)) atTop (𝓝 (β x - π + 2 * π * k)) := by
    intro r1 r2 hr1 h12
    have hr10 : 0 < r1 := hR.trans_lt hr1
    have hIcc : Icc r1 r2 ⊆ Ioi (0 : ℝ) := fun t ht => hr10.trans_le ht.1
    set K : Set ℂ := {z | z ∈ halfT ∧ ‖z‖ ∈ Icc r1 r2} with hK
    have hKc : IsCompact K := by
      rw [hK, ← polar_closed hIcc]
      exact (isCompact_Icc.prod isCompact_Icc).image (by unfold cis; fun_prop)
    have hKp : IsPreconnected K := closed_preconnected (convex_Icc _ _) hIcc
    have hr1K : (r1 : ℂ) ∈ K := by
      refine ⟨ofReal_mem_halfT hr10.ne', ?_⟩
      rw [Complex.norm_of_nonneg hr10.le]
      exact ⟨le_rfl, h12⟩
    obtain ⟨z0, hz0, hmin⟩ := hKc.exists_isMinOn ⟨_, hr1K⟩
      (f := fun z => ‖G z‖) (hGc.mono fun z hz => hz.1).norm
    set μ := ‖G z0‖ with hμ
    have hμ0 : 0 < μ := norm_pos_iff.2 (hG0 z0 hz0.1)
    obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, ∀ x ∈ halfT, M0 ≤ ‖x‖ → ‖G x‖ < μ := by
      have h := Metric.tendsto_nhds.1 hlim _ hμ0
      rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact] at h
      obtain ⟨M0, -, hM0⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h
      refine ⟨M0, fun x hx hn => ?_⟩
      have := hM0 (show x ∈ {y : ℂ | M0 ≤ ‖y‖} from hn) hx
      rwa [dist_zero_right] at this
    set M : ℝ := max M0 r2 with hM
    have hMr : r2 ≤ M := le_max_right _ _
    have hM0' : 0 ≤ M := (hr10.le.trans h12).trans hMr
    set Y : Set ℂ := {z | z ∈ halfT ∧ ‖z‖ ∈ Ioi M} with hY
    have hYp : IsPreconnected Y :=
      closed_preconnected (convex_Ioi _) fun t ht => hM0'.trans_lt ht
    have hsmall : ∀ x ∈ K, ∀ y ∈ Y, ‖G y / G x‖ < 1 ∧ ‖x / y‖ < 1 := by
      intro x hx y hy
      have h1 : ‖G y‖ < μ := hM0 y hy.1 ((le_max_left _ _).trans (le_of_lt hy.2))
      have h2 : μ ≤ ‖G x‖ := hmin hx
      have h3 : ‖x‖ < ‖y‖ := (hx.2.2.trans hMr).trans_lt hy.2
      constructor
      · rw [norm_div, div_lt_one (norm_pos_iff.2 (hG0 x hx.1))]
        exact h1.trans_le h2
      · rw [norm_div, div_lt_one (norm_pos_iff.2 hy.1.2)]
        exact h3
    have hslit : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ∈ slitPlane := by
      intro w hw
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      have := Complex.re_le_norm w
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hne1 : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ≠ 0 := fun w hw =>
      Complex.slitPlane_ne_zero (hslit w hw)
    set h : ℂ × ℂ → ℝ := fun p =>
      Θ p.1 p.2 - β p.1 + (p.2.arg + (1 - p.1 / p.2).arg) - (1 - G p.2 / G p.1).arg with hh
    have hhc : ContinuousOn h (K ×ˢ Y) := by
      have m1 : MapsTo Prod.fst (K ×ˢ Y) K := fun p hp => hp.1
      have m2 : MapsTo Prod.snd (K ×ˢ Y) Y := fun p hp => hp.2
      have c1 : ContinuousOn (fun p : ℂ × ℂ => Θ p.1 p.2) (K ×ˢ Y) := by
        refine hΘc.mono fun p hp => ⟨hp.1.1, hp.2.1, fun e => ?_⟩
        have h3 : ‖p.1‖ < ‖p.2‖ := (hp.1.2.2.trans hMr).trans_lt hp.2.2
        rw [e] at h3
        exact lt_irrefl _ h3
      have c2 : ContinuousOn (fun p : ℂ × ℂ => β p.1) (K ×ˢ Y) :=
        hβc.comp continuous_fst.continuousOn fun p hp => ⟨hp.1.1, hr1.trans_le hp.1.2.1⟩
      have c3 : ContinuousOn (fun p : ℂ × ℂ => p.2.arg) (K ×ˢ Y) :=
        arg_continuousOn_halfT.comp continuous_snd.continuousOn fun p hp => hp.2.1
      have c4 : ContinuousOn (fun p : ℂ × ℂ => (1 - p.1 / p.2).arg) (K ×ˢ Y) := by
        have q : ContinuousOn (fun p : ℂ × ℂ => 1 - p.1 / p.2) (K ×ˢ Y) :=
          continuousOn_const.sub (continuous_fst.continuousOn.div continuous_snd.continuousOn
            fun p hp => hp.2.1.2)
        intro p hp
        exact (Complex.continuousAt_arg (hslit _ (hsmall _ hp.1 _ hp.2).2)).comp_continuousWithinAt
          (f := fun p : ℂ × ℂ => 1 - p.1 / p.2) (q p hp)
      have c5 : ContinuousOn (fun p : ℂ × ℂ => (1 - G p.2 / G p.1).arg) (K ×ˢ Y) := by
        have g1 : ContinuousOn (fun p : ℂ × ℂ => G p.1) (K ×ˢ Y) :=
          hGc.comp continuous_fst.continuousOn fun p hp => hp.1.1
        have g2 : ContinuousOn (fun p : ℂ × ℂ => G p.2) (K ×ˢ Y) :=
          hGc.comp continuous_snd.continuousOn fun p hp => hp.2.1
        have q : ContinuousOn (fun p : ℂ × ℂ => 1 - G p.2 / G p.1) (K ×ˢ Y) :=
          continuousOn_const.sub (g2.div g1 fun p hp => hG0 _ hp.1.1)
        intro p hp
        exact (Complex.continuousAt_arg (hslit _ (hsmall _ hp.1 _ hp.2).1)).comp_continuousWithinAt
          (f := fun p : ℂ × ℂ => 1 - G p.2 / G p.1) (q p hp)
      exact ((c1.sub c2).add (c3.add c4)).sub c5
    have hturn : ∀ p ∈ K ×ˢ Y, ∃ j : ℤ, h p = 2 * π * j := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have h3 : ‖x‖ < ‖y‖ := (hx.2.2.trans hMr).trans_lt hy.2
      have hxy : x ≠ y := fun e => by
        rw [e] at h3
        exact lt_irrefl _ h3
      have hy0 : y ≠ 0 := hy.1.2
      have hGx : G x ≠ 0 := hG0 x hx.1
      have A := argOf_times (harg x hx.1 y hy.1 hxy)
        (argOf_times (argOf_arg hy0) (argOf_arg (hne1 _ (hsmall x hx y hy).2)))
      have B := argOf_times (hβ x hx.1 (hr1.trans_le hx.2.1))
        (argOf_arg (hne1 _ (hsmall x hx y hy).1))
      obtain ⟨j, hj⟩ := argOf_diff A B (by
        have e1 : y * (1 - x / y) = y - x := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hy0]
        have e2 : -G x * (1 - G y / G x) = G y - G x := by
          rw [neg_mul, mul_sub, mul_one, mul_div_cancel₀ _ hGx, neg_sub]
        rw [e1, e2, div_mul_cancel₀ _ (sub_ne_zero.2 hxy.symm)])
      refine ⟨j, ?_⟩
      simp only [hh]
      linarith
    have hMY : ((M + 1 : ℝ) : ℂ) ∈ Y := by
      refine ⟨ofReal_mem_halfT (by linarith : (0 : ℝ) < M + 1).ne', ?_⟩
      rw [Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ M + 1)]
      exact lt_add_one M
    obtain ⟨k, hk⟩ := hturn (r1, ((M + 1 : ℝ) : ℂ)) ⟨hr1K, hMY⟩
    have hconst : ∀ x ∈ K, ∀ y ∈ Y, h (x, y) = 2 * π * k := by
      intro x hx y hy
      rw [← hk]
      exact const_turns_conn (hKp.prod hYp) hhc hturn (mk_mem_prod hx hy) (mk_mem_prod hr1K hMY)
    refine ⟨k, fun x hx hxn => ?_⟩
    have hxK : x ∈ K := ⟨hx, hxn⟩
    have harg1 : ∀ z : ℕ → ℂ, True := fun _ => trivial
    have tail : ∀ (m : ℝ → ℂ), Tendsto m atTop (cocompact ℂ ⊓ 𝓟 halfT) →
        (∀ᶠ M' in atTop, m M' ∈ Y) →
        Tendsto (fun M' => (1 - x / m M').arg) atTop (𝓝 0) ∧
          Tendsto (fun M' => (1 - G (m M') / G x).arg) atTop (𝓝 0) := by
      intro m hm hmY
      have h1c : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
      have hinv : Tendsto (fun M' => (m M')⁻¹) atTop (𝓝 0) := by
        have h := (hm.mono_right inf_le_left)
        rw [← Metric.cobounded_eq_cocompact] at h
        exact Filter.tendsto_inv₀_cobounded.comp h
      constructor
      · have h : Tendsto (fun M' => 1 - x / m M') atTop (𝓝 1) := by
          have := (hinv.const_mul x).const_sub 1
          simpa [div_eq_mul_inv] using this
        have := h1c.tendsto.comp h
        rwa [Complex.arg_one] at this
      · have h : Tendsto (fun M' => 1 - G (m M') / G x) atTop (𝓝 1) := by
          have := ((hlim.comp hm).div_const (G x)).const_sub 1
          simpa using this
        have := h1c.tendsto.comp h
        rwa [Complex.arg_one] at this
    have big : ∀ᶠ M' : ℝ in atTop, (M' : ℂ) ∈ Y ∧ ((-M' : ℝ) : ℂ) ∈ Y := by
      filter_upwards [eventually_gt_atTop M] with M' hM'
      have h0 : 0 < M' := hM0'.trans_lt hM'
      refine ⟨⟨ofReal_mem_halfT h0.ne', ?_⟩, ofReal_mem_halfT (neg_ne_zero.2 h0.ne'), ?_⟩
      · rw [Complex.norm_of_nonneg h0.le]
        exact hM'
      · rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg h0.le]
        exact hM'
    constructor
    · obtain ⟨t1, t2⟩ := tail (fun M' => (M' : ℂ)) htop (big.mono fun _ h => h.1)
      have h := (t2.const_add (β x + 2 * π * k)).sub t1
      rw [add_zero, sub_zero] at h
      refine h.congr' ?_
      filter_upwards [big, eventually_gt_atTop 0] with M' hM' h0
      have := hconst x hxK _ hM'.1
      simp only [hh, Complex.arg_ofReal_of_nonneg h0.le] at this
      linarith
    · obtain ⟨t1, t2⟩ := tail (fun M' => ((-M' : ℝ) : ℂ)) hbot (big.mono fun _ h => h.2)
      have h := (t2.const_add (β x - π + 2 * π * k)).sub t1
      rw [add_zero, sub_zero] at h
      refine h.congr' ?_
      filter_upwards [big, eventually_gt_atTop 0] with M' hM' h0
      have := hconst x hxK _ hM'.2
      simp only [hh, Complex.arg_ofReal_of_neg (neg_lt_zero.2 h0)] at this
      linarith
  have hR1 : R < R + 1 := lt_add_one R
  have hR10 : 0 < R + 1 := by linarith
  have hbase : ((R + 1 : ℝ) : ℂ) ∈ halfT := ofReal_mem_halfT hR10.ne'
  have hbn : ‖((R + 1 : ℝ) : ℂ)‖ = R + 1 := Complex.norm_of_nonneg hR10.le
  obtain ⟨k0, hk0⟩ := annulus (R + 1) (R + 1) hR1 le_rfl
  refine ⟨k0, fun x hx hxn => ?_⟩
  obtain ⟨k, hk⟩ := annulus (min ‖x‖ (R + 1)) (max ‖x‖ (R + 1)) (lt_min hxn hR1)
    ((min_le_right _ _).trans (le_max_right _ _))
  have h1 := (hk _ hbase (by rw [hbn]; exact ⟨min_le_right _ _, le_max_right _ _⟩)).1
  have h2 := (hk0 _ hbase (by rw [hbn]; exact ⟨le_rfl, le_rfl⟩)).1
  have e := tendsto_nhds_unique h1 h2
  have ek : 2 * π * (k : ℝ) = 2 * π * (k0 : ℝ) := by linarith
  have := hk x hx ⟨min_le_left _ _, le_max_left _ _⟩
  rwa [ek] at this

/-- Near a time at which a flattening is straight, the angle is one whole number of turns. -/
lemma straight_angle {p : Passage} (hp : Tame p) {F : Flattening} {w : ℝ} (hF : F.straight p w) :
    ∃ d : ℝ, 0 < d ∧ (∃ m : ℤ, ∀ s ∈ Icc (w - d) (w + d), ∀ t ∈ Icc (w - d) (w + d), s < t →
        F.angle p s t = 2 * π * m) ∧
      (∀ t ∈ Icc (w - d) (w + d), (F.F (p.pos t)).im = 0) ∧
      StrictMonoOn (fun t => (F.F (p.pos t)).re) (Icc (w - d) (w + d)) := by
  obtain ⟨d0, hd0, -, -, hinj, hls⟩ := hp.arcs w
  obtain ⟨hFP, -, N, hN, hmono, hreal⟩ := hF
  obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 hN
  set d := min d0 (η / 2) with hd
  have hd' : 0 < d := lt_min hd0 (by linarith)
  have h1 : Icc (w - d) (w + d) ⊆ Icc (w - d0) (w + d0) :=
    Icc_subset_Icc (by linarith [min_le_left d0 (η / 2)]) (by linarith [min_le_left d0 (η / 2)])
  have h2 : Icc (w - d) (w + d) ⊆ N := fun t ht => hηN (by
    have := min_le_right d0 (η / 2)
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  refine ⟨d, hd', ?_, fun t ht => hreal t (h2 ht), hmono.mono h2⟩
  set S := secantDomain (Icc (w - d) (w + d)) with hS
  have hS0 : S ⊆ secantDomain (Icc (w - d0) (w + d0)) := fun x hx => ⟨h1 hx.1, h1 hx.2.1, hx.2.2⟩
  have hSc : Convex ℝ S := by
    have e : S = (Icc (w - d) (w + d) ×ˢ Icc (w - d) (w + d)) ∩ {x : ℝ × ℝ | x.1 - x.2 < 0} := by
      ext x
      simp only [hS, secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg, and_assoc]
    rw [e]
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).inter
      (convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) 0)
  have hne : ∀ x ∈ S, p.pos x.1 ≠ p.pos x.2 := fun x hx h =>
    hx.2.2.ne (hinj (hS0 hx).1 (hS0 hx).2.1 h)
  have hcont : ContinuousOn (fun x : ℝ × ℝ => F.angle p x.1 x.2) S := by
    refine (hls.1.mono hS0).add ?_
    have c : Continuous fun x : ℝ × ℝ => (p.pos x.1, p.pos x.2) :=
      (hp.cont.comp continuous_fst).prodMk (hp.cont.comp continuous_snd)
    exact hFP.1.comp c.continuousOn fun x hx => ⟨mem_univ _, mem_univ _, hne x hx⟩
  have hval : ∀ x ∈ S, ∃ j : ℤ, F.angle p x.1 x.2 = 2 * π * j := by
    intro x hx
    have A := hls.2 x (hS0 hx)
    have B := (hFP.2 (p.pos x.1) (mem_univ _) (p.pos x.2) (mem_univ _) (hne x hx)).1
    have C := argOf_times A B
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hne x hx).symm)] at C
    have hpos : (F.F (p.pos x.1)).re < (F.F (p.pos x.2)).re :=
      hmono (h2 hx.1) (h2 hx.2.1) hx.2.2
    have e : F.F (p.pos x.2) - F.F (p.pos x.1)
        = (((F.F (p.pos x.2)).re - (F.F (p.pos x.1)).re : ℝ) : ℂ) * cis 0 := by
      have h0 : cis 0 = 1 := by simp [cis]
      rw [h0, mul_one]
      refine Complex.ext (by simp) ?_
      rw [Complex.sub_im, hreal _ (h2 hx.1), hreal _ (h2 hx.2.1), Complex.ofReal_im, sub_zero]
    obtain ⟨j, hj⟩ := argOf_diff C (argOf_polar (ψ := 0) (sub_pos.2 hpos)) e
    exact ⟨j, by rw [show F.angle p x.1 x.2 = p.arg x.1 x.2 + F.L (p.pos x.1) (p.pos x.2) from rfl,
      hj, zero_add]⟩
  have hbase : ((w - d, w + d) : ℝ × ℝ) ∈ S :=
    ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, show w - d < w + d by linarith⟩
  obtain ⟨m, hm⟩ := hval _ hbase
  refine ⟨m, fun s hs t ht hst => ?_⟩
  have hmem : ((s, t) : ℝ × ℝ) ∈ S := ⟨hs, ht, hst⟩
  rw [← hm]
  exact const_turns_conn hSc.isPreconnected hcont hval hmem hbase

/-- A lens read at one of its ends `q`, through a chart of the half plane that sends infinity
to `q`. -/
structure EndView (g : ℂ → ℂ) (Λ : ℂ → ℂ → ℝ) (V : Set ℂ) (q : ℂ) : Prop where
  cont : ContinuousOn g halfT
  inj : InjOn g halfT
  ne : ∀ x ∈ halfT, g x ≠ q
  lim : Tendsto g (cocompact ℂ ⊓ 𝓟 halfT) (𝓝 q)
  interior : ∀ x : ℂ, 0 < x.im → g x ∈ V
  surj : ∀ᶠ z in 𝓝 q, z ∈ closure V → z ≠ q → ∃ y ∈ halfT, g y = z
  far : ∀ R : ℝ, ∀ᶠ z in 𝓝 q, ∀ x ∈ halfT, g x = z → R < ‖x‖
  turn : PairLift halfT g Λ

lemma ray_of_eventually (d : Side) {P : ℝ → Prop} (h : ∀ᶠ x in d.select atBot atTop, P x) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ d.ray, R < |x| → P x := by
  cases d
  · obtain ⟨a, ha⟩ := eventually_atBot.1 (show ∀ᶠ x in (atBot : Filter ℝ), P x from h)
    refine ⟨|a|, abs_nonneg _, fun x hx hR => ha x ?_⟩
    have hx0 : x < 0 := by
      have h0 : 0 < (-1 : ℝ) * x := hx
      linarith
    rw [abs_of_neg hx0] at hR
    have := neg_abs_le a
    linarith
  · obtain ⟨a, ha⟩ := eventually_atTop.1 (show ∀ᶠ x in (atTop : Filter ℝ), P x from h)
    refine ⟨|a|, abs_nonneg _, fun x hx hR => ha x ?_⟩
    have hx0 : 0 < x := by
      have h0 : 0 < (1 : ℝ) * x := hx
      linarith
    rw [abs_of_pos hx0] at hR
    have := le_abs_self a
    linarith

lemma eventually_ray (d : Side) (R : ℝ) :
    ∀ᶠ x : ℝ in d.select atBot atTop, x ∈ d.ray ∧ R < |x| := by
  cases d
  · show ∀ᶠ x : ℝ in atBot, x ∈ Side.left.ray ∧ R < |x|
    filter_upwards [eventually_lt_atBot (min 0 (-R))] with x hx
    have h0 : x < 0 := hx.trans_le (min_le_left _ _)
    refine ⟨show 0 < (-1 : ℝ) * x by linarith, ?_⟩
    rw [abs_of_neg h0]
    linarith [min_le_right 0 (-R)]
  · show ∀ᶠ x : ℝ in atTop, x ∈ Side.right.ray ∧ R < |x|
    filter_upwards [eventually_gt_atTop (max 0 R)] with x hx
    have h0 : 0 < x := (le_max_left _ _).trans_lt hx
    refine ⟨show 0 < (1 : ℝ) * x by linarith, ?_⟩
    rw [abs_of_pos h0]
    exact (le_max_right _ _).trans_lt hx

lemma ray_ne {d : Side} {x : ℝ} (hx : x ∈ d.ray) : x ≠ 0 := fun h => by
  have h0 : 0 < d.sign * x := hx
  rw [h, mul_zero] at h0
  exact lt_irrefl _ h0

/-- What one wall says about a line that reaches an end of a room. -/
lemma wall_data {g : ℂ → ℂ} {Λ : ℂ → ℂ → ℝ} {V : Set ℂ} {q : ℂ} (P : EndView g Λ V q)
    {a p : Passage} (ha : Tame a) (hp : Tame p) {u w : ℝ} (hau : a.pos u = q) (hpw : p.pos w = q)
    (hin : ∃ δ > 0, ∀ t ∈ Icc (u - δ) u, a.pos t ∈ closure V)
    (d : Side) {σ : ℝ → ℝ} (hσ : ∀ x ∈ d.ray, g (x : ℂ) = p.pos (σ x))
    {lw : Filter ℝ} (hlw : lw ≤ 𝓝[≠] w) (hσl : Tendsto σ (d.select atBot atTop) lw)
    {ε : ℝ} (j : ℤ) (hj : ε = j * π)
    (hcal : ∀ x ∈ d.ray, ∀ y ∈ d.ray, σ x < σ y → p.arg (σ x) (σ y) = Λ x y + ε)
    (hdis : ∀ z ∈ V, z ∉ range p.pos)
    {F : Flattening} (hF : F.straight p w) {e : Side} (he : F.fromSide e a u) {m n : ℤ}
    (hm : ∀ᶠ w' in 𝓝[>] w, F.angle p w w' = fullTurn * m)
    (hn : ∀ᶠ t in 𝓝[<] u, F.angle a t u = Flattening.halfArg e (-F.F (a.pos t)) + fullTurn * n) :
    e.sign = -Real.cos ε ∧ ∃ k : ℤ,
      (∀ᶠ x : ℝ in d.select atBot atTop,
        Flattening.halfArg e (-F.F (g x)) - d.select π 0 + 2 * π * k = 2 * π * m - ε) ∧
      (∀ᶠ t in 𝓝[<] u, ∃ y ∈ halfT, g y = a.pos t ∧
        Tendsto (fun M : ℝ => Λ y M) atTop (𝓝 (a.arg t u - 2 * π * ((n : ℝ) - k)))) := by
  have hft : fullTurn = 2 * π := rfl
  have hFP := hF.1
  have hF0 : F.F q = 0 := by
    rw [← hpw]
    exact hF.2.1
  set G : ℂ → ℂ := fun x => F.F (g x) with hG
  set Θ : ℂ → ℂ → ℝ := fun x y => Λ x y + F.L (g x) (g y) with hΘ
  have hGc : ContinuousOn G halfT := F.F.continuous.comp_continuousOn P.cont
  have hG0 : ∀ x ∈ halfT, G x ≠ 0 := fun x hx h0 => P.ne x hx (F.F.injective (h0.trans hF0.symm))
  have hGl : Tendsto G (cocompact ℂ ⊓ 𝓟 halfT) (𝓝 0) := by
    rw [← hF0]
    exact (F.F.continuous.tendsto q).comp P.lim
  have hΘc : ContinuousOn (fun p : ℂ × ℂ => Θ p.1 p.2)
      {p | p.1 ∈ halfT ∧ p.2 ∈ halfT ∧ p.1 ≠ p.2} := by
    refine P.turn.1.add ?_
    have h1 : ContinuousOn (fun p : ℂ × ℂ => (g p.1, g p.2))
        {p | p.1 ∈ halfT ∧ p.2 ∈ halfT ∧ p.1 ≠ p.2} :=
      (P.cont.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
        (P.cont.comp continuous_snd.continuousOn fun p hp => hp.2.1)
    exact hFP.1.comp h1 fun p hp => ⟨mem_univ _, mem_univ _,
      fun h => hp.2.2 (P.inj hp.1 hp.2.1 h)⟩
  have harg : ∀ x ∈ halfT, ∀ y ∈ halfT, x ≠ y → ArgOf (Θ x y) ((G y - G x) / (y - x)) := by
    intro x hx y hy hxy
    have hfxy : g x ≠ g y := fun h => hxy (P.inj hx hy h)
    have A := (P.turn.2 x hx y hy hxy).1
    have B := (hFP.2 (g x) (mem_univ _) (g y) (mem_univ _) hfxy).1
    have C := argOf_times A B
    have e : (g y - g x) / (y - x) * ((F.F (g y) - F.F (g x)) / (g y - g x))
        = (G y - G x) / (y - x) := by
      rw [div_mul_div_comm, mul_comm (y - x), mul_div_mul_left _ _ (sub_ne_zero.2 hfxy.symm)]
    rwa [e] at C
  have hsym : ∀ x ∈ halfT, ∀ y ∈ halfT, x ≠ y → Θ x y = Θ y x := by
    intro x hx y hy hxy
    have hfxy : g x ≠ g y := fun h => hxy (P.inj hx hy h)
    simp only [hΘ]
    rw [(P.turn.2 x hx y hy hxy).2, (hFP.2 (g x) (mem_univ _) (g y) (mem_univ _) hfxy).2]
  -- the straight window of the wall
  obtain ⟨d1, hd1, ⟨m0, hang⟩, hreal, hmono⟩ := straight_angle hp hF
  have hmm : m0 = m := by
    have h0 : ∀ᶠ w' in 𝓝[>] w, w' ∈ Ioo w (w + d1) := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨w', h1, h2⟩ := (hm.and h0).exists
    have h3 := hang w ⟨by linarith, by linarith⟩ w' ⟨by linarith [h2.1], h2.2.le⟩ h2.1
    rw [h1, hft] at h3
    exact_mod_cast (mul_left_cancel₀ Real.two_pi_pos.ne' h3).symm
  subst m0
  have hwd : Icc (w - d1) (w + d1) ∈ 𝓝 w := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨R1, hR1, hR1'⟩ := ray_of_eventually d
    (P := fun x => σ x ∈ Icc (w - d1) (w + d1) ∧ σ x ≠ w)
    ((hσl.mono_right hlw).eventually (show ∀ᶠ t in 𝓝[≠] w, t ∈ Icc (w - d1) (w + d1) ∧ t ≠ w from
      Filter.Eventually.and (nhdsWithin_le_nhds hwd) self_mem_nhdsWithin))
  have hΘw : ∀ x ∈ d.ray, R1 < |x| → ∀ y ∈ d.ray, R1 < |y| → x ≠ y →
      Θ x y = 2 * π * m - ε := by
    intro x hx hxR y hy hyR hxy
    have hxT : (x : ℂ) ∈ halfT := ofReal_mem_halfT (ray_ne hx)
    have hyT : (y : ℂ) ∈ halfT := ofReal_mem_halfT (ray_ne hy)
    have hxy' : (x : ℂ) ≠ (y : ℂ) := fun h => hxy (by exact_mod_cast h)
    have key : ∀ x ∈ d.ray, ∀ y ∈ d.ray, R1 < |x| → R1 < |y| → σ x < σ y →
        Θ x y = 2 * π * m - ε := by
      intro x hx y hy hxR hyR hlt
      have h1 := hang _ (hR1' x hx hxR).1 _ (hR1' y hy hyR).1 hlt
      rw [show F.angle p (σ x) (σ y) = p.arg (σ x) (σ y) + F.L (p.pos (σ x)) (p.pos (σ y)) from rfl,
        hcal x hx y hy hlt, ← hσ x hx, ← hσ y hy] at h1
      simp only [hΘ]
      linarith
    have hne : σ x ≠ σ y := fun h => by
      have : g (x : ℂ) = g (y : ℂ) := by rw [hσ x hx, hσ y hy, h]
      exact hxy' (P.inj hxT hyT this)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key x hx y hy hxR hyR h
    · rw [hsym _ hxT _ hyT hxy']
      exact key y hy x hx hyR hxR h
  -- the real axis near `0` is covered by the wall
  have hw0 : (F.F (p.pos w)).re = 0 := by rw [hpw, hF0, Complex.zero_re]
  have hlo : (F.F (p.pos (w - d1))).re < 0 := by
    have := hmono (show w - d1 ∈ Icc (w - d1) (w + d1) from ⟨le_rfl, by linarith⟩)
      (show w ∈ Icc (w - d1) (w + d1) from ⟨by linarith, by linarith⟩) (by linarith)
    simpa only [hw0] using this
  have hhi : 0 < (F.F (p.pos (w + d1))).re := by
    have := hmono (show w ∈ Icc (w - d1) (w + d1) from ⟨by linarith, by linarith⟩)
      (show w + d1 ∈ Icc (w - d1) (w + d1) from ⟨by linarith, le_rfl⟩) (by linarith)
    simpa only [hw0] using this
  set κ := min (-(F.F (p.pos (w - d1))).re) (F.F (p.pos (w + d1))).re with hκ
  have hκ0 : 0 < κ := lt_min (by linarith) hhi
  have haxis : ∀ z : ℂ, z.im = 0 → ‖z‖ < κ → ∃ t, F.F (p.pos t) = z := by
    intro z hz hzn
    have h1 := abs_le.1 (Complex.abs_re_le_norm z)
    have k1 : κ ≤ -(F.F (p.pos (w - d1))).re := min_le_left _ _
    have k2 : κ ≤ (F.F (p.pos (w + d1))).re := min_le_right _ _
    have hc : ContinuousOn (fun t => (F.F (p.pos t)).re) (Icc (w - d1) (w + d1)) :=
      (Complex.continuous_re.comp (F.F.continuous.comp hp.cont)).continuousOn
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc (by linarith : w - d1 ≤ w + d1) hc
      (show z.re ∈ Icc (F.F (p.pos (w - d1))).re (F.F (p.pos (w + d1))).re from
        ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    exact ⟨t, Complex.ext et (by rw [hreal t ht, hz])⟩
  obtain ⟨R2, hR2, hR2'⟩ : ∃ R2 : ℝ, 0 ≤ R2 ∧ ∀ x ∈ halfT, R2 < ‖x‖ → ‖G x‖ < κ := by
    have h := Metric.tendsto_nhds.1 hGl _ hκ0
    rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact] at h
    obtain ⟨R0, -, hR0⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h
    refine ⟨max R0 0, le_max_right _ _, fun x hx hn => ?_⟩
    have := hR0 (show x ∈ {y : ℂ | R0 ≤ ‖y‖} from (le_max_left _ _).trans hn.le) hx
    rwa [dist_zero_right] at this
  have hoff : ∀ y : ℂ, 0 < y.im → R2 < ‖y‖ → (G y).im ≠ 0 := by
    intro y hy hyn h0
    have hyT : y ∈ halfT := ⟨hy.le, fun h => by rw [h, Complex.zero_im] at hy; exact lt_irrefl _ hy⟩
    obtain ⟨t, et⟩ := haxis (G y) h0 (hR2' y hyT hyn)
    exact hdis _ (P.interior y hy) ⟨t, F.F.injective et⟩
  -- the side
  set c0 : ℝ := 2 * π * m - ε with hc0
  have hc0j : c0 = ((2 * m - j : ℤ) : ℝ) * π := by
    rw [hc0, hj]
    push_cast
    ring
  have hcos : Real.cos c0 = Real.cos ε := by
    rw [hc0, mul_comm (2 * π)]
    exact Real.cos_int_mul_two_pi_sub ε m
  have hsq : Real.cos c0 ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq c0
    have h0 : Real.sin c0 = 0 := by rw [hc0j]; exact Real.sin_int_mul_pi _
    rw [h0] at h
    linear_combination h
  set I0 : Set ℂ := {z | 0 < z.im ∧ R2 < ‖z‖} with hI0
  have hI0p : IsPreconnected I0 := by
    have e : I0 = (fun p : ℝ × ℝ => (p.1 : ℂ) * cis p.2) '' (Ioi R2 ×ˢ Ioo 0 π) := by
      ext z
      constructor
      · rintro ⟨him, hn⟩
        have h0 : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at him; exact lt_irrefl _ him
        refine ⟨(‖z‖, z.arg), ⟨hn, ?_, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
        · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h => ?_
          have := (Complex.arg_eq_zero_iff.1 h.symm).2
          linarith
        · refine lt_of_le_of_ne (Complex.arg_le_pi z) fun h => ?_
          have := (Complex.arg_eq_pi_iff.1 h).2
          linarith
      · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
        have hr0 : 0 < r := hR2.trans_lt hr
        refine ⟨?_, ?_⟩
        · rw [Complex.im_ofReal_mul, show (cis θ).im = Real.sin θ from Complex.exp_ofReal_mul_I_im θ]
          exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
        · rw [norm_mul, show ‖cis θ‖ = 1 from Complex.norm_exp_ofReal_mul_I θ, mul_one,
            Complex.norm_of_nonneg hr0.le]
          exact hr
    rw [e]
    exact polar_preconnected (convex_Ioi _) (convex_Ioo _ _)
  have hI0pos : ∀ y ∈ I0, 0 < Real.cos c0 * (G y).im := by
    obtain ⟨X, hX⟩ : ∃ X, X = max R1 R2 + 3 := ⟨_, rfl⟩
    have hX1 : R1 + 3 ≤ X := by rw [hX]; linarith [le_max_left R1 R2]
    have hX2 : R2 + 3 ≤ X := by rw [hX]; linarith [le_max_right R1 R2]
    have hds : d.sign * d.sign = 1 := by cases d <;> simp [Side.sign]
    have habs : |d.sign| = 1 := by cases d <;> simp [Side.sign]
    set x0 := d.sign * X with hx0
    have hx0a : |x0| = X := by
      rw [hx0, abs_mul, habs, one_mul, abs_of_nonneg (by linarith)]
    have hnear : ∀ η : ℝ, |η| ≤ 1 → x0 + η ∈ d.ray ∧ R1 < |x0 + η| := by
      intro η hη
      have h1 := abs_le.1 hη
      have h2 : |d.sign * η| ≤ 1 := by rw [abs_mul, habs, one_mul]; exact hη
      have h3 := abs_le.1 h2
      have hpos : 0 < d.sign * (x0 + η) := by
        rw [mul_add, hx0, ← mul_assoc, hds, one_mul]
        linarith
      refine ⟨hpos, ?_⟩
      have h4 : |x0 + η| = d.sign * (x0 + η) := by
        rw [← abs_of_pos hpos, abs_mul, habs, one_mul]
      rw [h4, mul_add, hx0, ← mul_assoc, hds, one_mul]
      linarith
    have h00 := hnear 0 (by simp)
    rw [add_zero] at h00
    have hx0r : (G (x0 : ℂ)).im = 0 := by
      have e : G (x0 : ℂ) = F.F (p.pos (σ x0)) := by simp only [hG, hσ x0 h00.1]
      rw [e]
      exact hreal _ (hR1' x0 h00.1 h00.2).1
    have hp1 := hnear 1 (by simp)
    have hm1 := hnear (-1) (by simp)
    rw [← sub_eq_add_neg] at hm1
    have hint : ∀ θ ∈ Ioo (0 : ℝ) π, (x0 : ℂ) + (1 : ℝ) * cis θ ∈ I0 := by
      intro θ hθ
      have him : ((x0 : ℂ) + (1 : ℝ) * cis θ).im = Real.sin θ := by
        rw [Complex.ofReal_one, one_mul, Complex.add_im, Complex.ofReal_im, zero_add]
        exact Complex.exp_ofReal_mul_I_im θ
      refine ⟨by rw [him]; exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2, ?_⟩
      have h1 := norm_sub_norm_le (x0 : ℂ) (-((1 : ℝ) * cis θ))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, hx0a, Complex.ofReal_one,
        one_mul, show ‖cis θ‖ = 1 from Complex.norm_exp_ofReal_mul_I θ] at h1
      rw [Complex.ofReal_one, one_mul]
      linarith
    have h1 := side_sign hΘc harg (x0 := x0) (δ := 1) (c0 := c0) one_pos
      (by rw [hx0a]; linarith) (2 * m - j) hc0j hx0r
      (hΘw x0 h00.1 h00.2 _ hp1.1 hp1.2 (by linarith))
      (hΘw x0 h00.1 h00.2 _ hm1.1 hm1.2 (by linarith))
      (fun θ hθ => hoff _ (hint θ hθ).1 (hint θ hθ).2)
    have hpi := Real.pi_pos
    have hy1 := hint (π / 2) ⟨by linarith, by linarith⟩
    intro y hy
    by_contra hcon
    have hc : ContinuousOn (fun z => Real.cos c0 * (G z).im) I0 := by
      refine continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hGc.mono ?_))
      exact fun z hz => ⟨hz.1.le, fun h => by
        have := hz.1
        rw [h, Complex.zero_im] at this
        exact lt_irrefl _ this⟩
    obtain ⟨z, hz, ez⟩ := hI0p.intermediate_value hy hy1 hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hcon, h1.le⟩)
    exact mul_ne_zero (fun h => by rw [h] at hsq; norm_num at hsq) (hoff z hz.1 hz.2) ez
  have hhalf : ∀ y ∈ halfT, R2 < ‖y‖ → 0 ≤ Real.cos c0 * (G y).im := by
    intro y hy hyn
    rcases hy.1.lt_or_eq with h | h
    · exact (hI0pos y ⟨h, hyn⟩).le
    have hmem : ∀ η : ℝ, 0 < η → y + η * I ∈ I0 := by
      intro η hη
      have him : (y + η * I).im = η := by
        rw [Complex.add_im, ← h, zero_add, Complex.mul_I_im, Complex.ofReal_re]
      refine ⟨by rw [him]; exact hη, hyn.trans_le ?_⟩
      have ey : y = (y.re : ℂ) := Complex.ext rfl (by simp [← h])
      have e2 : (y + η * I).re = y.re := by simp
      have e3 : ‖y‖ = |y.re| := by
        conv_lhs => rw [ey]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [e3, ← e2]
      exact Complex.abs_re_le_norm _
    have ht : Tendsto (fun η : ℝ => y + η * I) (𝓝[>] 0) (𝓝[halfT] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun η : ℝ => y + η * I := by fun_prop
        have := hc.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with η hη
        have h1 := (hmem η hη).1
        exact ⟨h1.le, fun h0 => by
          rw [h0, Complex.zero_im] at h1
          exact lt_irrefl _ h1⟩
    have h1 : Tendsto (fun η : ℝ => Real.cos c0 * (G (y + η * I)).im) (𝓝[>] 0)
        (𝓝 (Real.cos c0 * (G y).im)) :=
      ((Complex.continuous_im.tendsto _).comp ((hGc y hy).tendsto.comp ht)).const_mul _
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hI0pos _ (hmem η hη)).le
  -- the incoming germ of `a`
  obtain ⟨d2, hd2, -, hacont, hainj, -⟩ := ha.arcs u
  obtain ⟨δ, hδ, hin⟩ := hin
  have hgerm : ∀ᶠ t in 𝓝[<] u, ∃ y ∈ halfT, R2 < ‖y‖ ∧ g y = a.pos t ∧ a.pos t ≠ q := by
    have hal : Tendsto a.pos (𝓝[<] u) (𝓝 q) := by
      rw [← hau]
      exact (ha.cont.tendsto u).mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo (u - δ) u := Ioo_mem_nhdsLT (by linarith)
    have h2 : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo (u - d2) u := Ioo_mem_nhdsLT (by linarith)
    filter_upwards [h1, h2, hal.eventually P.surj, hal.eventually (P.far R2)] with t h1 h2 h3 h4
    have hne : a.pos t ≠ q := fun h => h2.2.ne (hainj ⟨h2.1.le, by linarith [h2.2]⟩
      ⟨by linarith, by linarith⟩ (h.trans hau.symm))
    obtain ⟨y, hy, ey⟩ := h3 (hin t ⟨h1.1.le, h1.2.le⟩) hne
    exact ⟨y, hy, h4 y hy ey, ey, hne⟩
  have hside : e.sign = -Real.cos c0 := by
    have hfr : ∃ᶠ t in 𝓝[<] u, 0 < F.height e a t := he.2
    obtain ⟨t, ht, y, hy, hyn, ey, -⟩ := (hfr.and_eventually hgerm).exists
    have h1 := hhalf y hy hyn
    have e1 : G y = F.F (a.pos t) := by simp only [hG, ey]
    rw [e1] at h1
    have h2 : 0 < -e.sign * (F.F (a.pos t)).im := ht
    have hc : Real.cos c0 = 1 ∨ Real.cos c0 = -1 := sq_eq_one_iff.1 hsq
    have hs : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
    rcases hc with hc | hc <;> rcases hs with hs | hs <;> rw [hc] at h1 ⊢ <;> rw [hs] at h2 ⊢ <;>
      linarith
  refine ⟨hcos ▸ hside, ?_⟩
  -- the continuous argument of the large values
  set β : ℂ → ℝ := fun y => Flattening.halfArg e (-G y) with hβ
  have hβc : ContinuousOn β {x | x ∈ halfT ∧ R2 < ‖x‖} := by
    have hGc' : ContinuousOn G {x | x ∈ halfT ∧ R2 < ‖x‖} := hGc.mono fun x hx => hx.1
    have hmap : ∀ x ∈ {x | x ∈ halfT ∧ R2 < ‖x‖}, 0 ≤ -e.sign * (G x).im := by
      intro x hx
      rw [hside, neg_neg]
      exact hhalf x hx.1 hx.2
    cases e with
    | left =>
      have h : ContinuousOn (fun y => (starRingEnd ℂ) (-G y)) {x | x ∈ halfT ∧ R2 < ‖x‖} :=
        Complex.continuous_conj.comp_continuousOn hGc'.neg
      refine (arg_continuousOn_halfT.comp h fun x hx => ⟨?_, ?_⟩).neg
      · have := hmap x hx
        simp only [Side.sign, neg_neg, one_mul] at this
        simpa using this
      · simpa using hG0 x hx.1
    | right =>
      refine arg_continuousOn_halfT.comp hGc'.neg fun x hx => ⟨?_, neg_ne_zero.2 (hG0 x hx.1)⟩
      have := hmap x hx
      simp only [Side.sign, neg_mul, one_mul] at this
      rwa [Complex.neg_im]
  obtain ⟨k, hk⟩ := pinch_core hR2 hGc hG0 hGl hΘc harg hβc
    (fun x hx hxn => argOf_halfArg e (neg_ne_zero.2 (hG0 x hx)))
  refine ⟨k, ?_, ?_⟩
  · -- on the wall
    filter_upwards [eventually_ray d (max R1 R2)] with x hx
    have hxR1 : R1 < |x| := (le_max_left _ _).trans_lt hx.2
    have hxR2 : R2 < ‖(x : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (le_max_right _ _).trans_lt hx.2
    have hxT : (x : ℂ) ∈ halfT := ofReal_mem_halfT (ray_ne hx.1)
    have h := hk _ hxT hxR2
    have hwall : ∀ᶠ y : ℝ in d.select atBot atTop, Θ x y = c0 := by
      filter_upwards [eventually_ray d (max R1 |x|)] with y hy
      refine hΘw x hx.1 hxR1 y hy.1 ((le_max_left _ _).trans_lt hy.2) fun e => ?_
      rw [← e] at hy
      exact absurd ((le_max_right _ _).trans_lt hy.2) (lt_irrefl _)
    change β x - d.select π 0 + 2 * π * k = c0
    cases d with
    | left =>
      have h1 : ∀ᶠ M : ℝ in atTop, Θ x ((-M : ℝ) : ℂ) = c0 := tendsto_neg_atTop_atBot.eventually hwall
      have e1 := tendsto_nhds_unique (h.2.congr' h1) tendsto_const_nhds
      have e2 : Side.left.select π 0 = π := by simp [Side.select]
      rw [e2]
      exact e1
    | right =>
      have h1 : ∀ᶠ M : ℝ in atTop, Θ x M = c0 := hwall
      have e1 := tendsto_nhds_unique (h.1.congr' h1) tendsto_const_nhds
      have e2 : Side.right.select π 0 = 0 := by simp [Side.select]
      rw [e2, sub_zero]
      exact e1
  · filter_upwards [hgerm, hn] with t ht hnt
    obtain ⟨y, hy, hyn, ey, hne⟩ := ht
    refine ⟨y, hy, ey, ?_⟩
    have h := (hk y hy hyn).1
    have hgM : Tendsto (fun M : ℝ => g M) atTop (𝓝 q) := by
      refine P.lim.comp (tendsto_inf.2 ⟨(Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact
        ).mono_left atTop_le_cocompact, tendsto_principal.2 ?_⟩)
      exact (eventually_gt_atTop (0 : ℝ)).mono fun x hx => ofReal_mem_halfT hx.ne'
    have hL : Tendsto (fun M : ℝ => F.L (g y) (g M)) atTop (𝓝 (F.L (a.pos t) q)) := by
      have hopen : IsOpen {z : ℂ × ℂ | z.1 ∈ (univ : Set ℂ) ∧ z.2 ∈ (univ : Set ℂ) ∧ z.1 ≠ z.2} := by
        simp only [mem_univ, true_and]
        exact isOpen_ne_fun continuous_fst continuous_snd
      have c := hFP.1.continuousAt (hopen.mem_nhds (x := (a.pos t, q))
        ⟨mem_univ _, mem_univ _, hne⟩)
      rw [ey]
      exact c.tendsto.comp (tendsto_const_nhds.prodMk_nhds hgM)
    have h2 := h.sub hL
    have eβ : β y = Flattening.halfArg e (-F.F (a.pos t)) := by simp only [hβ, hG, ey]
    have eang : a.arg t u + F.L (a.pos t) q
        = Flattening.halfArg e (-F.F (a.pos t)) + 2 * π * n := by
      rw [← hau, ← hft]
      exact hnt
    have elim : β y + 2 * π * k - F.L (a.pos t) q = a.arg t u - 2 * π * ((n : ℝ) - k) := by
      rw [eβ]
      linear_combination -eang
    rw [elim] at h2
    exact h2.congr fun M => by simp only [hΘ]; ring

/-- Boundary values of a lens that are finite points form a continuous injective function. -/
lemma lens_boundary (l : Lens) (hv : l.valid) (S : Set ℂ) (hS : ∀ y ∈ S, 0 ≤ y.im)
    (hval : ∀ y ∈ S, ∃ w : ℂ, l.chart (pt y) = pt (dia w)) :
    ContinuousOn l.liftMap S ∧ InjOn l.liftMap S ∧ ∀ y ∈ S, l.chart (pt y) = pt (dia (l.liftMap y)) := by
  obtain ⟨-, -, hcont, hbij, -⟩ := hv
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hclH : closure H = {z : ℂ | 0 ≤ z.im} := by
    rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
  have hH : ∀ y : ℂ, 0 ≤ y.im → pt y ∈ closure half := fun y hy =>
    image_closure_subset_closure_image hpt (mem_image_of_mem pt (by rw [hclH]; exact hy))
  have hunp : ∀ (y w : ℂ), l.chart (pt y) = pt (dia w) → l.liftMap y = w := fun y w h => by
    show unpack (l.chart (pt y)) = w
    rw [h, ← packed_eq, unpack_packed]
  have hform : ∀ y ∈ S, l.chart (pt y) = pt (dia (l.liftMap y)) := by
    intro y hy
    obtain ⟨w, h⟩ := hval y hy
    rw [h, hunp y w h]
  have hdia : ContinuousOn (fun y => dia (l.liftMap y)) S := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact (hcont.comp hpt.continuousOn fun y hy => hH y (hS y hy)).congr
      fun y hy => (hform y hy).symm
  refine ⟨(continuousOn_diaInv.comp hdia fun y _ => dia_mem _).congr fun y _ => (diaInv_dia _).symm,
    ?_, hform⟩
  intro x hx y hy h
  refine OnePoint.coe_injective (hbij.injOn (hH x (hS x hx)) (hH y (hS y hy)) ?_)
  change l.chart (pt x) = l.chart (pt y)
  rw [hform x hx, hform y hy, h]

/-- Near an end of a lens the closed room consists of values of the lifted chart. -/
lemma lens_surj (l : Lens) (hv : l.valid) (q : ℂ) (hq : packed q = l.entry ∨ packed q = l.exit) :
    ∀ᶠ z in 𝓝 q, z ∈ closure (points l.dom) → z ≠ q → ∃ y ∈ halfT, l.liftMap y = z := by
  obtain ⟨-, -, -, hbij, -⟩ := hv
  have hne : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty 0
    (hbij.injOn N34_3.zero_mem_closure_half N34_3.pole_mem_closure_half h)
  have hpk : Continuous packed := by
    have e : packed = fun z => pt (dia z) := funext packed_eq
    rw [e]
    exact (OnePoint.continuous_coe : Continuous pt).comp continuous_dia
  have hinjp : ∀ z : ℂ, packed z = packed q → z = q := fun z h => by
    rw [packed_eq, packed_eq] at h
    exact dia_injective (OnePoint.coe_injective h)
  have hfar : ∀ s : Sph, packed q ≠ s → ∀ᶠ z in 𝓝 q, packed z ≠ s := fun s hs =>
    (hpk.tendsto q).eventually (isOpen_compl_singleton.mem_nhds hs)
  have h0 : ∀ᶠ z in 𝓝 q, z ≠ q → packed z ≠ l.entry ∧ packed z ≠ l.exit := by
    rcases hq with hq | hq
    · filter_upwards [hfar l.exit (by rw [hq]; exact hne)] with z hz hzq
      exact ⟨fun h => hzq (hinjp z (h.trans hq.symm)), hz⟩
    · filter_upwards [hfar l.entry (by rw [hq]; exact hne.symm)] with z hz hzq
      exact ⟨hz, fun h => hzq (hinjp z (h.trans hq.symm))⟩
  filter_upwards [h0] with z hz hcl hzq
  obtain ⟨h1, h2⟩ := hz hzq
  have hr : packed z ∈ closure l.room :=
    image_closure_subset_closure_image hpk (mem_image_of_mem packed hcl)
  obtain ⟨p, hp, e⟩ := hbij.surjOn hr
  induction p using OnePoint.rec with
  | infty => exact absurd e.symm h2
  | coe x =>
    have hx : 0 ≤ x.im := by
      have h3 : x ∈ closure H := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact hp
      rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im] at h3
      exact h3
    have hx0 : x ≠ 0 := fun h => h1 (by
      rw [← e, h]
      rfl)
    refine ⟨x, ⟨hx, hx0⟩, ?_⟩
    show unpack (l.chart (pt x)) = z
    rw [show l.chart (pt x) = packed z from e, unpack_packed]

/-- The open trace of a wall is its stretch after the entry point. -/
lemma wall_head (l : Lens) (hv : l.valid) (p : Passage) (hp : ProperLine p.pos) (s : Side) (w : ℝ)
    (hen : l.entry = packed (p.pos w)) (hpre : p.packedLine.precedes l.entry l.exit)
    (hbet : (p.packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    ∀ x ∈ s.ray, ∃ t, w < t ∧ l.chart (pt (x : ℂ)) = pt (dia (p.pos t)) := by
  obtain ⟨-, -, -, hbij, -⟩ := hv
  have hne : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty 0
    (hbij.injOn N34_3.zero_mem_closure_half N34_3.pole_mem_closure_half h)
  have hx : l.entry = pt (phi p.pos (logistic w)) := by rw [hen, packed_eq, phi_logistic]
  obtain ⟨u₂, hu₂, he⟩ : ∃ u ∈ Icc (0 : ℝ) 1, pt (phi p.pos u) = l.exit := by
    have h := hpre.2.1
    rw [trace_line p hp] at h
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := h
    exact ⟨u, hu, e⟩
  have h1 : logistic w ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (logistic_mem w)
  have hle : logistic w ≤ u₂ := (precedes_line p hp h1 hu₂).1 (by rw [he, ← hx]; exact hpre)
  have hlt : logistic w < u₂ := hle.lt_of_ne fun h => hne (by rw [← he, hx, h])
  have hb : pt '' (phi p.pos '' Ioo (logistic w) u₂) = bank l.chart s := by
    rw [← (between_line p hp h1 hu₂ hlt).2, he, ← hx]
    exact hbet
  have hbank : bank l.chart s = (fun x : ℝ => l.chart (pt (x : ℂ))) '' s.ray := by
    show l.chart '' (realPt '' s.ray) = _
    rw [image_image]
    rfl
  rw [hbank] at hb
  intro x hxs
  have : l.chart (pt (x : ℂ)) ∈ (fun x : ℝ => l.chart (pt (x : ℂ))) '' s.ray :=
    mem_image_of_mem _ hxs
  rw [← hb] at this
  obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := this
  have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨(logistic_mem w).1.trans hr.1, hr.2.trans_le hu₂.2⟩
  refine ⟨logit r, ?_, e.symm.trans (by rw [phi_of_mem _ hr1])⟩
  exact strictMono_logistic.lt_iff_lt.1 (by rw [logistic_logit hr1]; exact hr.1)

/-- A flattened wall is real, of the sign of the time, near the time at which it is straight. -/
lemma flat_sign {p : Passage} {F : Flattening} {w : ℝ} (hF : F.straight p w) :
    ∀ᶠ t in 𝓝 w, (F.F (p.pos t)).im = 0 ∧ (t < w → (F.F (p.pos t)).re < 0) ∧
      (w < t → 0 < (F.F (p.pos t)).re) := by
  obtain ⟨-, h0, N, hN, hmono, hreal⟩ := hF
  have hw : w ∈ N := mem_of_mem_nhds hN
  filter_upwards [hN] with t ht
  have e : (F.F (p.pos w)).re = 0 := by rw [h0, Complex.zero_re]
  refine ⟨hreal t ht, fun h => ?_, fun h => ?_⟩
  · have := hmono ht hw h
    simpa only [e] using this
  · have := hmono hw ht h
    simpa only [e] using this

lemma halfArg_pos (e : Side) {z : ℂ} (hi : z.im = 0) (hr : 0 < z.re) :
    Flattening.halfArg e z = 0 := by
  have h : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
  have e0 : Flattening.halfArg e z = e.select (-(star (z.re : ℂ)).arg) ((z.re : ℂ)).arg := by
    conv_lhs => rw [h]
    rfl
  rw [e0, show star (z.re : ℂ) = (z.re : ℂ) from Complex.conj_ofReal _,
    Complex.arg_ofReal_of_nonneg hr.le]
  simp [Side.select]

lemma halfArg_neg (e : Side) {z : ℂ} (hi : z.im = 0) (hr : z.re < 0) :
    Flattening.halfArg e z = e.sign * π := by
  have h : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
  have e0 : Flattening.halfArg e z = e.select (-(star (z.re : ℂ)).arg) ((z.re : ℂ)).arg := by
    conv_lhs => rw [h]
    rfl
  rw [e0, show star (z.re : ℂ) = (z.re : ℂ) from Complex.conj_ofReal _,
    Complex.arg_ofReal_of_neg hr]
  cases e <;> simp [Side.select, Side.sign]

/-- A line matched with a wall before the entry cannot also come from the side of the other wall. -/
lemma no_same {V : Set ℂ} {q : ℂ} {a p o : Passage} (ha : Tame a) (hp : Tame p)
    (hpi : Function.Injective p.pos) {u w : ℝ} (hau : a.pos u = q) (hpw : p.pos w = q)
    (hin : ∃ δ > 0, ∀ t ∈ Icc (u - δ) u, a.pos t ∈ closure V)
    (hsame : p.sameIn a w u) (hdis : ∀ z ∈ V, z ∉ range p.pos) {F : Flattening}
    (hbd : ∀ᶠ z in 𝓝 q, z ∈ closure V → z ≠ q →
      z ∈ V ∨ (∃ t, w < t ∧ p.pos t = z) ∨ (∃ t, o.pos t = z ∧ (F.F z).im = 0))
    {e : Side} (he : F.fromSide e a u) : False := by
  obtain ⟨x, -, y, -, hxw, hyu, hpiece⟩ := hsame
  obtain ⟨-, ψ, hm, hψc, hψx, hψw, heq⟩ := match_of_piece hp ha hxw hyu hpiece
  obtain ⟨d, hd, -, -, hainj, -⟩ := ha.arcs u
  obtain ⟨δ, hδ, hin⟩ := hin
  have hal : Tendsto a.pos (𝓝[<] u) (𝓝 q) := by
    rw [← hau]
    exact (ha.cont.tendsto u).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo (u - δ) u := Ioo_mem_nhdsLT (by linarith)
  have h2 : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo (u - d) u := Ioo_mem_nhdsLT (by linarith)
  have h3 : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo y u := Ioo_mem_nhdsLT hyu
  have hfr : ∃ᶠ t in 𝓝[<] u, 0 < F.height e a t := he.2
  obtain ⟨t, hpos, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ :=
    (hfr.and_eventually (((h1.and h2).and h3).and (hal.eventually hbd))).exists
  have hne : a.pos t ≠ q := fun h => h2.2.ne (hainj ⟨h2.1.le, by linarith [h2.2]⟩
    ⟨by linarith, by linarith⟩ (h.trans hau.symm))
  obtain ⟨z, hz, ez⟩ := intermediate_value_Ioo hxw.le hψc
    (show t ∈ Ioo (ψ x) (ψ w) by rw [hψx, hψw]; exact h3)
  have eaz : p.pos z = a.pos t := by
    have := heq (Ioo_subset_Icc_self hz)
    simp only [Function.comp_apply, ez] at this
    exact this.symm
  rcases h4 (hin t ⟨h1.1.le, h1.2.le⟩) hne with h | ⟨s, hs, es⟩ | ⟨s, -, h0⟩
  · exact hdis _ h ⟨z, eaz⟩
  · have : z = s := hpi (eaz.trans es.symm)
    exact lt_irrefl w (hs.trans (this ▸ hz.2))
  · have : 0 < -e.sign * (F.F (a.pos t)).im := hpos
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this

/-- A line matched out with a receiver is on the outgoing piece of the receiver. -/
lemma swap_out {a p : Passage} {k u w : ℝ} (h : p.matchedOut a k w u) : a.sameOut p u w := by
  obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := h
  exact ⟨y, hy, x, hx, h2, h1, h3.1.symm⟩

/-- A line from inside a room that reaches one of its ends, and obeys the meeting rule with both
walls as receivers, is at the exit and leaves along the wall of its own offset class. -/
theorem pinch_walls (k : ℝ) (hk : 8/3 < k) (hu : k < 4) (l : Lens) (a b c : Passage)
    (ha : Tame a) (hb : Tame b) (hc : Tame c) (hbl : b.line) (hcl : c.line)
    (hinc : l.incident b c) (hcal : l.calibrated b c)
    (hoff : c.offset = b.offset - π * chi k)
    (u v r : ℝ) (hab : a.pos u = b.pos v) (hac : a.pos u = c.pos r)
    (hin : ∃ δ > 0, ∀ t ∈ Icc (u - δ) u, a.pos t ∈ closure (points l.dom))
    (hend : packed (a.pos u) = l.entry ∨ packed (a.pos u) = l.exit)
    (hpar : (∃ j : ℤ, a.offset = b.offset + j * period k) ∨
      (∃ j : ℤ, a.offset = c.offset + j * period k))
    (R : (b.sameIn a v u → b.matchedIn a k v u ∧ b.matchedOut a k v u) ∧
      (¬ b.sameIn a v u → b.rule a k v u))
    (S : (c.sameIn a r u → c.matchedIn a k r u ∧ c.matchedOut a k r u) ∧
      (¬ c.sameIn a r u → c.rule a k r u)) :
    packed (a.pos u) = l.exit ∧
      ((∃ j : ℤ, a.offset = b.offset + j * period k) → a.sameOut b u v) ∧
      ((∃ j : ℤ, a.offset = c.offset + j * period k) → a.sameOut c u r) := by
  have hchi : 0 < chi k := chi_pos_of_lt (by linarith) hu
  have hP : period k = 2 * π * chi k := rfl
  have hπχ : 0 < π * chi k := mul_pos Real.pi_pos hchi
  have halves : ∀ j j' : ℤ, a.offset = b.offset + j * period k →
      a.offset = c.offset + j' * period k → False := by
    intro j j' h1 h2
    have e : ((2 * (j' - j) : ℤ) : ℝ) * (π * chi k) = 1 * (π * chi k) := by
      rw [hP] at h1 h2
      push_cast
      linear_combination h1 - h2 - hoff
    have e' : (2 * (j' - j) : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ hπχ.ne' e
    omega
  have same_b : b.sameIn a v u → (∃ j : ℤ, a.offset = b.offset + j * period k) ∧
      a.sameOut b u v := by
    intro h
    exact ⟨offsets_of_matchedOut hb ha (R.1 h).2 hab.symm, swap_out (R.1 h).2⟩
  have same_c : c.sameIn a r u → (∃ j : ℤ, a.offset = c.offset + j * period k) ∧
      a.sameOut c u r := by
    intro h
    exact ⟨offsets_of_matchedOut hc ha (S.1 h).2 hac.symm, swap_out (S.1 h).2⟩
  have hbp := properLine_of_line hbl
  have hcp := properLine_of_line hcl
  obtain ⟨hv, ⟨z0, -, hcomp⟩, hwalls⟩ := hinc
  set q := a.pos u with hq
  set V := points l.dom with hV
  have hdisb : ∀ z ∈ V, z ∉ range b.pos := by
    intro z hz
    rw [hcomp] at hz
    have h := connectedComponentIn_subset _ _ hz
    obtain ⟨y, hy⟩ := Filter.Eventually.exists
      (show ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range b.pos)ᶜ (y * I) from h.1)
    exact connectedComponentIn_subset _ _ hy
  have hdisc : ∀ z ∈ V, z ∉ range c.pos := by
    intro z hz
    rw [hcomp] at hz
    have h := connectedComponentIn_subset _ _ hz
    obtain ⟨y, hy⟩ := Filter.Eventually.exists
      (show ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range c.pos)ᶜ (y * I) from h.2)
    exact connectedComponentIn_subset _ _ hy
  have hRr : ∀ x : ℝ, x ∈ Side.right.ray ↔ 0 < x := fun x => by
    show 0 < (1 : ℝ) * x ↔ 0 < x
    rw [one_mul]
  have hRl : ∀ x : ℝ, x ∈ Side.left.ray ↔ x < 0 := fun x => by
    show 0 < (-1 : ℝ) * x ↔ x < 0
    rw [neg_one_mul, neg_pos]
  have eR : Side.right.select π 0 = 0 := by simp [Side.select]
  have eL : Side.left.select π 0 = π := by simp [Side.select]
  have int_bound : ∀ i n : ℤ, (i : ℝ) * (π * chi k) < (n : ℝ) * (π * chi k) → i < n := by
    intro i n h
    exact_mod_cast lt_of_mul_lt_mul_right h hπχ.le
  rcases hend with hent | hex
  · -- the entry is impossible
    exfalso
    have hen : l.entry = packed q := hent.symm
    obtain ⟨hpb, hpc, hwb, hwc⟩ := hwalls
    have hbq : b.pos v = q := hab.symm
    have hcq : c.pos r = q := hac.symm
    have tb := wall_head l hv b hbp .right v (by rw [hbq, hen]) hpb hwb
    have tc := wall_head l hv c hcp .left r (by rw [hcq, hen]) hpc hwc
    set f := l.liftMap with hfd
    set S0 : Set ℂ := {y | 0 ≤ y.im} with hS0
    have hunp : ∀ (y w : ℂ), l.chart (pt y) = pt (dia w) → f y = w := fun y w h => by
      show unpack (l.chart (pt y)) = w
      rw [h, ← packed_eq, unpack_packed]
    have h0q : l.chart (pt 0) = pt (dia q) := by
      rw [← packed_eq, ← hen]
      rfl
    have hval : ∀ y ∈ S0, ∃ w : ℂ, l.chart (pt y) = pt (dia w) := by
      intro y hy
      rcases (show 0 ≤ y.im from hy).lt_or_eq with h | h
      · obtain ⟨w, -, e⟩ := hv.2.1 (mem_image_of_mem pt (show y ∈ H from h))
        exact ⟨w, by rw [← e, packed_eq]⟩
      · have ey : y = (y.re : ℂ) := Complex.ext rfl (by simp [← h])
        rw [ey]
        rcases lt_trichotomy y.re 0 with h' | h' | h'
        · obtain ⟨t, -, e⟩ := tc _ ((hRl _).2 h')
          exact ⟨_, e⟩
        · exact ⟨q, by rw [h', Complex.ofReal_zero]; exact h0q⟩
        · obtain ⟨t, -, e⟩ := tb _ ((hRr _).2 h')
          exact ⟨_, e⟩
    obtain ⟨hfc, hfi, hform⟩ := lens_boundary l hv S0 (fun y hy => hy) hval
    have h0S : (0 : ℂ) ∈ S0 := by simp [hS0]
    have hf0 : f 0 = q := hunp 0 q h0q
    have hTS : halfT ⊆ S0 := fun y hy => hy.1
    have hfq : ∀ y ∈ halfT, f y ≠ q := fun y hy h =>
      hy.2 (hfi (hTS hy) h0S (h.trans hf0.symm))
    have hHV : ∀ x : ℂ, 0 < x.im → f x ∈ V := by
      intro x hx
      obtain ⟨w, hw, e⟩ := hv.2.1 (mem_image_of_mem pt (show x ∈ H from hx))
      rw [hunp x w (by rw [← e, packed_eq])]
      exact hw
    have hturn : PairLift halfT f l.turn := by
      have e : halfT = closure H \ {0} := by
        rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
        rfl
      rw [e]
      exact hv.2.2.2.2
    have hsurj := lens_surj l hv q (Or.inl hent)
    have hfar0 : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ z in 𝓝 q, ∀ y ∈ halfT, f y = z → ‖y‖ < ρ := by
      intro ρ hρ
      have hpt : Continuous pt := OnePoint.continuous_coe
      have hpk : Continuous packed := by
        have e : packed = fun z => pt (dia z) := funext packed_eq
        rw [e]
        exact hpt.comp continuous_dia
      set K : Set Sph := closure half \ pt '' ball 0 ρ with hK
      have hKc : IsCompact K :=
        (isClosed_closure.sdiff (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)).isCompact
      have himg : IsCompact (l.chart '' K) :=
        hKc.image_of_continuousOn (hv.2.2.1.mono sdiff_subset)
      have hnot : packed q ∉ l.chart '' K := by
        rintro ⟨s, hs, e⟩
        rw [← hent.symm.trans rfl] at e
        have h1 := hv.2.2.2.1.injOn hs.1 N34_3.zero_mem_closure_half e
        exact hs.2 ⟨0, mem_ball_self hρ, h1.symm⟩
      filter_upwards [(hpk.tendsto q).eventually (himg.isClosed.isOpen_compl.mem_nhds hnot)]
        with z hz y hy e
      by_contra h
      refine hz ⟨pt y, ⟨?_, ?_⟩, ?_⟩
      · exact image_closure_subset_closure_image hpt (mem_image_of_mem pt
          (show y ∈ closure H by
            rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
            exact hy.1))
      · rintro ⟨y', hy', e'⟩
        rw [OnePoint.coe_injective e', mem_ball_zero_iff] at hy'
        exact h hy'
      · have e' : l.liftMap y = z := e
        rw [hform y (hTS hy), e', packed_eq]
    -- the walls near the entry
    have side : ∀ (p : Passage), ProperLine p.pos → ∀ (w : ℝ), p.pos w = q →
        ∀ (s : Set ℝ) (F : Filter ℝ), (∀ᶠ x in F, x ∈ s) → Tendsto (fun x : ℝ => (x : ℂ)) F (𝓝[S0] 0) →
        (∀ x ∈ s, ∃ t, w < t ∧ l.chart (pt (x : ℂ)) = pt (dia (p.pos t))) →
        ∃ σ : ℝ → ℝ, (∀ x ∈ s, f x = p.pos (σ x) ∧ w < σ x) ∧ Tendsto σ F (𝓝[>] w) := by
      intro p hp w hpw s F hFs hF htail
      have : ∀ x : ℝ, ∃ t : ℝ, x ∈ s → f x = p.pos t ∧ w < t := by
        intro x
        by_cases hx : x ∈ s
        · obtain ⟨t, ht, e⟩ := htail x hx
          exact ⟨t, fun _ => ⟨hunp _ _ e, ht⟩⟩
        · exact ⟨0, fun h => absurd h hx⟩
      choose σ hσ using this
      refine ⟨σ, hσ, tendsto_nhdsWithin_iff.2 ⟨?_, hFs.mono fun x hx => (hσ x hx).2⟩⟩
      have h1 : Tendsto (fun x => p.pos (σ x)) F (𝓝 (p.pos w)) := by
        rw [hpw, ← hf0]
        exact ((hfc 0 h0S).tendsto.comp hF).congr' (hFs.mono fun x hx => (hσ x hx).1)
      refine Metric.tendsto_nhds.2 fun η hη => ?_
      filter_upwards [h1.eventually (line_near hp w hη)] with x hx
      have := hx (σ x) rfl
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    have hre : ∀ (F : Filter ℝ), F ≤ 𝓝 0 → Tendsto (fun x : ℝ => (x : ℂ)) F (𝓝[S0] 0) := by
      intro F hF
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => by simp [hS0]⟩
      have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left hF
    obtain ⟨σb, hσb, hσbl⟩ := side b hbp v hbq (Ioi 0) (𝓝[>] 0) self_mem_nhdsWithin
      (hre _ nhdsWithin_le_nhds) (fun x hx => tb x ((hRr x).2 hx))
    obtain ⟨σc, hσc, hσcl⟩ := side c hcp r hcq (Iio 0) (𝓝[<] 0) self_mem_nhdsWithin
      (hre _ nhdsWithin_le_nhds) (fun x hx => tc x ((hRl x).2 hx))
    have hbd : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ z in 𝓝 q, z ∈ closure V → z ≠ q →
        z ∈ V ∨ ∃ y : ℝ, y ≠ 0 ∧ |y| < ρ ∧ f y = z := by
      intro ρ hρ
      filter_upwards [hsurj, hfar0 ρ hρ] with z h1 h2 hcl hzq
      obtain ⟨y, hy, ey⟩ := h1 hcl hzq
      rcases hy.1.lt_or_eq with h | h
      · exact Or.inl (ey ▸ hHV y h)
      · have e : y = (y.re : ℂ) := Complex.ext rfl (by simp [← h])
        have hn := h2 y hy ey
        rw [e, Complex.norm_real, Real.norm_eq_abs] at hn
        exact Or.inr ⟨y.re, fun h0 => hy.2 (by rw [e, h0, Complex.ofReal_zero]), hn,
          by rw [← e]; exact ey⟩
    -- no common incoming piece with a wall
    have nsb : ¬ b.sameIn a v u := by
      intro sb
      obtain ⟨j, hj⟩ := (same_b sb).1
      have sc : ¬ c.sameIn a r u := fun sc => by
        obtain ⟨j', hj'⟩ := (same_c sc).1
        exact halves j j' hj hj'
      obtain ⟨⟨ec, dc, hsc⟩, -, -⟩ := S.2 sc
      obtain ⟨F, hF, hfrom, -⟩ := hsc.2
      obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ y ∈ Iio (0 : ℝ), |y| < ρ → (F.F (c.pos (σc y))).im = 0 := by
        have h := hσcl.eventually (nhdsWithin_le_nhds ((flat_sign hF).mono fun t h => h.1))
        obtain ⟨lb, hlb, h'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
        refine ⟨-lb, neg_pos.2 hlb, fun y hy hyn => h' ⟨?_, hy⟩⟩
        rw [abs_of_neg hy] at hyn
        linarith
      refine no_same (V := V) (q := q) (o := c) ha hb hbp.inj hq.symm hbq hin sb hdisb (F := F)
        ?_ hfrom
      filter_upwards [hbd ρ hρ] with z hz hcl hzq
      rcases hz hcl hzq with h | ⟨y, hy0, hyn, ey⟩
      · exact Or.inl h
      rcases lt_or_gt_of_ne hy0 with h | h
      · obtain ⟨e1, -⟩ := hσc y h
        refine Or.inr (Or.inr ⟨σc y, by rw [← e1, ey], ?_⟩)
        rw [← ey, e1]
        exact hρ' y h hyn
      · obtain ⟨e1, e2⟩ := hσb y h
        exact Or.inr (Or.inl ⟨σb y, e2, by rw [← e1, ey]⟩)
    have nsc : ¬ c.sameIn a r u := by
      intro sc
      obtain ⟨⟨eb, db, hsb⟩, -, -⟩ := R.2 nsb
      obtain ⟨F, hF, hfrom, -⟩ := hsb.2
      obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ y ∈ Ioi (0 : ℝ), |y| < ρ → (F.F (b.pos (σb y))).im = 0 := by
        have h := hσbl.eventually (nhdsWithin_le_nhds ((flat_sign hF).mono fun t h => h.1))
        obtain ⟨ub, hub, h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
        refine ⟨ub, hub, fun y hy hyn => h' ⟨hy, ?_⟩⟩
        rwa [abs_of_pos hy] at hyn
      refine no_same (V := V) (q := q) (o := b) ha hc hcp.inj hq.symm hcq hin sc hdisc (F := F)
        ?_ hfrom
      filter_upwards [hbd ρ hρ] with z hz hcl hzq
      rcases hz hcl hzq with h | ⟨y, hy0, hyn, ey⟩
      · exact Or.inl h
      rcases lt_or_gt_of_ne hy0 with h | h
      · obtain ⟨e1, e2⟩ := hσc y h
        exact Or.inr (Or.inl ⟨σc y, e2, by rw [← e1, ey]⟩)
      · obtain ⟨e1, -⟩ := hσb y h
        refine Or.inr (Or.inr ⟨σb y, by rw [← e1, ey], ?_⟩)
        rw [← ey, e1]
        exact hρ' y h hyn
    -- both walls receive
    obtain ⟨⟨eb, db, hsb⟩, hrb, -⟩ := R.2 nsb
    obtain ⟨⟨ec, dc, hsc⟩, hrc, -⟩ := S.2 nsc
    have htb := hrb eb db hsb
    have htc := hrc ec dc hsc
    obtain ⟨Fb, hFb, hfromb, mb, nb, ⟨hmb, hnb⟩, hdb⟩ := hsb.2
    obtain ⟨Fc, hFc, hfromc, mc, nc, ⟨hmc, hnc⟩, hdc⟩ := hsc.2
    -- the chart turned over
    set g : ℂ → ℂ := fun x => f (-x⁻¹) with hg
    set Λ : ℂ → ℂ → ℝ := fun x y => l.turn (-x⁻¹) (-y⁻¹) - x.arg - y.arg with hΛ
    have hinvT : MapsTo (fun x : ℂ => -x⁻¹) halfT halfT := by
      intro x hx
      refine ⟨?_, neg_ne_zero.2 (inv_ne_zero hx.2)⟩
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_nonneg hx.1 (Complex.normSq_nonneg _)
    have hinvinj : InjOn (fun x : ℂ => -x⁻¹) halfT := fun x _ y _ h =>
      inv_injective (neg_injective h)
    have hinvc : ContinuousOn (fun x : ℂ => -x⁻¹) halfT :=
      (continuousOn_inv₀.mono fun x hx => hx.2).neg
    have P : EndView g Λ V q := by
      refine ⟨(hfc.mono hTS).comp hinvc hinvT, (hfi.mono hTS).comp hinvinj hinvT,
        fun x hx => hfq _ (hinvT hx), ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : Tendsto (fun x : ℂ => -x⁻¹) (cocompact ℂ ⊓ 𝓟 halfT) (𝓝[S0] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_inf_principal.2
            (Eventually.of_forall fun x hx => hTS (hinvT hx))⟩
          have h : Tendsto (fun x : ℂ => x⁻¹) (cocompact ℂ) (𝓝 0) := by
            rw [← Metric.cobounded_eq_cocompact]
            exact Filter.tendsto_inv₀_cobounded
          have := h.neg
          rw [neg_zero] at this
          exact this.mono_left inf_le_left
        rw [← hf0]
        exact (hfc 0 h0S).tendsto.comp h1
      · intro x hx
        refine hHV _ ?_
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_pos hx (Complex.normSq_pos.2 fun h => by
          rw [h, Complex.zero_im] at hx
          exact lt_irrefl _ hx)
      · filter_upwards [hsurj] with z hz hcl hzq
        obtain ⟨y, hy, ey⟩ := hz hcl hzq
        refine ⟨-y⁻¹, hinvT hy, ?_⟩
        simp only [hg]
        rw [inv_neg, inv_inv, neg_neg]
        exact ey
      · intro R0
        have hM : (0 : ℝ) < max R0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        filter_upwards [hfar0 _ (inv_pos.2 hM)] with z hz x hx e
        have h := hz _ (hinvT hx) e
        rw [norm_neg, norm_inv, inv_lt_inv₀ (norm_pos_iff.2 hx.2) hM] at h
        exact (le_max_left _ _).trans_lt h
      · refine ⟨?_, ?_⟩
        · have h1 : ContinuousOn (fun p : ℂ × ℂ => (-p.1⁻¹, -p.2⁻¹))
              {p | p.1 ∈ halfT ∧ p.2 ∈ halfT ∧ p.1 ≠ p.2} :=
            (hinvc.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
              (hinvc.comp continuous_snd.continuousOn fun p hp => hp.2.1)
          refine ((hturn.1.comp h1 fun p hp => ⟨hinvT hp.1, hinvT hp.2.1,
            fun e => hp.2.2 (hinvinj hp.1 hp.2.1 e)⟩).sub
            (arg_continuousOn_halfT.comp continuous_fst.continuousOn fun p hp => hp.1)).sub
            (arg_continuousOn_halfT.comp continuous_snd.continuousOn fun p hp => hp.2.1)
        · intro x hx y hy hxy
          have hXY : -x⁻¹ ≠ -y⁻¹ := fun e => hxy (hinvinj hx hy e)
          have h := hturn.2 _ (hinvT hx) _ (hinvT hy) hXY
          refine ⟨?_, by simp only [hΛ]; rw [h.2]; ring⟩
          have hneg : ∀ z : ℂ, z ≠ 0 → ArgOf (-z.arg) z⁻¹ := by
            intro z hz
            have h0 := argOf_arg hz
            refine ⟨inv_ne_zero hz, ?_⟩
            have e : cis (-z.arg) = (cis z.arg)⁻¹ := by
              unfold cis
              rw [← Complex.exp_neg]
              push_cast
              ring_nf
            rw [e, norm_inv, Complex.ofReal_inv, ← mul_inv, ← h0.2]
          have A := argOf_times h.1 (argOf_times (hneg x hx.2) (hneg y hy.2))
          have e : (f (-y⁻¹) - f (-x⁻¹)) / (-y⁻¹ - -x⁻¹) * (x⁻¹ * y⁻¹)
              = (g y - g x) / (y - x) := by
            have e1 : -y⁻¹ - -x⁻¹ = (y - x) * (x⁻¹ * y⁻¹) := by
              field_simp [hx.2, hy.2]
              ring
            have e2 : x⁻¹ * y⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hx.2) (inv_ne_zero hy.2)
            rw [e1, ← div_div, div_mul_cancel₀ _ e2]
          rw [e] at A
          have e3 : Λ x y = l.turn (-x⁻¹) (-y⁻¹) + (-x.arg + -y.arg) := by
            simp only [hΛ]
            ring
          rw [e3]
          exact A
    have hgx : ∀ x : ℝ, g (x : ℂ) = f ((-x⁻¹ : ℝ) : ℂ) := fun x => by
      simp only [hg]
      push_cast
      rfl
    have htb0 : Tendsto (fun x : ℝ => -x⁻¹) atBot (𝓝[>] 0) := by
      have h := (tendsto_inv_atBot_nhdsLT_zero (𝕜 := ℝ))
      have h' := (tendsto_neg_nhdsLT (a := (0 : ℝ))).comp h
      rwa [neg_zero] at h'
    have htc0 : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝[<] 0) := by
      have h := (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
      have h' := (tendsto_neg_nhdsGT (a := (0 : ℝ))).comp h
      rwa [neg_zero] at h'
    have hposb : ∀ x : ℝ, x < 0 → 0 < -x⁻¹ := fun x hx => neg_pos.2 (inv_lt_zero.2 hx)
    have hnegc : ∀ x : ℝ, 0 < x → -x⁻¹ < 0 := fun x hx => neg_lt_zero.2 (inv_pos.2 hx)
    have Wb := wall_data P ha hb (u := u) (w := v) hq.symm hbq hin .left
      (σ := fun x => σb (-x⁻¹))
      (fun x hx => by rw [hgx]; exact (hσb _ (hposb x ((hRl x).1 hx))).1)
      (lw := 𝓝[>] v) (nhdsWithin_mono v fun t ht => ne_of_gt ht)
      (hσbl.comp htb0) (ε := 2 * π) 2 (by push_cast; ring)
      (fun x hx y hy hlt => by
        have hx0 := (hRl x).1 hx
        have hy0 := (hRl y).1 hy
        have e := hcal.1 _ (by rw [hb.all]; trivial) _ (by rw [hb.all]; trivial) hlt
          (-x⁻¹) ((hRr _).2 (hposb x hx0)) (-y⁻¹) ((hRr _).2 (hposb y hy0))
          (hσb _ (hposb x hx0)).1 (hσb _ (hposb y hy0)).1
        rw [e, eR, add_zero]
        simp only [hΛ, Complex.arg_ofReal_of_neg hx0, Complex.arg_ofReal_of_neg hy0]
        push_cast
        ring)
      hdisb hFb hfromb hmb hnb
    have Wc := wall_data P ha hc (u := u) (w := r) hq.symm hcq hin .right
      (σ := fun x => σc (-x⁻¹))
      (fun x hx => by rw [hgx]; exact (hσc _ (hnegc x ((hRr x).1 hx))).1)
      (lw := 𝓝[>] r) (nhdsWithin_mono r fun t ht => ne_of_gt ht)
      (hσcl.comp htc0) (ε := π) 1 (by push_cast; ring)
      (fun x hx y hy hlt => by
        have hx0 := (hRr x).1 hx
        have hy0 := (hRr y).1 hy
        have e := hcal.2 _ (by rw [hc.all]; trivial) _ (by rw [hc.all]; trivial) hlt
          (-x⁻¹) ((hRl _).2 (hnegc x hx0)) (-y⁻¹) ((hRl _).2 (hnegc y hy0))
          (hσc _ (hnegc x hx0)).1 (hσc _ (hnegc y hy0)).1
        rw [e, eL]
        simp only [hΛ, Complex.arg_ofReal_of_nonneg hx0.le, Complex.arg_ofReal_of_nonneg hy0.le]
        push_cast
        ring)
      hdisc hFc hfromc hmc hnc
    obtain ⟨hsb', kb, hkb, hgb⟩ := Wb
    obtain ⟨hsc', kc, hkc, hgc⟩ := Wc
    rw [Real.cos_two_pi] at hsb'
    rw [Real.cos_pi, neg_neg] at hsc'
    have ekb : (kb : ℝ) = mb := by
      have h1 : ∀ᶠ x : ℝ in atBot, (Fb.F (b.pos (σb (-x⁻¹)))).im = 0 ∧
          0 < (Fb.F (b.pos (σb (-x⁻¹)))).re := by
        have h0 := (hσbl.comp htb0).eventually
          (show ∀ᶠ t in 𝓝[>] v, (Fb.F (b.pos t)).im = 0 ∧ 0 < (Fb.F (b.pos t)).re from by
            filter_upwards [nhdsWithin_le_nhds (flat_sign hFb), self_mem_nhdsWithin] with t h1 h2
            exact ⟨h1.1, h1.2.2 h2⟩)
        exact h0
      obtain ⟨x, hx1, hx2, hx0⟩ := ((show ∀ᶠ x : ℝ in atBot, _ from hkb).and
        (h1.and (eventually_lt_atBot (0 : ℝ)))).exists
      have eg : g (x : ℂ) = b.pos (σb (-x⁻¹)) := by
        rw [hgx]
        exact (hσb _ (hposb x hx0)).1
      rw [eg, halfArg_neg eb (by rw [Complex.neg_im, hx2.1, neg_zero])
        (by rw [Complex.neg_re]; linarith [hx2.2]), eL, hsb'] at hx1
      have h3 : (2 * π) * (kb : ℝ) = (2 * π) * (mb : ℝ) := by linear_combination hx1
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h3
    have ekc : (kc : ℝ) = mc - 1 := by
      have h1 : ∀ᶠ x : ℝ in atTop, (Fc.F (c.pos (σc (-x⁻¹)))).im = 0 ∧
          0 < (Fc.F (c.pos (σc (-x⁻¹)))).re := by
        have h0 := (hσcl.comp htc0).eventually
          (show ∀ᶠ t in 𝓝[>] r, (Fc.F (c.pos t)).im = 0 ∧ 0 < (Fc.F (c.pos t)).re from by
            filter_upwards [nhdsWithin_le_nhds (flat_sign hFc), self_mem_nhdsWithin] with t h1 h2
            exact ⟨h1.1, h1.2.2 h2⟩)
        exact h0
      obtain ⟨x, hx1, hx2, hx0⟩ := ((show ∀ᶠ x : ℝ in atTop, _ from hkc).and
        (h1.and (eventually_gt_atTop (0 : ℝ)))).exists
      have eg : g (x : ℂ) = c.pos (σc (-x⁻¹)) := by
        rw [hgx]
        exact (hσc _ (hnegc x hx0)).1
      rw [eg, halfArg_neg ec (by rw [Complex.neg_im, hx2.1, neg_zero])
        (by rw [Complex.neg_re]; linarith [hx2.2]), eR, hsc'] at hx1
      have h3 : (2 * π) * (kc : ℝ) = (2 * π) * ((mc : ℝ) - 1) := by linear_combination hx1
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h3
    have hN : (nb : ℝ) - mb = nc - mc + 1 := by
      obtain ⟨t, ⟨y1, hy1, e1, l1⟩, y2, hy2, e2, l2⟩ := (hgb.and hgc).exists
      have ey : y1 = y2 := P.inj hy1 hy2 (e1.trans e2.symm)
      rw [ey] at l1
      have h := tendsto_nhds_unique l1 l2
      have h3 : (2 * π) * ((nb : ℝ) - kb) = (2 * π) * ((nc : ℝ) - kc) := by linarith
      have h4 := mul_left_cancel₀ Real.two_pi_pos.ne' h3
      rw [ekb, ekc] at h4
      linarith
    -- the two gaps cannot both be admissible
    have hrel : dc = db - π * chi k := by
      have eN : ((nb - mb : ℤ) : ℝ) = ((nc - mc : ℤ) : ℝ) + 1 := by
        push_cast
        linarith
      rw [hdb, hdc, eN, hoff, hP]
      ring
    have hlow_b : -π * chi k < eb.sign * db := htb.1.1
    have hlow_c : -π * chi k < ec.sign * dc := htc.1.1
    rw [hsb'] at hlow_b
    rw [hsc', one_mul] at hlow_c
    rcases hpar with ⟨j, hj⟩ | ⟨j, hj⟩
    · set i : ℤ := nb - mb + j with hi
      have e : db = (i : ℝ) * (2 * π * chi k) := by
        rw [hdb, hj, hi, hP]
        push_cast
        ring
      have h1 := int_bound (2 * i) 1 (by push_cast; linear_combination hlow_b + e.symm.le)
      have h2 := int_bound 0 (2 * i) (by
        rw [hrel] at hlow_c
        push_cast
        linear_combination hlow_c + e.le)
      omega
    · set i : ℤ := nc - mc + j with hi
      have e : dc = (i : ℝ) * (2 * π * chi k) := by
        rw [hdc, hj, hi, hP]
        push_cast
        ring
      have h1 := int_bound (-1) (2 * i) (by push_cast; linear_combination hlow_c + e.le)
      have h2 := int_bound (2 * i) 0 (by
        have e' : db = dc + π * chi k := by rw [hrel]; ring
        push_cast
        linear_combination hlow_b + e'.symm.le + e.symm.le)
      omega
  · -- the exit
    refine ⟨hex, ?_⟩
    by_cases sb : b.sameIn a v u
    · refine ⟨fun _ => (same_b sb).2, fun ⟨j', hj'⟩ => ?_⟩
      obtain ⟨j, hj⟩ := (same_b sb).1
      exact (halves j j' hj hj').elim
    by_cases sc : c.sameIn a r u
    · refine ⟨fun ⟨j, hj⟩ => ?_, fun _ => (same_c sc).2⟩
      obtain ⟨j', hj'⟩ := (same_c sc).1
      exact (halves j j' hj hj').elim
    obtain ⟨⟨eb, db, hsb⟩, hrb, -⟩ := R.2 sb
    obtain ⟨⟨ec, dc, hsc⟩, hrc, -⟩ := S.2 sc
    have htb := hrb eb db hsb
    have htc := hrc ec dc hsc
    obtain ⟨Fb, hFb, hfromb, mb, nb, ⟨hmb, hnb⟩, hdb⟩ := hsb.2
    obtain ⟨Fc, hFc, hfromc, mc, nc, ⟨hmc, hnc⟩, hdc⟩ := hsc.2
    have hL := pinch_lens l hv b c hbp hcp v r q hab.symm hac.symm hex.symm hwalls
    obtain ⟨hf, hinj, hneq, hlim, hHV, -, -, hfar, ⟨σ, hσ, hσl⟩, -, ⟨τ, hτ, hτl⟩, -⟩ := hL
    have hturn : PairLift halfT l.liftMap l.turn := by
      have e : halfT = closure H \ {0} := by
        rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
        rfl
      rw [e]
      exact hv.2.2.2.2
    have P : EndView l.liftMap l.turn V q :=
      ⟨hf, hinj, hneq, hlim, hHV, lens_surj l hv q (Or.inr hex), hfar, hturn⟩
    have Wb := wall_data P ha hb (u := u) (w := v) hq.symm hab.symm hin .right (σ := σ)
      (fun x hx => hσ x ((hRr x).1 hx))
      (lw := 𝓝[<] v) (nhdsWithin_mono v fun t ht => ne_of_lt ht) hσl (ε := 0) 0 (by simp)
      (fun x hx y hy hlt => by
        have e := hcal.1 _ (by rw [hb.all]; trivial) _ (by rw [hb.all]; trivial) hlt
          x hx y hy (hσ x ((hRr x).1 hx)) (hσ y ((hRr y).1 hy))
        rw [e, eR])
      hdisb hFb hfromb hmb hnb
    have Wc := wall_data P ha hc (u := u) (w := r) hq.symm hac.symm hin .left (σ := τ)
      (fun x hx => hτ x ((hRl x).1 hx))
      (lw := 𝓝[<] r) (nhdsWithin_mono r fun t ht => ne_of_lt ht) hτl (ε := π) 1 (by push_cast; ring)
      (fun x hx y hy hlt => by
        have e := hcal.2 _ (by rw [hc.all]; trivial) _ (by rw [hc.all]; trivial) hlt
          x hx y hy (hτ x ((hRl x).1 hx)) (hτ y ((hRl y).1 hy))
        rw [e, eL])
      hdisc hFc hfromc hmc hnc
    obtain ⟨hsb', kb, hkb, hgb⟩ := Wb
    obtain ⟨hsc', kc, hkc, hgc⟩ := Wc
    rw [Real.cos_zero] at hsb'
    rw [Real.cos_pi, neg_neg] at hsc'
    have ekb : (kb : ℝ) = mb := by
      have h1 : ∀ᶠ x : ℝ in atTop, (Fb.F (b.pos (σ x))).im = 0 ∧ (Fb.F (b.pos (σ x))).re < 0 :=
        hσl.eventually (show ∀ᶠ t in 𝓝[<] v, (Fb.F (b.pos t)).im = 0 ∧ (Fb.F (b.pos t)).re < 0 from by
          filter_upwards [nhdsWithin_le_nhds (flat_sign hFb), self_mem_nhdsWithin] with t h1 h2
          exact ⟨h1.1, h1.2.1 h2⟩)
      obtain ⟨x, hx1, hx2, hx0⟩ := ((show ∀ᶠ x : ℝ in atTop, _ from hkb).and
        (h1.and (eventually_gt_atTop (0 : ℝ)))).exists
      rw [hσ x hx0, halfArg_pos eb (by rw [Complex.neg_im, hx2.1, neg_zero])
        (by rw [Complex.neg_re]; linarith [hx2.2]), eR] at hx1
      have h3 : (2 * π) * (kb : ℝ) = (2 * π) * (mb : ℝ) := by linear_combination hx1
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h3
    have ekc : (kc : ℝ) = mc := by
      have h1 : ∀ᶠ x : ℝ in atBot, (Fc.F (c.pos (τ x))).im = 0 ∧ (Fc.F (c.pos (τ x))).re < 0 :=
        hτl.eventually (show ∀ᶠ t in 𝓝[<] r, (Fc.F (c.pos t)).im = 0 ∧ (Fc.F (c.pos t)).re < 0 from by
          filter_upwards [nhdsWithin_le_nhds (flat_sign hFc), self_mem_nhdsWithin] with t h1 h2
          exact ⟨h1.1, h1.2.1 h2⟩)
      obtain ⟨x, hx1, hx2, hx0⟩ := ((show ∀ᶠ x : ℝ in atBot, _ from hkc).and
        (h1.and (eventually_lt_atBot (0 : ℝ)))).exists
      rw [hτ x hx0, halfArg_pos ec (by rw [Complex.neg_im, hx2.1, neg_zero])
        (by rw [Complex.neg_re]; linarith [hx2.2]), eL] at hx1
      have h3 : (2 * π) * (kc : ℝ) = (2 * π) * (mc : ℝ) := by linear_combination hx1
      exact mul_left_cancel₀ Real.two_pi_pos.ne' h3
    have hN : (nb : ℝ) - mb = nc - mc := by
      obtain ⟨t, ⟨y1, hy1, e1, l1⟩, y2, hy2, e2, l2⟩ := (hgb.and hgc).exists
      have ey : y1 = y2 := P.inj hy1 hy2 (e1.trans e2.symm)
      rw [ey] at l1
      have h := tendsto_nhds_unique l1 l2
      have h3 : (2 * π) * ((nb : ℝ) - kb) = (2 * π) * ((nc : ℝ) - kc) := by linarith
      have h4 := mul_left_cancel₀ Real.two_pi_pos.ne' h3
      rw [ekb, ekc] at h4
      exact h4
    have hrel : dc = db + π * chi k := by
      have eN : ((nc - mc : ℤ) : ℝ) = ((nb - mb : ℤ) : ℝ) := by
        push_cast
        linarith
      rw [hdb, hdc, eN, hoff]
      ring
    have hlow_b : -π * chi k < eb.sign * db := htb.1.1
    have hlow_c : -π * chi k < ec.sign * dc := htc.1.1
    rw [hsb', neg_one_mul] at hlow_b
    rw [hsc', one_mul] at hlow_c
    have zb : db = 0 → a.sameOut b u v := fun h =>
      swap_out (htb.2.2.2.1.1 (by rw [h, mul_zero]))
    have zc : dc = 0 → a.sameOut c u r := fun h =>
      swap_out (htc.2.2.2.1.1 (by rw [h, mul_zero]))
    constructor
    · rintro ⟨j, hj⟩
      set i : ℤ := nb - mb + j with hi
      have e : db = (i : ℝ) * (2 * π * chi k) := by
        rw [hdb, hj, hi, hP]
        push_cast
        ring
      have h1 := int_bound (2 * i) 1 (by push_cast; linear_combination hlow_b + e.symm.le)
      have h2 := int_bound (-2) (2 * i) (by
        rw [hrel] at hlow_c
        push_cast
        linear_combination hlow_c + e.le)
      have : i = 0 := by omega
      exact zb (by rw [e, this]; simp)
    · rintro ⟨j, hj⟩
      set i : ℤ := nc - mc + j with hi
      have e : dc = (i : ℝ) * (2 * π * chi k) := by
        rw [hdc, hj, hi, hP]
        push_cast
        ring
      have h1 := int_bound (-1) (2 * i) (by push_cast; linear_combination hlow_c + e.le)
      have h2 := int_bound (2 * i) 2 (by
        have e' : db = dc - π * chi k := by rw [hrel]; ring
        push_cast
        linear_combination hlow_b + e'.symm.le + e.symm.le)
      have : i = 0 := by omega
      exact zc (by rw [e, this]; simp)

end IGBlueprint.Lib.N34_4
