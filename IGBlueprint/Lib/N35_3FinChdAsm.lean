import IGBlueprint.Lib.N35_3FinChdDefs

/-!
# Node 35.3: `ChordCapFollow35` from the launch and from the pairs of interior targets
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- The far targets. -/
def far35 (n : ℕ) : ℂ := ((100*((n:ℝ)+1) : ℝ) : ℂ) * Complex.I

theorem far_im35 (n : ℕ) : (far35 n).im = 100*((n:ℝ)+1) := by simp [far35]
theorem far_re35 (n : ℕ) : (far35 n).re = 0 := by simp [far35]

theorem far_mem35 (n : ℕ) : far35 n ∈ H := by
  show 0 < (far35 n).im
  rw [far_im35]; positivity

theorem norm_far35 (n : ℕ) : ‖far35 n‖ = 100*((n:ℝ)+1) := by
  rw [far35, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The point over a far target in the second chart. -/
theorem far_pole35 (n : ℕ) {e : ℝ} (he : 1000*((n:ℝ)+1) < e) :
    8*((n:ℝ)+1) < ((e:ℂ)*far35 n/(e-far35 n)).im := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  set m : ℝ := (n:ℝ)+1
  have e1 : ((e:ℂ)*far35 n/(e-far35 n)).im = e^2*(100*m)/(e^2+(100*m)^2) := by
    rw [Complex.div_im]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, far_im35, far_re35]
    have h1 : e^2+(100*m)^2 ≠ 0 := by positivity
    have h2 : (e - 0) * (e - 0) + (0 - 100 * m) * (0 - 100 * m) = e^2+(100*m)^2 := by ring
    rw [h2, ← sub_div]
    congr 1
    ring
  rw [e1, lt_div_iff₀ (by positivity)]
  have h1 : (1000*m)^2 < e^2 := by
    refine pow_lt_pow_left₀ he (by positivity) two_ne_zero
  nlinarith [mul_pos hn hn, mul_lt_mul_of_pos_left h1 hn]

/-- The far targets tend to `1` in the chart of `u`. -/
theorem tendsto_far35 (u : ℂ) :
    Tendsto (fun n : ℕ => (far35 n - u)/(far35 n - star u)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => ‖far35 n‖) atTop atTop := by
    simp_rw [norm_far35]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
  have h2 : Tendsto (fun n : ℕ => far35 n - star u) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun n => norm_sub_norm_le _ _) ?_
    exact tendsto_atTop_add_const_right _ _ h1
  have h3 := (tendsto_inv₀_cobounded.comp h2).const_mul (star u - u)
  have h4 : Tendsto (fun n : ℕ => 1 + (star u - u) * (far35 n - star u)⁻¹) atTop (𝓝 1) := by
    simpa using h3.const_add 1
  refine h4.congr' ?_
  filter_upwards [h1.eventually_gt_atTop ‖star u‖] with n hn
  have h5 : far35 n - star u ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hn; exact lt_irrefl _ hn
  field_simp
  ring

/-- Before a time at which a half disc at infinity is left the branch stays bounded. -/
theorem bounded_tip35 {r : Radial} (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (hW : Continuous r.W) (h1 : cis (r.W 0) ≠ 1) (u : ℂ) (q : ℝ≥0) {η : ℝ} (hη : 0 < η)
    (hd : ball (1:ℂ) η ∩ D ⊆ r.dom q) :
    ∃ B : ℝ, ∀ s ≤ q, ∃ ζ : ℂ, diskToHalf u (pt (r.tip s)) = pt ζ ∧ ‖ζ‖ ≤ B := by
  obtain ⟨c, -, η', hη', δ, hδ, H⟩ := clearancePole35 r.W hW h1 q η hη hd
  have hgen : ∀ t, diskGenerated r.W t := fun t => hr.2.1.2 t (by rw [hr.1]; exact ENNReal.coe_lt_top)
  refine ⟨2*‖u‖/η', fun s hs => ?_⟩
  set q1 : ℝ≥0 := q + ⟨δ, hδ.le⟩
  have hq1 : (q1:ℝ) ≤ q + δ := le_of_eq rfl
  have hs1 : s < q1 := lt_of_le_of_lt hs (lt_add_of_pos_right _ hδ)
  have h2 := N35_3Zer.tip_removed hW hgen hs1
  have h3 : closure {y : ℂ | y ∈ D ∧ y ∉ radialDomain r.W q1} ⊆ (ball (1:ℂ) η')ᶜ :=
    closure_minimal (fun y hy hb => hy.2 (H q1 hq1 y ⟨hb, hy.1⟩).1) isOpen_ball.isClosed_compl
  have h4 : η' ≤ ‖1 - r.tip s‖ := by
    have := h3 h2
    rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at this
    exact this
  have h5 : r.tip s ≠ 1 := fun h => by
    rw [h, sub_self, norm_zero] at h4; linarith
  refine ⟨_, diskToHalf_coe35 u _ h5, ?_⟩
  rw [norm_div]
  refine div_le_div₀ (by positivity) ?_ hη' h4
  have h6 : ‖r.tip s‖ ≤ 1 := N35_3Zer.norm_tip_le (hgen s)
  calc ‖u - r.tip s * star u‖ ≤ ‖u‖ + ‖r.tip s * star u‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + 1*‖u‖ := by
      rw [norm_mul, norm_star]
      gcongr
    _ = 2*‖u‖ := by ring

/-- The seed is not the point over infinity. -/
theorem seed_ne35 (w : Word) (K : ℝ) {u : ℂ} (hu : u ∈ H) : cis (w.circular K u).w ≠ 1 := by
  have h : (w.circular K u).w = loc u 0 := rfl
  obtain ⟨h1, h2⟩ := loc_mem hu 0
  rw [h, cis, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hr : loc u 0 = n * fullTurn := by
    have := congrArg Complex.im hn
    simpa [fullTurn] using this
  rw [hr] at h1 h2
  have hf : 0 < fullTurn := by unfold fullTurn; positivity
  have a : (0:ℤ) < n := by
    have := pos_of_mul_pos_left h1 hf.le
    exact_mod_cast this
  have b : n < (1:ℤ) := by
    have : (n:ℝ) < 1 := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    exact_mod_cast this
  omega

/-- **The chordal cap piece**, from the launch and from the pairs of interior targets. -/
theorem chordCapFollow35_of_pieces (hL : ChordLaunch35) (hF : DiskFollow35) : ChordCapFollow35 := by
  intro K w hK hw hg u hu hiu q ρ η hρ hρ1 hη
  have hb : w.branching K := branching_of_circular hw hu hiu.1
  have hall := fun n => interiorGraph_all35 K w hK hb (far35 n) (far_mem35 n)
  have he : ∀ n : ℕ, ∃ e : ℝ, 1000*((n:ℝ)+1) < e ∧ e ∉ w.marks := fun n => by
    obtain ⟨e, h1, h2⟩ := (Ioi_infinite (1000*((n:ℝ)+1))).exists_notMem_finite (N35_3Zer.finite_marks w)
    exact ⟨e, h1, h2⟩
  choose e he1 he2 using he
  have h1 := ae_all_iff.2 fun n : ℕ => hL K w hK hb (far35 n) (far_mem35 n) (hall n) (e n) ((n:ℝ)+1)
    (by positivity) (by have := he1 n; have : (0:ℝ) ≤ n := n.cast_nonneg; linarith) (he2 n)
    (far_pole35 n (he1 n))
  have h2 : ∀ᵐ h ∂w.field K, ∀ n : ℕ, far35 n ≠ u → ∀ q : ℝ≥0,
      (far35 n-u)/(far35 n-star u) ∈ (radialTarget K w u h).dom q →
        ∃ s ∈ unitInterval, (interiorTarget K w (far35 n) h).part 0 s = radialCut35 (radialTarget K w u h) u q := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : far35 n = u
    · exact ae_of_all _ fun h h' => absurd hn h'
    · filter_upwards [hF K w hK hb u (far35 n) hu (far_mem35 n) hn hiu (hall n)] with h hh _
      exact hh
  have h3 := ae_all_iff.2 fun n : ℕ => (hall n).2.2.2.2.2
  filter_upwards [h1, h2, h3, hiu.2.2.2.2.2, driver35 K w hK u hu hiu] with h k1 k2 k3 hr hd
  intro r hcond τ q' hqτ hτq' hcap t ht hpart
  have hdom : ball (1:ℂ) η ∩ D ⊆ r.dom q' := fun z hz => by
    by_contra hn
    exact lt_asymm (hcond z hz).2 (hcap z (hcond z hz).1 hn)
  obtain ⟨B, hB⟩ := bounded_tip35 hr hd.1 (by rw [hd.2]; exact seed_ne35 w K hu) u q' hη hdom
  -- a far target
  have ev1 : ∀ᶠ n : ℕ in atTop, (far35 n - u)/(far35 n - star u) ∈ ball (1:ℂ) η :=
    (tendsto_far35 u).eventually (ball_mem_nhds _ hη)
  have ev2 : ∀ᶠ n : ℕ in atTop, 2*B + ‖u‖ + 1 < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨n, hn1, hn2⟩ := (ev1.and ev2).exists
  have hB0 : 0 ≤ B := by
    obtain ⟨ζ, -, hζ⟩ := hB 0 bot_le
    exact (norm_nonneg _).trans hζ
  have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
  have hne : far35 n ≠ u := fun h' => by
    have := norm_far35 n
    rw [h'] at this
    linarith [norm_nonneg u]
  have hzD : (far35 n - u)/(far35 n - star u) ∈ D := halfChart_mem hu (far_mem35 n)
  obtain ⟨s, hs, hcut⟩ := k2 n hne q' (hdom ⟨hn1, hzD⟩)
  have htr := trace_radialCut35 hr hu q'
  have hbd : ∀ x ∈ (radialCut35 r u q').trace, ∃ ζ : ℂ, x = pt ζ ∧ ‖ζ‖ ≤ B := by
    rw [htr]
    rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    exact hB s' hs'.2
  obtain ⟨σ, hσ⟩ := finiteParam35 (k3 n) (far_mem35 n) hs (by
    intro hmem
    change pt (far35 n) ∈ ((interiorTarget K w (far35 n) h).part 0 s).trace at hmem
    rw [hcut] at hmem
    obtain ⟨ζ, h5, h6⟩ := hbd _ hmem
    rw [← OnePoint.coe_injective h5, norm_far35] at h6
    linarith [norm_nonneg u])
  change (interiorTarget K w (far35 n) h).part 0 s = _ at hσ
  obtain ⟨t1, ht1, h5⟩ := k1 n σ (fun s' hs' => by
    have h6 : diskToHalf (far35 n) (pt ((radialTarget K w (far35 n) h).tip s')) ∈
        (radialCut35 (radialTarget K w (far35 n) h) (far35 n) σ).trace := by
      rw [trace_radialCut35 (k3 n) (far_mem35 n)]
      exact ⟨_, ⟨s', ⟨bot_le, hs'⟩, rfl⟩, rfl⟩
    rw [← hσ, hcut] at h6
    obtain ⟨ζ, h7, h8⟩ := hbd _ h6
    exact ⟨ζ, h7, by linarith [norm_nonneg u]⟩)
  rw [← hσ, hcut] at h5
  obtain ⟨t', ht', h6⟩ := (cutOrder35 r hr u hu _ τ t ht hpart).2 q' t1 hτq' ht1 h5
  exact ⟨t', ⟨ht.1.trans ht'.1, ht'.2⟩, ht'.1, h6⟩

end IGBlueprint.Lib.N35_3
