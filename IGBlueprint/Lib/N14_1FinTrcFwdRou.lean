import IGBlueprint.Lib.N14_1FinTrcFwdSto

/-!
# The low route behind a slit, part two

* `Sto.zone`: the open zone below the tip, between the tip and the wall, is in the region behind the slit.
* **`Sto.route`**: there is a low route.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N14_1FinTrcRom (iv path_set)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {s : Side} {X q : Curve} {f Z : SphereMap} {b φ : ℝ} {ζ₀ : ℂ}

theorem bank_l : bankCoord .left = π := rfl
theorem bank_r : bankCoord .right = 0 := rfl

theorem zone_wal {s : Side} {φ h : ℝ} {ζ : ℂ} (hz : ζ ∈ Zone s φ) : wal s h ∈ Zone s φ := by
  cases s <;> simp only [Zone, wal, bank_l, bank_r, mem_ofPred_eq] at hz ⊢
  · exact ⟨hz.1.trans hz.2, le_rfl⟩
  · exact ⟨le_rfl, hz.1.trans hz.2⟩

theorem zone_convex (s : Side) (φ : ℝ) : Convex ℝ (Zone s φ) := by
  cases s
  · exact (convex_halfSpace_im_ge φ).inter (convex_halfSpace_im_le π)
  · exact (convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le φ)

/-- The open zone below the level `-b`. -/
def Und (s : Side) (φ b : ℝ) : Set ℂ := {ζ ∈ Zone s φ | (0 < ζ.im ∧ ζ.im < π) ∧ -b - 1 < ζ.re ∧ ζ.re < -b}

theorem und_convex (s : Side) (φ b : ℝ) : Convex ℝ (Und s φ b) :=
  (zone_convex s φ).inter (((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt π)).inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)))

/-- Near a point of the wall the open zone fills the half plane. -/
theorem und_near (h : Sto s X f Z q b φ ζ₀) : ∀ᶠ p in 𝓝 (logPoint (wal s (-b - 1 / 2))), p ∈ half → p ∈ logPoint '' Und s φ b := by
  have hπ := Real.pi_pos
  obtain ⟨ε, e0, e1, e2, e3⟩ : ∃ ε > 0, ε < 1 / 2 ∧ ε < π / 2 ∧ ε < |ζ₀.im - bankCoord s| := by
    have h1 : 0 < |ζ₀.im - bankCoord s| := abs_pos.2 (by
      cases s
      · rw [bank_l]; linarith [h.im1]
      · rw [bank_r]; linarith [h.im0])
    refine ⟨min (1 / 4) (min (π / 4) (|ζ₀.im - bankCoord s| / 2)), by positivity, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have ho : IsOpen (logPoint '' ball (wal s (-b - 1 / 2)) ε) := by
    have : logPoint '' ball (wal s (-b - 1 / 2)) ε = pt '' (Complex.exp '' ball (wal s (-b - 1 / 2)) ε) := by rw [image_image]; rfl
    rw [this]; exact OnePoint.isOpenMap_coe _ (Complex.isOpenMap_exp _ isOpen_ball)
  filter_upwards [ho.mem_nhds ⟨_, mem_ball_self e0, rfl⟩] with p hp hh
  obtain ⟨ζ, hζ, rfl⟩ := hp
  have h1 : 0 < Real.sin ζ.im := by
    have := N17_2Chart.mem_half.1 hh
    rw [Complex.exp_im] at this
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 this
  rw [mem_ball, dist_eq_norm] at hζ
  have h2 := (Complex.abs_re_le_norm _).trans_lt hζ
  have h3 := (Complex.abs_im_le_norm _).trans_lt hζ
  rw [Complex.sub_re, abs_lt] at h2
  rw [Complex.sub_im, abs_lt] at h3
  simp only [wal] at h2 h3
  have hm := h.mem
  refine ⟨ζ, ?_, rfl⟩
  cases s <;> simp only [Zone, bank_l, bank_r, mem_ofPred_eq] at h3 e3 hm ⊢
  · have h4 : ζ.im < π := by
      by_contra h5
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ζ.im - π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    rw [abs_of_neg (by linarith [h.im1])] at e3
    exact ⟨⟨by linarith, h4.le⟩, ⟨by linarith, h4⟩, by linarith, by linarith⟩
  · have h4 : 0 < ζ.im := by
      by_contra h5
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := ζ.im) (by linarith) (by linarith)
      linarith
    rw [abs_of_pos (by linarith [h.im0])] at e3
    exact ⟨⟨h4.le, by linarith⟩, ⟨h4, by linarith⟩, by linarith, by linarith⟩

namespace Sto

/-- A chart coordinate of a point of the wall. -/
theorem wall_pt (h : Sto s X f Z q b φ ζ₀) (l : ℝ) : ∃ y₀ ∈ s.opp.ray, f (realPt y₀) = logPoint (wal s l) := by
  have h1 : logPoint (wal s l) ∈ bank f s.opp := by
    rw [h.dom.ray, wal_eq]
    refine ⟨_, ?_, rfl⟩
    show 0 < s.sign * (s.sign * Real.exp l)
    rw [← mul_assoc, show s.sign * s.sign = 1 by cases s <;> simp [Side.sign], one_mul]; exact Real.exp_pos l
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h1
  exact ⟨y, hy, e⟩

/-- **The open zone is in the region behind the slit.** -/
theorem zone (h : Sto s X f Z q b φ ζ₀) : logPoint '' Und s φ b ⊆ (f ∘ Z) '' half := by
  have hz : Zp (f ∘ Z) := N10_4Fin.zp_comp h.dom.cht h.zp
  refine h.stay ((und_convex s φ b).isPreconnected.image _ (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn) ?_ ?_ ?_ ?_
  · rintro _ ⟨ζ, hζ, rfl⟩; exact log_half hζ.2.1.1 hζ.2.1.2
  · rintro p hp ⟨ζ, hζ, e⟩
    rcases h.slit p hp with h1 | h1
    · have h2 : ¬ high ζ.re (logPoint ζ₀) := by rw [← h1, ← e, high_log]; exact lt_irrefl _
      rw [high_log, h.re] at h2; exact h2 hζ.2.2.2
    · rw [← e, high_log] at h1; exact lt_asymm h1 hζ.2.2.2
  · rintro _ ⟨ζ, hζ, rfl⟩; exact h.clear ζ hζ.1 hζ.2.2.1.le hζ.2.2.2.le
  · obtain ⟨y₀, hy, e⟩ := h.wall_pt (-b - 1 / 2)
    obtain ⟨x, hx, e'⟩ := h.land (by linarith) hy e
    have h1 : ContinuousWithinAt (f ∘ Z) half (realPt x) := (hz.cont _ (N2_9.realPt_mem_closure_half x)).mono subset_closure
    have h2 : Tendsto (f ∘ Z) (𝓝[half] (realPt x)) (𝓝 (logPoint (wal s (-b - 1 / 2)))) := by
      have : (f ∘ Z) (realPt x) = logPoint (wal s (-b - 1 / 2)) := by rw [Function.comp_apply, e', e]
      rw [← this]; exact h1
    have h3 : NeBot (𝓝[half] (realPt x)) := mem_closure_iff_nhdsWithin_neBot.1 (N2_9.realPt_mem_closure_half x)
    obtain ⟨p, hp, hp'⟩ := ((h2.eventually (und_near h)).and self_mem_nhdsWithin).exists
    exact ⟨_, hp (hz.up hp'), p, hp', rfl⟩

/-- A path in the open zone, read in the chart. -/
theorem lift (h : Sto s X f Z q b φ ζ₀) {ζ₁ ζ₂ : ℂ} (_h1 : ζ₁ ∈ Und s φ b) (h2 : ∀ t ∈ Ico (0 : ℝ) 1, ζ₁ + t * (ζ₂ - ζ₁) ∈ Und s φ b) :
    ∃ p ∈ closure half, (f ∘ Z) p = logPoint ζ₂ ∧ ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ closure half ∧ p ∈ K ∧ iv (f ∘ Z) (logPoint ζ₁) ∈ K ∧
      ∀ r ∈ K, ∃ t ∈ I, (f ∘ Z) r = logPoint (ζ₁ + t * (ζ₂ - ζ₁)) := by
  have hz : Zp (f ∘ Z) := N10_4Fin.zp_comp h.dom.cht h.zp
  obtain ⟨p, hp, e, K, k1, k2, k3, k4, k5⟩ := path_set hz (γ := fun t => logPoint (ζ₁ + t * (ζ₂ - ζ₁)))
    ((OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (by fun_prop))).continuousOn) fun t ht => h.zone ⟨_, h2 t ht, rfl⟩
  refine ⟨p, hp, by rw [e]; simp, K, k1, k2, k3, by simpa using k4, fun r hr => ?_⟩
  obtain ⟨t, ht, e'⟩ := k5 r hr
  exact ⟨t, ht, e'.symm⟩

/-- **The low route.** -/
theorem route (h : Sto s X f Z q b φ ζ₀) : ∃ K, Low (f ∘ Z) (-b) K := by
  set ζ₂ := wal s (-b - 1 / 2) with h2
  set ζ₁ : ℂ := ζ₀ + (1 / 2 : ℝ) * (ζ₂ - ζ₀) with h1
  have r0 := h.re
  have r2 : ζ₂.re = -b - 1 / 2 := rfl
  have im : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ζ₀.im + t * (ζ₂.im - ζ₀.im) ∧ ζ₀.im + t * (ζ₂.im - ζ₀.im) < π := fun t ht => by
    have a0 := h.im0; have a1 := h.im1; have hπ := Real.pi_pos
    have e2 : ζ₂.im = 0 ∨ ζ₂.im = π := by
      cases s
      · exact .inr rfl
      · exact .inl rfl
    rcases e2 with e2 | e2 <;> rw [e2]
    · constructor
      · nlinarith [mul_pos (sub_pos.2 ht.2) a0]
      · nlinarith [mul_pos ht.1 a0]
    · constructor
      · nlinarith [mul_pos ht.1 (sub_pos.2 a1)]
      · nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 a1)]
  have seg : ∀ t ∈ Ioo (0 : ℝ) 1, ζ₀ + t * (ζ₂ - ζ₀) ∈ Und s φ b := fun t ht => by
    refine ⟨?_, ?_, ?_⟩
    · have := (zone_convex s φ) h.mem (zone_wal (h := -b - 1 / 2) h.mem) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      convert this using 1
      simp only [Complex.real_smul]; push_cast; ring
    · simpa using im t ht
    · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, r0, r2]
      constructor <;> nlinarith [ht.1, ht.2]
  have hz1 : ζ₁ ∈ Und s φ b := seg _ ⟨by norm_num, by norm_num⟩
  have re1 : ζ₁.re = -b - 1 / 4 := by simp [h1, r0, r2]; ring
  obtain ⟨p, hp, ep, K, k1, k2, k3, k4, k5⟩ := h.lift (ζ₂ := ζ₀) hz1 fun t ht => by
    have := seg ((1 - t) / 2) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    convert this using 1
    rw [h1]; push_cast; ring
  obtain ⟨p', hp', ep', K', k1', k2', k3', k4', k5'⟩ := h.lift (ζ₂ := ζ₂) hz1 fun t ht => by
    have := seg ((1 + t) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    convert this using 1
    rw [h1]; push_cast; ring
  have p0 : p = pt 0 := h.tip p hp (h.dom.cht.inj (h.zp.maps hp) (h.geo.sub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (ep.trans h.fin.symm))
  obtain ⟨y₀, hy, e⟩ := h.wall_pt (-b - 1 / 2)
  have hnt := h.not_slit (by linarith) e
  have hΦ0 : ∀ ζ : ℂ, (f ∘ Z) pole ≠ logPoint ζ := fun ζ e1 => by
    rw [Function.comp_apply, h.geo.inf, h.dom.f1] at e1
    exact Complex.exp_ne_zero ζ (OnePoint.coe_injective e1).symm
  obtain ⟨x, hx, rfl, ex⟩ : ∃ x ∈ s.opp.ray, p' = realPt x ∧ Z (realPt x) = realPt y₀ := by
    have e1 : Z p' = realPt y₀ := h.dom.cht.inj (h.zp.maps hp') (N2_9.realPt_mem_closure_half y₀) (ep'.trans e.symm)
    rcases N7_3Fin.closed_cases hp' with h3 | h3 | ⟨x, rfl⟩
    · exact absurd (e1 ▸ h.zp.up h3) (real_not _)
    · exact absurd (h3 ▸ ep') (hΦ0 _)
    · rcases ray_or x s with rfl | hx | hx
      · rw [N7_3Fin.realPt_zero, h.geo.tip] at e1
        exact absurd (e1 ▸ h.fin_half) (real_not _)
      · rcases h.geo.bd s x hx with h4 | ⟨y, hy', h4⟩
        · exact absurd (e1 ▸ h4) hnt
        · have : y = y₀ := Complex.ofReal_injective (OnePoint.coe_injective (h4.symm.trans e1))
          subst this
          exact absurd (⟨y, hy, rfl⟩ : realPt y ∈ s.opp.physicalRay) (ray_disj ⟨y, hy', rfl⟩)
      · exact ⟨x, hx, rfl, e1⟩
  set i := s.opp with hi
  have hii : i.sign * i.sign = 1 := by cases i <;> simp [Side.sign]
  set R : Set Sph := realPt '' {x' | i.sign * x ≤ i.sign * x'}
  have hR : IsPreconnected R := ((convex_Ici (i.sign * x)).linear_preimage (LinearMap.mulLeft ℝ i.sign)).isPreconnected.image _
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  have hRl : ∀ r ∈ R, ∃ l ≤ -b - 1 / 2, (f ∘ Z) r = logPoint (wal s l) := by
    rintro _ ⟨x', hx', rfl⟩
    rcases (show i.sign * x ≤ i.sign * x' from hx').eq_or_lt with h3 | h3
    · have : x = x' := mul_left_cancel₀ (sgn_ne i) h3
      exact ⟨_, le_rfl, by rw [← this, Function.comp_apply, ex, e]⟩
    · obtain ⟨y', e1, -, e2⟩ := h.geo.mono i x hx x' h3 y₀ ex hnt
      have h4 : y' ∈ i.ray := lt_trans hy e2
      rw [Function.comp_apply, e1]
      refine h.low_of h4 hy e ?_
      have h5 := abs_of_pos (show 0 < i.sign * y₀ from hy)
      have h6 := abs_of_pos (show 0 < i.sign * y' from h4)
      rw [abs_mul, sgn_abs, one_mul] at h5 h6
      rw [h5, h6]; exact e2.le
  refine ⟨(K ∪ K') ∪ R, ?_, ?_, .inl (.inl (p0 ▸ k3)), ?_, fun R₀ => ?_, ?_⟩
  · exact (k1.union _ k4 k4' k1').union _ (.inr k3') ⟨x, show i.sign * x ≤ i.sign * x from le_rfl, rfl⟩ hR
  · refine union_subset (union_subset k2 k2') ?_
    rintro _ ⟨x', -, rfl⟩; exact N2_9.realPt_mem_closure_half x'
  · rintro ((h3 | h3) | ⟨x', -, h3⟩)
    · obtain ⟨t, -, h4⟩ := k5 _ h3; exact hΦ0 _ h4
    · obtain ⟨t, -, h4⟩ := k5' _ h3; exact hΦ0 _ h4
    · exact OnePoint.coe_ne_infty _ h3
  · refine ⟨((i.sign * (|x| + |R₀| + 1) : ℝ) : ℂ), .inr ⟨_, ?_, rfl⟩, ?_⟩
    · show i.sign * x ≤ i.sign * (i.sign * (|x| + |R₀| + 1))
      rw [← mul_assoc, hii, one_mul]
      have := le_abs_self (i.sign * x)
      rw [abs_mul, sgn_abs, one_mul] at this
      linarith [abs_nonneg R₀]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sgn_abs, one_mul, abs_of_nonneg (by positivity)]
      linarith [le_abs_self R₀, abs_nonneg x]
  · rintro r ((h3 | h3) | h3)
    · obtain ⟨t, ht, h4⟩ := k5 _ h3
      rw [h4, high_log, not_lt]
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, r0, re1]
      nlinarith [ht.2]
    · obtain ⟨t, ht, h4⟩ := k5' _ h3
      rw [h4, high_log, not_lt]
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, r2, re1]
      nlinarith [ht.1]
    · obtain ⟨l, hl, h4⟩ := hRl r h3
      rw [h4, high_log, not_lt]
      show l ≤ -b
      linarith

end Sto
end IGBlueprint.Lib.N14_1FinTrcFwd
