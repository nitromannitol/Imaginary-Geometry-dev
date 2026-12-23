import IGBlueprint.Lib.N77_4FinTipDefs
import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.SectorSeparation

/-!
# Node 77.4: two preimages of one point in one period cut the fill

`loop_jordan`: a loop on the sphere has two open sides, each adherent to every point of the loop. `no_two`: let `φ` be a chart of
the closed strip, periodic, injective up to the period inside, with open image `R` of the inside, and let the left side go into a set
`K` off `R`. If `K` without `p` is connected, then `φ (a i) = φ (b i) = p` with `a < b < a + 2π` is impossible. The broken line
`bend` from `a i` to `b i` through the strip becomes a Jordan curve `J` which meets `K` in `p` only. The triangle `low` below the line
and the rest `high` of the period go to connected sets off `J`, both adherent to `K` without `p` (the chart is not constant on an
interval of the side), so both lie on the same side of `J` as `K` without `p`; but they fill `R` off `J`, which has points on both sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N77_4FinTip

/-- Jordan's theorem on the sphere for a loop. -/
theorem loop_jordan {u : ℝ → Sph} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Ico 0 1)) (h01 : u 0 = u 1)
    {z : Sph} (hz : z ∉ u '' Icc 0 1) :
    ∃ A B : Set Sph, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ (u '' Icc 0 1)ᶜ = A ∪ B ∧
      u '' Icc 0 1 ⊆ closure A ∧ u '' Icc 0 1 ⊆ closure B := by
  obtain ⟨h, hh⟩ := SectorSeparation.exists_homeo_pole z
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, h (u s) ≠ pole := fun s hs he =>
    hz ⟨s, hs, h.injective (he.trans hh.symm)⟩
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, pt (value (h (u s))) = h (u s) := fun s hs => SectorSeparation.pt_value_of_ne (hne s hs)
  have hJ : LQGMetric.JordanMap.IsJordanCurve ((fun s => value (h (u s))) '' Icc 0 1) := by
    refine N74_1Jordan.jordan_of_loop (fun s hs => ?_) (fun s hs t ht e => hi hs ht (h.injective ?_)) (by simp only [h01])
    · have h1 : ContinuousAt value (h (u s)) := by
        rw [← hv s hs]; exact N1_1.continuousAt_value _
      exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun s => h (u s)) h1 (h.continuous.comp_continuousOn hu s hs)
    · rw [← hv s ⟨hs.1, hs.2.le⟩, ← hv t ⟨ht.1, ht.2.le⟩]; exact congrArg pt e
  obtain ⟨γ, hγc, hγi, hγ⟩ := hJ
  have e : (fun w => h.symm (pt (γ w))) '' Metric.sphere (0 : ℂ) 1 = u '' Icc 0 1 := by
    rw [← image_image (fun x => h.symm (pt x)) γ, hγ, image_image]
    exact image_congr fun s hs => by rw [hv s hs, h.symm_apply_apply]
  have := SectorSeparation.sph_jordan (γ := fun w => h.symm (pt (γ w)))
    ((h.symm.continuous.comp OnePoint.continuous_coe).comp_continuousOn hγc)
    (fun x hx y hy hxy => hγi hx hy (OnePoint.coe_injective (h.symm.injective hxy))) (z := z) (by rwa [e])
  rwa [e] at this

/-- The broken line. -/
def bend (m a b s : ℝ) : ℂ := ⟨m / 2 * min s (1 - s), a + (b - a) * s⟩

def low (m a b : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re * (b - a) < m / 2 * (z.im - a) ∧ z.re * (b - a) < m / 2 * (b - z.im)}

def box (m a : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 m ∧ z.im ∈ Icc a (a + fullTurn)}

def high (m a b : ℝ) : Set ℂ :=
  (box m a ∩ {z | m / 2 * (z.im - a) < z.re * (b - a)}) ∪ (box m a ∩ {z | m / 2 * (b - z.im) < z.re * (b - a)})

theorem low_conv (m a b : ℝ) : Convex ℝ (low m a b) := by
  rintro x ⟨h1, h2, h3⟩ y ⟨k1, k2, k3⟩ s t hs ht hst
  obtain rfl : t = 1 - s := by linarith
  simp only [low, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rcases hs.eq_or_lt with rfl | hs'
  · simp only [zero_mul, zero_add, sub_zero, one_mul]; exact ⟨k1, k2, k3⟩
  · refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_pos hs' h1, mul_nonneg ht k1.le]
    · nlinarith [mul_lt_mul_of_pos_left h2 hs', mul_le_mul_of_nonneg_left k2.le ht]
    · nlinarith [mul_lt_mul_of_pos_left h3 hs', mul_le_mul_of_nonneg_left k3.le ht]

theorem half_conv (m a c d e : ℝ) : Convex ℝ (box m a ∩ {z : ℂ | c * z.im + d < z.re * e}) := by
  rintro x ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ y ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5⟩ s t hs ht hst
  obtain rfl : t = 1 - s := by linarith
  simp only [mem_ofPred_eq] at h5 k5
  simp only [box, mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Icc, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rcases hs.eq_or_lt with rfl | hs'
  · simp only [zero_mul, zero_add, sub_zero, one_mul]; exact ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5⟩
  · refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · nlinarith [mul_pos hs' h1, mul_nonneg ht k1.le]
    · nlinarith [mul_lt_mul_of_pos_left h2 hs', mul_le_mul_of_nonneg_left k2.le ht]
    · nlinarith [mul_le_mul_of_nonneg_left h3 hs, mul_le_mul_of_nonneg_left k3 ht]
    · nlinarith [mul_le_mul_of_nonneg_left h4 hs, mul_le_mul_of_nonneg_left k4 ht]
    · nlinarith [mul_lt_mul_of_pos_left h5 hs', mul_le_mul_of_nonneg_left k5.le ht]

theorem high_conn {m a b : ℝ} (hm : 0 < m) (hab : a < b) (hb : b < a + fullTurn) : IsPreconnected (high m a b) := by
  have h1 := (half_conv m a (m / 2) (-(m / 2 * a)) (b - a)).isPreconnected
  have h2 := (half_conv m a (-(m / 2)) (m / 2 * b) (b - a)).isPreconnected
  have e1 : {z : ℂ | m / 2 * z.im + -(m / 2 * a) < z.re * (b - a)} = {z | m / 2 * (z.im - a) < z.re * (b - a)} := by
    ext z; simp only [mem_ofPred_eq]; rw [show m / 2 * z.im + -(m / 2 * a) = m / 2 * (z.im - a) by ring]
  have e2 : {z : ℂ | -(m / 2) * z.im + m / 2 * b < z.re * (b - a)} = {z | m / 2 * (b - z.im) < z.re * (b - a)} := by
    ext z; simp only [mem_ofPred_eq]; rw [show -(m / 2) * z.im + m / 2 * b = m / 2 * (b - z.im) by ring]
  rw [e1] at h1; rw [e2] at h2
  have hp : 0 < m * (b - a) := mul_pos hm (sub_pos.2 hab)
  have hx : (⟨3 / 4 * m, (a + b) / 2⟩ : ℂ) ∈ box m a :=
    ⟨⟨by show 0 < 3 / 4 * m; linarith, by show 3 / 4 * m < m; linarith⟩,
      by show a ≤ (a + b) / 2; linarith, by show (a + b) / 2 ≤ a + fullTurn; linarith⟩
  exact h1.union (⟨3 / 4 * m, (a + b) / 2⟩ : ℂ) ⟨hx, by show m / 2 * ((a + b) / 2 - a) < 3 / 4 * m * (b - a); nlinarith⟩
    ⟨hx, by show m / 2 * (b - (a + b) / 2) < 3 / 4 * m * (b - a); nlinarith⟩ h2

theorem bend_cont (m a b : ℝ) : Continuous (bend m a b) := by
  have e : bend m a b = fun s : ℝ => ((m / 2 * min s (1 - s) : ℝ) : ℂ) + ((a + (b - a) * s : ℝ) : ℂ) * Complex.I := by
    funext s; exact Complex.mk_eq_add_mul_I _ _
  rw [e]; fun_prop

theorem bend_open {m a b s : ℝ} (hm : 0 < m) (hs : s ∈ Ioo (0 : ℝ) 1) : bend m a b s ∈ openStrip m := by
  have h1 : 0 < min s (1 - s) := lt_min hs.1 (by linarith [hs.2])
  have h2 : min s (1 - s) ≤ 1 := (min_le_left _ _).trans hs.2.le
  exact ⟨mul_pos (half_pos hm) h1, by show m / 2 * min s (1 - s) < m; nlinarith⟩

theorem side_closure {S : Set ℂ} {t : ℝ} (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, (⟨ε, t⟩ : ℂ) ∈ S) : (⟨0, t⟩ : ℂ) ∈ closure S := by
  have hc : Continuous fun ε : ℝ => (⟨ε, t⟩ : ℂ) := by
    have e : (fun ε : ℝ => (⟨ε, t⟩ : ℂ)) = fun ε : ℝ => (ε : ℂ) + (t : ℂ) * Complex.I := by
      funext s; exact Complex.mk_eq_add_mul_I _ _
    rw [e]; fun_prop
  exact mem_closure_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) h

theorem turn_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem period_re : period.re = 0 := by simp [period]
theorem period_im : period.im = fullTurn := by simp [period]

theorem shift_im (z : ℂ) (k : ℤ) : (z + (k : ℂ) * period).im = z.im + k * fullTurn := by
  simp [Complex.mul_im, period_re, period_im]

theorem shift_re (z : ℂ) (k : ℤ) : (z + (k : ℂ) * period).re = z.re := by
  simp [Complex.mul_re, period_re, period_im]

theorem zero_of_small {k : ℤ} {x y : ℝ} (h : y = x + k * fullTurn) (h1 : y < x + fullTurn) (h2 : x < y + fullTurn) : k = 0 := by
  have hp := turn_pos
  have a1 : (k : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith
  have a2 : (-1 : ℝ) < k := by by_contra hc; push Not at hc; nlinarith
  have b1 : k < 1 := by exact_mod_cast a1
  have b2 : -1 < k := by exact_mod_cast a2
  omega

/-- **Two preimages of `p` in one period are impossible.** -/
theorem no_two {K : Set Sph} {p : Sph} {m : ℝ} {φ : ℂ → Sph} (hm : 0 < m) (cont : ContinuousOn φ (closedStrip m))
    (per : ∀ z, φ (z + period) = φ z)
    (deck : ∀ z ∈ openStrip m, ∀ w ∈ openStrip m, φ z = φ w → ∃ k : ℤ, w = z + (k : ℂ) * period)
    (hR : IsOpen (φ '' openStrip m)) (hKR : Disjoint K (φ '' openStrip m)) (hK : IsPreconnected (K \ {p}))
    (left : ∀ z : ℂ, z.re = 0 → φ z ∈ K) (light : IsTotallyDisconnected (closedStrip m ∩ φ ⁻¹' {p}))
    {a b : ℝ} (hab : a < b) (hb : b < a + fullTurn) (ea : φ ⟨0, a⟩ = p) (eb : φ ⟨0, b⟩ = p) : False := by
  have hd : 0 < b - a := sub_pos.2 hab
  have hpK : p ∈ K := ea ▸ left _ rfl
  have hoc : openStrip m ⊆ closedStrip m := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hoK : ∀ z ∈ openStrip m, φ z ∉ K := fun z hz h => disjoint_left.1 hKR h ⟨z, hz, rfl⟩
  set u : ℝ → Sph := fun s => φ (bend m a b s) with hu
  have u0 : u 0 = p := by rw [← ea]; exact congrArg φ (by apply Complex.ext <;> simp [bend])
  have u1 : u 1 = p := by rw [← eb]; exact congrArg φ (by apply Complex.ext <;> simp [bend])
  have hcases : ∀ s ∈ Icc (0 : ℝ) 1, u s = p ∨ s ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | h1
    · exact Or.inl u0
    rcases hs.2.eq_or_lt with rfl | h2
    · exact Or.inl u1
    exact Or.inr ⟨h1, h2⟩
  have huc : ContinuousOn u (Icc 0 1) := by
    refine cont.comp (bend_cont m a b).continuousOn fun s hs => ?_
    have h1 : 0 ≤ min s (1 - s) := le_min hs.1 (by linarith [hs.2])
    have h2 : min s (1 - s) ≤ 1 := (min_le_left _ _).trans hs.2
    exact ⟨mul_nonneg (half_pos hm).le h1, by show m / 2 * min s (1 - s) ≤ m; nlinarith⟩
  -- a point of the period on the curve is on the line
  have hline : ∀ z ∈ openStrip m, z.im ∈ Icc a (a + fullTurn) → ∀ s ∈ Ioo (0 : ℝ) 1, φ z = u s → bend m a b s = z := by
    intro z hz hzi s hs e
    obtain ⟨k, hk⟩ := deck z hz _ (bend_open hm hs) e
    have h1 : a + (b - a) * s = z.im + k * fullTurn := by rw [← shift_im, ← hk]; rfl
    have h2 : 0 < (b - a) * s := mul_pos hd hs.1
    have h3 : (b - a) * s < b - a := by nlinarith [hs.2]
    have h4 := zero_of_small h1 (by linarith [hzi.1]) (by linarith [hzi.2])
    rw [hk, h4]; simp
  have hui : InjOn u (Ico 0 1) := by
    intro s hs t ht e
    have key : ∀ x ∈ Ioo (0 : ℝ) 1, u x ≠ p := fun x hx h => hoK _ (bend_open hm hx) (by rw [show φ _ = p from h]; exact hpK)
    rcases hs.1.eq_or_lt with rfl | h1 <;> rcases ht.1.eq_or_lt with rfl | h2
    · rfl
    · exact absurd (e.symm.trans u0) (key t ⟨h2, ht.2⟩)
    · exact absurd (e.trans u0) (key s ⟨h1, hs.2⟩)
    · have h3 : 0 < (b - a) * s := mul_pos hd h1
      have h4 : (b - a) * s < b - a := by nlinarith [hs.2]
      have h5 := congrArg Complex.im (hline _ (bend_open hm ⟨h1, hs.2⟩)
        ⟨by show a ≤ a + (b - a) * s; linarith, by show a + (b - a) * s ≤ _; linarith⟩ t ⟨h2, ht.2⟩ e)
      have h6 : a + (b - a) * t = a + (b - a) * s := h5
      exact (mul_left_cancel₀ hd.ne' (add_left_cancel h6)).symm
  set J := u '' Icc 0 1 with hJ
  have hKJ : K \ {p} ⊆ Jᶜ := by
    rintro x ⟨hx, hxp⟩ ⟨s, hs, rfl⟩
    rcases hcases s hs with h | h
    · exact hxp h
    · exact hoK _ (bend_open hm h) hx
  -- points of the period off the line
  have hoff : ∀ z ∈ openStrip m, z.im ∈ Icc a (a + fullTurn) →
      z.re * (b - a) ≠ m / 2 * min (z.im - a) (b - z.im) → φ z ∉ J := by
    rintro z hz hzi hne ⟨s, hs, e⟩
    rcases hcases s hs with h | h
    · exact hoK z hz (by rw [← e, h]; exact hpK)
    · obtain rfl := hline z hz hzi s h e.symm
      refine hne ?_
      show m / 2 * min s (1 - s) * (b - a) = m / 2 * min (a + (b - a) * s - a) (b - (a + (b - a) * s))
      rw [show a + (b - a) * s - a = s * (b - a) by ring, show b - (a + (b - a) * s) = (1 - s) * (b - a) by ring,
        ← min_mul_of_nonneg _ _ hd.le, mul_assoc]
  have hlowS : low m a b ⊆ openStrip m ∩ {z | z.im ∈ Icc a (a + fullTurn)} := by
    rintro z ⟨h1, h2, h3⟩
    have h0 : 0 < z.re * (b - a) := mul_pos h1 hd
    have h4 : 0 < z.im - a := by by_contra hc; push Not at hc; nlinarith
    have h5 : 0 < b - z.im := by by_contra hc; push Not at hc; nlinarith
    exact ⟨⟨h1, by nlinarith⟩, by linarith, by linarith⟩
  have hhighS : high m a b ⊆ openStrip m ∩ {z | z.im ∈ Icc a (a + fullTurn)} := by
    rintro z (h | h) <;> exact h.1
  have hlowJ : φ '' low m a b ⊆ Jᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    refine hoff z (hlowS hz).1 (hlowS hz).2 (ne_of_lt ?_)
    rw [mul_min_of_nonneg _ _ (half_pos hm).le]; exact lt_min hz.2.1 hz.2.2
  have hhighJ : φ '' high m a b ⊆ Jᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    refine hoff z (hhighS hz).1 (hhighS hz).2 (ne_of_gt ?_)
    rw [mul_min_of_nonneg _ _ (half_pos hm).le]
    rcases hz with h | h
    · exact (min_le_left _ _).trans_lt h.2
    · exact (min_le_right _ _).trans_lt h.2
  have hlowC : IsPreconnected (φ '' low m a b) :=
    (low_conv m a b).isPreconnected.image _ (cont.mono fun z hz => hoc (hlowS hz).1)
  have hhighC : IsPreconnected (φ '' high m a b) :=
    (high_conn hm hab hb).image _ (cont.mono fun z hz => hoc (hhighS hz).1)
  -- the chart is not constant on an interval of the side
  have hseg : ∀ c d : ℝ, c < d → ∃ t ∈ Icc c d, φ ⟨0, t⟩ ≠ p := by
    intro c d hcd
    by_contra hno
    push Not at hno
    have hc : Continuous fun t : ℝ => (⟨0, t⟩ : ℂ) := by
      have e : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun t : ℝ => ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        funext s; exact Complex.mk_eq_add_mul_I _ _
      rw [e]; fun_prop
    have h1 := light _ (by rintro _ ⟨t, ht, rfl⟩; exact ⟨⟨le_rfl, hm.le⟩, hno t ht⟩)
      (isPreconnected_Icc.image _ hc.continuousOn : IsPreconnected ((fun t : ℝ => (⟨0, t⟩ : ℂ)) '' Icc c d))
      ⟨c, left_mem_Icc.2 hcd.le, rfl⟩ ⟨d, right_mem_Icc.2 hcd.le, rfl⟩
    exact hcd.ne (congrArg Complex.im h1)
  obtain ⟨t₁, ht₁, hp₁⟩ := hseg a b hab
  obtain ⟨t₂, ht₂, hp₂⟩ := hseg b (a + fullTurn) hb
  have ea' : φ ⟨0, a + fullTurn⟩ = p := by
    rw [← ea, ← per ⟨0, a⟩]; exact congrArg φ (by apply Complex.ext <;> simp [period_re, period_im])
  have ht₁' : t₁ ∈ Ioo a b := ⟨lt_of_le_of_ne ht₁.1 (by rintro rfl; exact hp₁ ea), lt_of_le_of_ne ht₁.2 (by rintro rfl; exact hp₁ eb)⟩
  have ht₂' : t₂ ∈ Ioo b (a + fullTurn) :=
    ⟨lt_of_le_of_ne ht₂.1 (by rintro rfl; exact hp₂ eb), lt_of_le_of_ne ht₂.2 (by rintro rfl; exact hp₂ ea')⟩
  have hside : ∀ t : ℝ, (⟨0, t⟩ : ℂ) ∈ closedStrip m := fun t => ⟨le_rfl, hm.le⟩
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < c := fun c hc => Ioo_mem_nhdsGT hc
  have cl₁ : φ ⟨0, t₁⟩ ∈ closure (φ '' low m a b) := by
    refine ((cont _ (hside t₁)).mono fun z hz => hoc (hlowS hz).1).mem_closure_image (side_closure ?_)
    have p1 : 0 < m / 2 * (t₁ - a) / (b - a) := div_pos (mul_pos (half_pos hm) (sub_pos.2 ht₁'.1)) hd
    have p2 : 0 < m / 2 * (b - t₁) / (b - a) := div_pos (mul_pos (half_pos hm) (sub_pos.2 ht₁'.2)) hd
    filter_upwards [hsmall _ p1, hsmall _ p2] with ε h1 h2
    exact ⟨h1.1, (lt_div_iff₀ hd).1 h1.2, (lt_div_iff₀ hd).1 h2.2⟩
  have cl₂ : φ ⟨0, t₂⟩ ∈ closure (φ '' high m a b) := by
    refine ((cont _ (hside t₂)).mono fun z hz => hoc (hhighS hz).1).mem_closure_image (side_closure ?_)
    filter_upwards [hsmall _ hm] with ε h1
    refine Or.inr ⟨⟨h1, by show a ≤ t₂; linarith [ht₂'.1], ht₂'.2.le⟩, ?_⟩
    show m / 2 * (b - t₂) < ε * (b - a)
    nlinarith [mul_pos h1.1 hd, mul_pos (half_pos hm) (sub_pos.2 ht₂'.1)]
  have k₁ : φ ⟨0, t₁⟩ ∈ K \ {p} := ⟨left _ rfl, hp₁⟩
  have k₂ : φ ⟨0, t₂⟩ ∈ K \ {p} := ⟨left _ rfl, hp₂⟩
  -- every point of the image off the curve comes from below or above the line
  have hall : ∀ z ∈ openStrip m, φ z ∉ J → φ z ∈ φ '' low m a b ∪ φ '' high m a b := by
    intro z hz hzJ
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico turn_pos z.im a
    set w := z + (k : ℂ) * period with hw
    have hwi : w.im ∈ Ico a (a + fullTurn) := by rw [hw, shift_im]; simpa [zsmul_eq_mul] using hk
    have hwo : w ∈ openStrip m := by show w.re ∈ Ioo 0 m; rw [hw, shift_re]; exact hz
    have hwz : φ w = φ z := (show Function.Periodic φ period from per).int_mul k z
    rw [← hwz] at hzJ ⊢
    rcases lt_trichotomy (w.re * (b - a)) (m / 2 * min (w.im - a) (b - w.im)) with h | h | h
    · rw [mul_min_of_nonneg _ _ (half_pos hm).le] at h
      exact Or.inl ⟨w, ⟨hwo.1, lt_min_iff.1 h⟩, rfl⟩
    · exfalso
      have h0 : 0 < min (w.im - a) (b - w.im) := by
        have := mul_pos hwo.1 hd
        by_contra hc; push Not at hc; nlinarith
      have h1 := lt_min_iff.1 h0
      refine hzJ ⟨(w.im - a) / (b - a), ⟨div_nonneg h1.1.le hd.le, (div_le_one hd).2 (by linarith)⟩, congrArg φ ?_⟩
      apply Complex.ext
      · show m / 2 * min ((w.im - a) / (b - a)) (1 - (w.im - a) / (b - a)) = w.re
        rw [show 1 - (w.im - a) / (b - a) = (b - w.im) / (b - a) by field_simp; ring, min_div_div_right hd.le,
          ← mul_div_assoc, ← h, mul_div_assoc, div_self hd.ne', mul_one]
      · show a + (b - a) * ((w.im - a) / (b - a)) = w.im
        field_simp; ring
    · rw [mul_min_of_nonneg _ _ (half_pos hm).le] at h
      rcases min_lt_iff.1 h with h | h
      · exact Or.inr ⟨w, Or.inl ⟨⟨hwo, hwi.1, hwi.2.le⟩, h⟩, rfl⟩
      · exact Or.inr ⟨w, Or.inr ⟨⟨hwo, hwi.1, hwi.2.le⟩, h⟩, rfl⟩
  -- the point of the loop in the middle
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have key : ∀ A B : Set Sph, IsOpen A → IsOpen B → Disjoint A B → Jᶜ = A ∪ B → J ⊆ closure B → K \ {p} ⊆ A → False := by
    intro A B hA hB hAB hJAB hJB hKA
    have pull : ∀ S : Set Sph, IsPreconnected S → S ⊆ Jᶜ → ∀ x ∈ K \ {p}, x ∈ closure S → S ⊆ A := by
      intro S hS hSJ x hx hxS
      obtain ⟨y, hyA, hyS⟩ := mem_closure_iff.1 hxS A hA (hKA hx)
      exact hS.subset_left_of_subset_union hA hB hAB (hJAB ▸ hSJ) ⟨y, hyS, hyA⟩
    have hl := pull _ hlowC hlowJ _ k₁ cl₁
    have hh := pull _ hhighC hhighJ _ k₂ cl₂
    obtain ⟨x, ⟨z, hz, rfl⟩, hxB⟩ := mem_closure_iff.1 (hJB ⟨1 / 2, ⟨hmid.1.le, hmid.2.le⟩, rfl⟩) _ hR
      ⟨_, bend_open hm hmid, rfl⟩
    have hxJ : φ z ∉ J := by
      have : φ z ∈ Jᶜ := hJAB ▸ Or.inr hxB
      exact this
    exact disjoint_left.1 hAB ((hall z hz hxJ).elim (fun h => hl h) fun h => hh h) hxB
  obtain ⟨A, B, hA, hB, hAB, hJAB, hJA, hJB⟩ := loop_jordan huc hui (u0.trans u1.symm) (hKJ k₁)
  rcases hK.subset_or_subset hA hB hAB (hJAB ▸ hKJ) with h | h
  · exact key A B hA hB hAB hJAB hJB h
  · exact key B A hB hA hAB.symm (by rw [hJAB, union_comm]) hJA h

end IGBlueprint.Lib.N77_4FinTip
