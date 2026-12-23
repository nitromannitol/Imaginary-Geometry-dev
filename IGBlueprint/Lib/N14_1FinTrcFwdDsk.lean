import IGBlueprint.Lib.N14_1FinTrcFwdBrg

/-!
# The half plane off a small half disk

`disk_cut`: a chart (`DCut`) of the half plane off the half disk of radius `2 ε` at the real point `q`, with `0` as the image of `∞`, for `3 ε ≤ |q|`: a Möbius map
after the chart of a large half disk (`crosscut_chart`). `scq q ε` is the coordinate in which the ball of radius `ε` at `q` is the unit ball. `sgl j q r`: the
word with one mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open IGBlueprint.Lib.N13_1Fin (Sem)
open QuantumZipper (H)

local notation "I" => unitInterval

/-- The word with one mark on the side `j`. -/
def sgl (j : Side) (q r : ℝ) : Word := match j with
  | .left => ⟨[(q, r)], []⟩
  | .right => ⟨[], [(q, r)]⟩

/-- The Möbius map which takes `0` to `0`, `∞` to `q` and `-q` to `∞`. -/
def mbq (q : ℝ) : SphereMap := N17_2Chart.aff (q ^ 2) q ∘ exchange ∘ N17_2Chart.aff 1 q

/-- The coordinate in which the ball of radius `ε` at `q` is the unit ball. -/
def scq (q ε : ℝ) : SphereMap := N17_2Chart.aff ε⁻¹ (-(q / ε))

variable {q ε : ℝ}

theorem mbq_cht (hq : q ≠ 0) : Cht (mbq q) :=
  (N7_3Fin.Emb.aff (by positivity) q).cht.comp (N9_3Fin.cht_exchange.comp (N7_3Fin.Emb.aff one_pos q).cht)

theorem scq_cht (hε : 0 < ε) : Cht (scq q ε) := (N7_3Fin.Emb.aff (inv_pos.2 hε) _).cht

theorem mbq_pole : mbq q pole = realPt q := by
  show N17_2Chart.aff (q ^ 2) q (exchange pole) = _
  rw [N17_2Ends.exchange_pole, N17_2Chart.aff_pt, mul_zero, zero_add]; rfl

theorem mbq_neg : mbq q (realPt (-q)) = pole := by
  show N17_2Chart.aff (q ^ 2) q (exchange (N17_2Chart.aff 1 q (pt ((-q : ℝ) : ℂ)))) = _
  rw [N17_2Chart.aff_pt, show ((1 : ℝ) : ℂ) * ((-q : ℝ) : ℂ) + q = 0 by push_cast; ring, N17_2Ends.exchange_pt_zero]; rfl

theorem mbq_pt {z : ℂ} (hz : z + q ≠ 0) : mbq q (pt z) = pt (q - q ^ 2 / (z + q)) := by
  show N17_2Chart.aff (q ^ 2) q (exchange (N17_2Chart.aff 1 q (pt z))) = _
  have h0 : ((1 : ℝ) : ℂ) * z + q ≠ 0 := by rwa [Complex.ofReal_one, one_mul]
  rw [N17_2Chart.aff_pt, N6_3.exchange_pt h0, N17_2Chart.aff_pt]
  refine congrArg pt ?_
  push_cast; rw [one_mul]; field_simp; ring

theorem mbq_real {y : ℝ} (h : y + q ≠ 0) : mbq q (realPt y) = realPt (q - q ^ 2 / (y + q)) := by
  rw [show realPt y = pt (y : ℂ) from rfl, mbq_pt (by rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.2 h)]
  show pt _ = pt _
  exact congrArg pt (by push_cast; rfl)

theorem mbq_zero (hq : q ≠ 0) : mbq q (pt 0) = pt 0 := by
  have h := mbq_real (q := q) (y := 0) (by rwa [zero_add])
  rw [show q - q ^ 2 / (0 + q) = 0 by rw [zero_add]; field_simp; ring] at h
  simpa [realPt] using h

theorem scq_mbq (hε : ε ≠ 0) {z : ℂ} (hz : z + q ≠ 0) : scq q ε (mbq q (pt z)) = pt (-(q ^ 2 / ε : ℝ) / (z + q)) := by
  rw [mbq_pt hz]
  show N17_2Chart.aff _ _ _ = _
  rw [N17_2Chart.aff_pt]
  refine congrArg pt ?_
  have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  push_cast; field_simp; ring

theorem scq_real (y : ℝ) : scq q ε (realPt y) = realPt ((y - q) / ε) := by
  show N17_2Chart.aff _ _ (pt y) = _
  rw [N17_2Chart.aff_pt]
  exact congrArg pt (by push_cast; ring)

theorem scq_pole : scq q ε pole = pole := rfl

/-- The half circle. -/
def cirk (q R t : ℝ) : ℂ := -q + R * Complex.exp ((π * t : ℝ) * Complex.I)

theorem cirk_im (q R t : ℝ) : (cirk q R t).im = R * Real.sin (π * t) := by
  unfold cirk; rw [Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; simp

theorem cirk_re (q R t : ℝ) : (cirk q R t).re = -q + R * Real.cos (π * t) := by
  unfold cirk; rw [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; simp

theorem cirk_norm {R : ℝ} (hR : 0 < R) (t : ℝ) : ‖cirk q R t + q‖ = R := by
  rw [show cirk q R t + q = R * Complex.exp ((π * t : ℝ) * Complex.I) by unfold cirk; ring, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]

theorem cirk_crs {R : ℝ} (hR : |q| < R) : Crs (cirk q R) (-q + R) (-q - R) := by
  have hR0 : 0 < R := (abs_nonneg q).trans_lt hR
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hR
  refine ⟨by unfold cirk; fun_prop, fun s hs t ht e => ?_, ?_, ?_, fun t ht => ?_, by nlinarith⟩
  · have h3 := congrArg Complex.re e
    rw [cirk_re, cirk_re] at h3
    have h4 : Real.cos (π * s) = Real.cos (π * t) := mul_left_cancel₀ hR0.ne' (add_left_cancel h3)
    have h5 := Real.injOn_cos (x₁ := π * s) (x₂ := π * t) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h4
    exact mul_left_cancel₀ hπ.ne' h5
  · refine Complex.ext ?_ ?_
    · rw [cirk_re]; simp
    · rw [cirk_im]; simp
  · refine Complex.ext ?_ ?_
    · rw [cirk_re]; simp; ring
    · rw [cirk_im]; simp
  · rw [cirk_im]
    exact mul_pos hR0 (Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ ht.1) (by nlinarith [ht.2]))

/-- **The chart of the half plane off a small half disk.** -/
structure DCut (q ε : ℝ) (e : SphereMap) (s : ℝ) : Prop where
  sgn : s = 1 ∨ s = -1
  cap : Cap e
  top : e pole = pt 0
  one : ∀ x : ℝ, |x| ≤ 1 → ∃ z : ℂ, ‖z‖ = 2 ∧ scq q ε (e (realPt x)) = pt z
  real : ∀ x : ℝ, 1 ≤ |x| → e (realPt x) = pole ∨ ∃ y : ℝ, e (realPt x) = realPt y ∧ 2 * ε ≤ |y - q|
  neg : ∀ x : ℝ, 1 ≤ x → ∀ y : ℝ, e (realPt (s * x)) = realPt y → |y - q| < 3 * ε → y < q
  pos : ∀ x : ℝ, 1 ≤ x → ∀ y : ℝ, e (realPt (-(s * x))) = realPt y → |y - q| < 3 * ε → q < y
  goal : ∃ z ∈ closure half, e z = pole
  out : ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ closure half ∧ pole ∈ K ∧ ∀ p ∈ closure half,
    (e p = pole ∨ ∃ z : ℂ, e p = pt z ∧ 3 * ε ≤ ‖z - q‖) ↔ p ∈ K

theorem disk_cut (hq : q ≠ 0) (hε : 0 < ε) (hεq : 3 * ε ≤ |q|) : ∃ e s, DCut q ε e s := by
  have hq2 : 0 < q ^ 2 := by positivity
  have hqa : |q| ^ 2 = q ^ 2 := sq_abs q
  have hqp : 0 < |q| := abs_pos.2 hq
  set R := q ^ 2 / (2 * ε) with hR
  have hR0 : 0 < R := by positivity
  have hqR : |q| < R := by rw [hR, lt_div_iff₀ (by positivity), ← hqa]; nlinarith
  obtain ⟨m, s, hs, hm, m0, mC, m1, m2, m3, m4⟩ := crosscut_chart (cirk_crs hqR)
  obtain ⟨b1, b2⟩ := abs_lt.1 hqR
  have hy₁ : -q + R ∈ Side.right.ray := by simp only [Side.ray, Side.sign, mem_ofPred_eq]; linarith
  have hy₀ : -q - R ∈ Side.left.ray := by simp only [Side.ray, Side.sign, mem_ofPred_eq]; linarith
  obtain ⟨w1, w2⟩ := cap_ray (i := .right) hm m0 hs m1 hy₁ hy₀ m4
  obtain ⟨v1, v2⟩ := cap_ray (i := .left) hm m0 (s := -s) (by rcases hs with h | h <;> simp [h]) m2 hy₀ hy₁
    (fun x hx => by rw [uIcc_comm]; exact m4 x hx)
  have hmq := mbq_cht hq
  -- the values of the Möbius map
  have key : ∀ z : ℂ, z + q ≠ 0 → ∀ w : ℂ, mbq q (pt z) = pt w → ‖w - q‖ * ‖z + q‖ = q ^ 2 := fun z hz w hw => by
    rw [mbq_pt hz] at hw
    have := OnePoint.coe_injective hw
    rw [← this, show (q : ℂ) - q ^ 2 / (z + q) - q = -(q ^ 2 / (z + q)) by ring, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, hqa,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  have keyr : ∀ x y : ℝ, x + q ≠ 0 → mbq q (realPt x) = realPt y → y = q - q ^ 2 / (x + q) := fun x y hx h => by
    have h1 : (x : ℂ) + q ≠ 0 := by rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.2 hx
    rw [show realPt x = pt (x : ℂ) from rfl, mbq_pt h1] at h
    have := OnePoint.coe_injective h
    have h2 : ((q - q ^ 2 / (x + q) : ℝ) : ℂ) = (y : ℂ) := by push_cast; exact this
    exact (by exact_mod_cast h2 : q - q ^ 2 / (x + q) = y).symm
  have sgnx : ∀ x : ℝ, 1 ≤ |x| → x = s * |x| ∨ x = -(s * |x|) := fun x _ => by
    rcases hs with rfl | rfl <;> rcases abs_choice x with h5 | h5 <;> rw [h5] <;> simp
  -- the two rays
  have r1 : ∀ x : ℝ, 1 ≤ x → ∃ y : ℝ, m (realPt (s * x)) = realPt y ∧ q < y + q ∧ y + q ≤ R := fun x hx => by
    obtain ⟨y, hy, hle, e⟩ := w1 x hx
    simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hle
    exact ⟨y, e, by linarith, by linarith⟩
  have r2 : ∀ x : ℝ, 1 ≤ x → ∃ y : ℝ, m (realPt (-(s * x))) = realPt y ∧ y + q < q ∧ -R ≤ y + q := fun x hx => by
    obtain ⟨y, hy, hle, e⟩ := v1 x hx
    simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hle
    exact ⟨y, by rw [← neg_mul]; exact e, by linarith, by linarith⟩
  have hRe : q ^ 2 = 2 * ε * R := by rw [hR]; field_simp
  have far : ∀ u : ℝ, u ≠ 0 → |u| < |q| → 3 * ε ≤ |q ^ 2 / u| := fun u hu h => by
    rw [abs_div, abs_of_pos hq2, le_div_iff₀ (abs_pos.2 hu), ← hqa]; nlinarith [abs_nonneg u]
  refine ⟨mbq q ∘ m, s, hs, ⟨hmq.comp hm.cht, fun x hx => hmq.up (hm.cut x hx), fun x hx => ?_, ?_⟩, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hlt => ?_,
    fun x hx y hy hlt => ?_, ?_, ?_⟩
  · obtain ⟨y, _, e⟩ := m4 x hx
    show mbq q (m (realPt x)) ∉ half
    rw [e]
    by_cases h : y + q = 0
    · rw [show y = -q by linarith, mbq_neg]; exact pole_not
    · rw [mbq_real h]; exact real_not _
  · show mbq q (m pole) ∉ half
    rw [m0, mbq_zero hq]; exact fun h => real_not 0 (by simpa [realPt] using h)
  · show mbq q (m pole) = _
    rw [m0, mbq_zero hq]
  · have h1 : m (realPt x) ∈ pt '' (cirk q R '' I) := mC ▸ ⟨realPt x, ⟨x, abs_le.1 hx, rfl⟩, rfl⟩
    obtain ⟨_, ⟨t, _, rfl⟩, e⟩ := h1
    have h2 := cirk_norm (q := q) hR0 t
    have h3 : cirk q R t + q ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact hR0.ne h2
    refine ⟨-(q ^ 2 / ε : ℝ) / (cirk q R t + q), ?_, ?_⟩
    · rw [norm_div, h2, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hRe]; field_simp
    · show scq q ε (mbq q (m (realPt x))) = _
      rw [← e, scq_mbq hε.ne' h3]
  · have h1 : ∃ y : ℝ, m (realPt x) = realPt y ∧ |y + q| ≤ R := by
      rcases sgnx x hx with h | h <;> rw [h]
      · obtain ⟨y, e, h1, h2⟩ := r1 |x| hx; exact ⟨y, e, abs_le.2 ⟨by linarith, h2⟩⟩
      · obtain ⟨y, e, h1, h2⟩ := r2 |x| hx; exact ⟨y, e, abs_le.2 ⟨h2, by linarith⟩⟩
    obtain ⟨y, e, h2⟩ := h1
    show mbq q (m (realPt x)) = pole ∨ ∃ y : ℝ, mbq q (m (realPt x)) = realPt y ∧ _
    rw [e]
    by_cases h : y + q = 0
    · left; rw [show y = -q by linarith, mbq_neg]
    · refine .inr ⟨q - q ^ 2 / (y + q), ?_, ?_⟩
      · exact mbq_real h
      · rw [show q - q ^ 2 / (y + q) - q = -(q ^ 2 / (y + q)) by ring, abs_neg, abs_div, abs_of_pos hq2, le_div_iff₀ (abs_pos.2 h), hRe]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · obtain ⟨u, e, h1, h2⟩ := r1 x hx
    have hy : mbq q (m (realPt (s * x))) = realPt y := hy
    rw [e] at hy
    have h : u + q ≠ 0 := fun h => by
      rw [show u = -q by linarith, mbq_neg] at hy; exact OnePoint.coe_ne_infty _ hy.symm
    have h3 := keyr u y h hy
    have h4 : 0 < u + q := by
      by_contra h5
      have h6 := far (u + q) h (by rw [abs_of_neg (by linarith [lt_of_le_of_ne (not_lt.1 h5) h]), abs_of_neg (by linarith [lt_of_le_of_ne (not_lt.1 h5) h])]; linarith)
      rw [h3, show q - q ^ 2 / (u + q) - q = -(q ^ 2 / (u + q)) by ring, abs_neg] at hlt
      linarith
    rw [h3]
    have := div_pos hq2 h4
    linarith
  · obtain ⟨u, e, h1, h2⟩ := r2 x hx
    have hy : mbq q (m (realPt (-(s * x)))) = realPt y := hy
    rw [e] at hy
    have h : u + q ≠ 0 := fun h => by
      rw [show u = -q by linarith, mbq_neg] at hy; exact OnePoint.coe_ne_infty _ hy.symm
    have h3 := keyr u y h hy
    have h4 : u + q < 0 := by
      by_contra h5
      have h5' := lt_of_le_of_ne (not_lt.1 h5) (Ne.symm h)
      have h6 := far (u + q) h (by rw [abs_of_pos h5', abs_of_pos (by linarith)]; linarith)
      rw [h3, show q - q ^ 2 / (u + q) - q = -(q ^ 2 / (u + q)) by ring, abs_neg] at hlt
      linarith
    rw [h3]
    have := div_neg_of_pos_of_neg hq2 h4
    linarith
  · have h1 : ∃ x : ℝ, m (realPt x) = realPt (-q) := by
      rcases hq.lt_or_gt with h | h
      · obtain ⟨x, _, e⟩ := w2 (-q) (by simp only [Side.ray, Side.sign, mem_ofPred_eq]; linarith)
          (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
        exact ⟨_, e⟩
      · obtain ⟨x, _, e⟩ := v2 (-q) (by simp only [Side.ray, Side.sign, mem_ofPred_eq]; linarith)
          (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
        exact ⟨_, e⟩
    obtain ⟨x, e⟩ := h1
    exact ⟨_, real_closed x, by show mbq q (m _) = _; rw [e, mbq_neg]⟩
  · set T : Set Sph := pt '' {z : ℂ | 0 ≤ z.im ∧ ‖z + q‖ ≤ 2 * R / 3} with hT
    have hTc : IsPreconnected T := by
      refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
      have e : {z : ℂ | 0 ≤ z.im ∧ ‖z + q‖ ≤ 2 * R / 3} = {z : ℂ | 0 ≤ z.im} ∩ closedBall (-(q : ℂ)) (2 * R / 3) := by
        ext z; rw [mem_inter_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add]; rfl
      rw [e]
      exact ((convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)).isPreconnected
    have h0T : pt 0 ∈ T := ⟨0, ⟨le_rfl, by
      rw [zero_add, Complex.norm_real, Real.norm_eq_abs]
      have : |q| * |q| = 2 * ε * R := by rw [← sq, hqa, hRe]
      nlinarith [abs_nonneg q]⟩, rfl⟩
    have hTs : T ⊆ m '' closure half := by
      refine hm.stay hTc ?_ ?_ h0T ⟨pole, N17_2Chart.pole_mem, m0⟩
      · rintro _ ⟨z, hz, rfl⟩; exact N6_1.pt_mem_closure_half' hz.1
      · rintro _ ⟨z, hz, rfl⟩ h1
        rw [mC] at h1
        obtain ⟨_, ⟨t, _, rfl⟩, e⟩ := h1
        have h3 := cirk_norm (q := q) hR0 t
        rw [OnePoint.coe_injective e] at h3
        linarith [hz.2]
    obtain ⟨g1, g2⟩ := Inv_spec hm.cht
    refine ⟨closure half ∩ m ⁻¹' T, ?_, inter_subset_left, ⟨N17_2Chart.pole_mem, by show m pole ∈ T; rw [m0]; exact h0T⟩, fun p hp => ?_⟩
    · have : closure half ∩ m ⁻¹' T = InverseOn m (closure half) '' T := by
        ext p; constructor
        · rintro ⟨h1, h2⟩
          exact ⟨m p, h2, hm.cht.inj (g2 _ (hTs h2)).1 h1 (g2 _ (hTs h2)).2⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨(g2 _ (hTs ht)).1, by show m _ ∈ T; rw [(g2 _ (hTs ht)).2]; exact ht⟩
      rw [this]
      exact hTc.image _ (g1.mono hTs)
    · have hmp := hm.cht.maps hp
      obtain ⟨z, hz⟩ : ∃ z : ℂ, m p = pt z := ⟨value (m p), (N17_2Chart.pt_value fun e => m3 ⟨p, hp, e⟩).symm⟩
      have hzi : 0 ≤ z.im := N6_3Fin.closure_half_coe (hz ▸ hmp)
      have hTz : p ∈ closure half ∩ m ⁻¹' T ↔ ‖z + q‖ ≤ 2 * R / 3 := by
        constructor
        · rintro ⟨_, h1⟩
          have h1 : m p ∈ T := h1
          rw [hz] at h1
          obtain ⟨w, hw, e⟩ := h1
          rw [← OnePoint.coe_injective e]; exact hw.2
        · intro h1
          exact ⟨hp, by show m p ∈ T; rw [hz]; exact ⟨z, ⟨hzi, h1⟩, rfl⟩⟩
      rw [hTz]
      show mbq q (m p) = pole ∨ (∃ w : ℂ, mbq q (m p) = pt w ∧ _) ↔ _
      rw [hz]
      by_cases h : z + q = 0
      · rw [show z = ((-q : ℝ) : ℂ) by push_cast; linear_combination h]
        refine ⟨fun _ => ?_, fun _ => .inl mbq_neg⟩
        rw [show ((-q : ℝ) : ℂ) + q = 0 by push_cast; ring, norm_zero]; positivity
      · have hn := norm_pos_iff.2 h
        constructor
        · rintro (h1 | ⟨w, hw, hw'⟩)
          · rw [mbq_pt h] at h1; exact absurd h1 (OnePoint.coe_ne_infty _)
          · have := key z h w hw
            rw [hRe] at this
            nlinarith
        · intro h1
          have h2 := key z h _ (mbq_pt h)
          refine .inr ⟨_, mbq_pt h, ?_⟩
          rw [hRe] at h2
          by_contra h3
          nlinarith [not_le.1 h3, norm_nonneg ((q : ℂ) - q ^ 2 / (z + q) - q)]

end IGBlueprint.Lib.N14_1FinTrcFwd
