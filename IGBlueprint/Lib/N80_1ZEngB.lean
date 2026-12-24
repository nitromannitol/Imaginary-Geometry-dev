import IGBlueprint.Lib.N80_1ZEngA

/-! Taken over from the other group (`80.1/Energy80, second part.lean`, commit 2e96c945), texts and names unchanged. -/

set_option autoImplicit false
noncomputable section

section PieceCore
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ENNReal NNReal ComplexConjugate

namespace IGBlueprint.PieceE

/-! ### The ring -/

def ann (b c : ℝ) : Set ℂ := {z | b < ‖z‖ ∧ ‖z‖ < c}

lemma isOpen_ann (b c : ℝ) : IsOpen (ann b c) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma ann_eq_image {b c : ℝ} (hb : 0 ≤ b) :
    ann b c = (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo b c ×ˢ univ) := by
  ext z
  constructor
  · intro hz
    refine ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, ?_⟩
    simp only [circleMap, zero_add]
    exact Complex.norm_mul_exp_arg_mul_I z
  · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
    have h0 : 0 < r := lt_of_le_of_lt hb hr.1
    simp only [ann, mem_setOf_eq, norm_circleMap_zero, abs_of_pos h0]
    exact hr

lemma preconnected_ann {b c : ℝ} (hb : 0 ≤ b) : IsPreconnected (ann b c) := by
  rw [ann_eq_image hb]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  unfold circleMap
  fun_prop

lemma preconnected_outside {t : ℝ} (ht : 0 ≤ t) : IsPreconnected {w : ℂ | t < ‖w‖} := by
  have : {w : ℂ | t < ‖w‖} = (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioi t ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, ?_⟩
      simp only [circleMap, zero_add]
      exact Complex.norm_mul_exp_arg_mul_I z
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have h0 : 0 < r := lt_of_le_of_lt ht hr
      simp only [mem_setOf_eq, norm_circleMap_zero, abs_of_pos h0]
      exact hr
  rw [this]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  unfold circleMap
  fun_prop

section Ring
variable {a : ℝ} {K : Set ℂ} {h : ℂ → ℂ} (ha : 0 < a) (ha1 : a < 1) (hK : IsCompact K)
  (hd : DifferentiableOn ℂ h (ann a 1)) (hb : BijOn h (ann a 1) (ball 0 1 \ K))

lemma sphere_sub {r : ℝ} (h1 : a < r) (h2 : r < 1) : sphere (0 : ℂ) r ⊆ ann a 1 := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  exact ⟨hz ▸ h1, hz ▸ h2⟩

/-- `2πi` times the winding number of the image of the circle of radius `r` about `w`. -/
noncomputable def wind (h : ℂ → ℂ) (w : ℂ) (r : ℝ) : ℂ := ∮ z in C(0, r), deriv h z / (h z - w)

include hd in
lemma deriv_cont : ContinuousOn (deriv h) (ann a 1) :=
  (hd.deriv (isOpen_ann _ _)).continuousOn

include hd in
lemma wind_int {w : ℂ} {s : Set ℂ} (hs : s ⊆ ann a 1) (hw : ∀ z ∈ s, h z ≠ w) :
    ContinuousOn (fun z => deriv h z / (h z - w)) s :=
  ((deriv_cont hd).mono hs).div ((hd.continuousOn.mono hs).sub continuousOn_const)
    fun z hz => sub_ne_zero.2 (hw z hz)

include hd in
lemma hasDerivAt_h {z : ℂ} (hz : z ∈ ann a 1) : HasDerivAt h (deriv h z) z :=
  ((hd z hz).differentiableAt ((isOpen_ann _ _).mem_nhds hz)).hasDerivAt

include ha hd in
lemma wind_locConst {r : ℝ} (h1 : a < r) (h2 : r < 1) {w0 : ℂ} (hw0 : w0 ∉ h '' sphere 0 r) :
    ∀ᶠ w in 𝓝 w0, wind h w r = wind h w0 r := by
  have hr : 0 ≤ r := (ha.trans h1).le
  have hsub := sphere_sub h1 h2
  have hcomp : IsCompact (h '' sphere 0 r) := (isCompact_sphere _ _).image_of_continuousOn (hd.continuousOn.mono hsub)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcomp.isClosed.isOpen_compl w0 hw0
  have hfar : ∀ z ∈ sphere (0 : ℂ) r, δ ≤ ‖h z - w0‖ := by
    intro z hz
    by_contra hcon
    exact hball (mem_ball_iff_norm.2 (not_le.1 hcon)) ⟨z, hz, rfl⟩
  filter_upwards [ball_mem_nhds w0 (half_pos hδ)] with w hw
  rw [mem_ball_iff_norm] at hw
  have hne0 : ∀ z ∈ sphere (0 : ℂ) r, h z - w0 ≠ 0 := fun z hz =>
    norm_pos_iff.1 (hδ.trans_le (hfar z hz))
  have hne : ∀ z ∈ sphere (0 : ℂ) r, h z - w ≠ 0 := by
    intro z hz h0
    have : h z = w := sub_eq_zero.1 h0
    have h3 := hfar z hz
    rw [this] at h3
    linarith
  have hd' : ∀ z ∈ sphere (0 : ℂ) r, HasDerivWithinAt
      (fun z => Complex.log (1 - (w - w0) / (h z - w0)))
      (deriv h z / (h z - w) - deriv h z / (h z - w0)) (sphere 0 r) z := by
    intro z hz
    have hq : HasDerivAt (fun z => 1 - (w - w0) / (h z - w0))
        (-((0 * (h z - w0) - (w - w0) * deriv h z) / (h z - w0) ^ 2)) z :=
      ((hasDerivAt_const z (w - w0)).div ((hasDerivAt_h hd (hsub hz)).sub_const w0) (hne0 z hz)).const_sub 1
    have hsl : 1 - (w - w0) / (h z - w0) ∈ slitPlane := by
      refine Or.inl ?_
      have h3 : ‖(w - w0) / (h z - w0)‖ < 1 := by
        rw [norm_div, div_lt_one (hδ.trans_le (hfar z hz))]
        linarith [hfar z hz]
      have h4 := (Complex.re_le_norm ((w - w0) / (h z - w0))).trans_lt h3
      rw [Complex.sub_re, Complex.one_re]
      linarith
    refine ((hq.clog hsl).congr_deriv ?_).hasDerivWithinAt
    have e1 : 1 - (w - w0) / (h z - w0) = (h z - w) / (h z - w0) := by
      rw [eq_div_iff (hne0 z hz), sub_mul, div_mul_cancel₀ _ (hne0 z hz)]
      ring
    have := hne0 z hz
    have := hne z hz
    rw [e1]
    field_simp
    ring
  have h0 := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr hd'
  have hi : ∀ v : ℂ, (∀ z ∈ sphere (0 : ℂ) r, h z - v ≠ 0) →
      CircleIntegrable (fun z => deriv h z / (h z - v)) 0 r := fun v hv =>
    (wind_int hd hsub fun z hz => sub_ne_zero.1 (hv z hz)).circleIntegrable hr
  rw [circleIntegral.integral_sub (hi w hne) (hi w0 hne0), sub_eq_zero] at h0
  exact h0

include ha hd hb in
lemma wind_two {r : ℝ} (h1 : a < r) (h2 : r < 1) : wind h 2 r = 0 := by
  have hr : 0 ≤ r := (ha.trans h1).le
  have hsub := sphere_sub h1 h2
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
    (f := fun z => Complex.log (1 - h z / 2)) hr fun z hz => ?_
  have hz1 : ‖h z‖ < 1 := mem_ball_zero_iff.1 (hb.mapsTo (hsub hz)).1
  have hsl : 1 - h z / 2 ∈ slitPlane := by
    refine Or.inl ?_
    have h3 := Complex.re_le_norm (h z)
    have h4 : (h z / 2).re = (h z).re / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    rw [Complex.sub_re, Complex.one_re, h4]
    linarith
  have hq : HasDerivAt (fun z => 1 - h z / 2) (-(deriv h z / 2)) z :=
    ((hasDerivAt_h hd (hsub hz)).div_const 2).const_sub 1
  refine ((hq.clog hsl).congr_deriv ?_).hasDerivWithinAt
  have h5 : h z - 2 ≠ 0 := by
    intro h6
    rw [sub_eq_zero] at h6
    rw [h6] at hz1
    norm_num at hz1
  have h7 : 2 - h z ≠ 0 := by
    intro h6
    exact h5 (by rw [← neg_sub, h6, neg_zero])
  have e : 1 - h z / 2 = (2 - h z) / 2 := by ring
  rw [e]
  field_simp
  ring

include ha hd hb in
lemma wind_jump {z : ℂ} (hz : z ∈ ann a 1) {r1 r2 : ℝ} (h1 : a < r1) (h2 : r1 < ‖z‖) (h3 : ‖z‖ < r2)
    (h4 : r2 < 1) : wind h (h z) r2 - wind h (h z) r1 = 2 * π * I := by
  have hr1 : 0 < r1 := ha.trans h1
  have h12 : r1 ≤ r2 := (h2.trans h3).le
  set q := dslope h z with hq
  have hzn : ann a 1 ∈ 𝓝 z := (isOpen_ann _ _).mem_nhds hz
  have hqd : DifferentiableOn ℂ q (ann a 1) := (Complex.differentiableOn_dslope hzn).2 hd
  have hq0 : ∀ v ∈ ann a 1, q v ≠ 0 := by
    intro v hv
    rcases eq_or_ne v z with rfl | hvz
    · rw [hq, dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_ann _ _) hd hb.injOn hv
    · rw [hq, dslope_of_ne _ hvz, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun e => hvz (hb.injOn hv hz e)) (sub_ne_zero.2 hvz)
  set G := fun v => deriv q v / q v with hG
  have hGd : DifferentiableOn ℂ G (ann a 1) := (hqd.deriv (isOpen_ann _ _)).div hqd hq0
  have hcl : closedBall (0 : ℂ) r2 \ ball 0 r1 ⊆ ann a 1 := by
    rintro v ⟨hv2, hv1⟩
    rw [mem_closedBall_zero_iff] at hv2
    rw [mem_ball_zero_iff, not_lt] at hv1
    exact ⟨h1.trans_le hv1, hv2.trans_lt h4⟩
  have hGeq : (∮ v in C(0, r2), G v) = ∮ v in C(0, r1), G v := by
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr1 h12 countable_empty
      (hGd.continuousOn.mono hcl) fun v hv => ?_
    exact (hGd v (hcl ⟨ball_subset_closedBall hv.1.1, fun hc => hv.1.2 (ball_subset_closedBall hc)⟩)).differentiableAt
      ((isOpen_ann _ _).mem_nhds (hcl ⟨ball_subset_closedBall hv.1.1,
        fun hc => hv.1.2 (ball_subset_closedBall hc)⟩))
  have hsplit : ∀ r, a < r → r < 1 → r ≠ ‖z‖ →
      wind h (h z) r = (∮ v in C(0, r), (v - z)⁻¹) + ∮ v in C(0, r), G v := by
    intro r hra hr1' hrz
    have hr : 0 ≤ r := (ha.trans hra).le
    have hsub := sphere_sub hra hr1'
    have hvz : ∀ v ∈ sphere (0 : ℂ) r, v ≠ z := by
      intro v hv e
      rw [mem_sphere_zero_iff_norm, e] at hv
      exact hrz hv.symm
    have i1 : CircleIntegrable (fun v => (v - z)⁻¹) 0 r :=
      ContinuousOn.circleIntegrable hr (ContinuousOn.inv₀ (by fun_prop) fun v hv => sub_ne_zero.2 (hvz v hv))
    have i2 : CircleIntegrable G 0 r := (hGd.continuousOn.mono hsub).circleIntegrable hr
    rw [wind, ← circleIntegral.integral_add i1 i2]
    refine circleIntegral.integral_congr hr fun v hv => ?_
    have hva := hsub hv
    have hv0 : v - z ≠ 0 := sub_ne_zero.2 (hvz v hv)
    have e1 : h v - h z = (v - z) * q v := by
      rw [hq]
      exact (sub_smul_dslope h z v).symm
    have e2 : deriv h v = q v + (v - z) * deriv q v := by
      have d1 : HasDerivAt q (deriv q v) v :=
        ((hqd v hva).differentiableAt ((isOpen_ann _ _).mem_nhds hva)).hasDerivAt
      have d2 : HasDerivAt (fun x => (x - z) * q x) (1 * q v + (v - z) * deriv q v) v :=
        ((hasDerivAt_id v).sub_const z).mul d1
      have d3 : HasDerivAt (fun x => h x - h z) (deriv h v) v := (hasDerivAt_h hd hva).sub_const _
      have d4 : (fun x => h x - h z) = fun x => (x - z) * q x := by
        funext x
        rw [hq]
        exact (sub_smul_dslope h z x).symm
      rw [d4] at d3
      rw [d3.unique d2, one_mul]
    have := hq0 v hva
    simp only [hG]
    rw [e1, e2]
    field_simp
  have c2 : (∮ v in C(0, r2), (v - z)⁻¹) = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 h3)
  have c1 : (∮ v in C(0, r1), (v - z)⁻¹) = 0 := by
    have hne : ∀ v ∈ closedBall (0 : ℂ) r1, v - z ≠ 0 := by
      intro v hv e
      rw [sub_eq_zero] at e
      rw [mem_closedBall_zero_iff, e] at hv
      exact absurd hv (not_le.2 h2)
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr1.le countable_empty
      (ContinuousOn.inv₀ (by fun_prop) hne) fun v hv => ?_
    exact DifferentiableAt.inv (by fun_prop) (hne v (ball_subset_closedBall hv.1))
  rw [hsplit r2 (h1.trans_le h12) h4 h3.ne', hsplit r1 h1 (h2.trans (h3.trans h4)) h2.ne, c1, c2, hGeq]
  ring

variable (hout : ∀ t < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t < ‖h z‖)

include hd hb in
lemma open_image {s : Set ℂ} (ha0 : 0 ≤ a) (hs : s ⊆ ann a 1) (ho : IsOpen s) : IsOpen (h '' s) := by
  rcases (hd.analyticOnNhd (isOpen_ann _ _)).is_constant_or_isOpen (preconnected_ann ha0) with ⟨c, hc⟩ | hop
  · rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    exfalso
    obtain ⟨w, hw, hwz⟩ : ∃ w ∈ s, w ≠ z := by
      obtain ⟨ε, hε, hb'⟩ := Metric.isOpen_iff.1 ho z hz
      refine ⟨z + (ε / 2 : ℝ), hb' ?_, fun e => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [add_eq_left, Complex.ofReal_eq_zero] at e
        linarith
    exact hwz (hb.injOn (hs hw) (hs hz) ((hc _ (hs hw)).trans (hc _ (hs hz)).symm))
  · exact hop s hs ho

include ha ha1 hd hb hout in
lemma wind_outer {r : ℝ} (h1 : a < r) (h2 : r < 1) {z : ℂ} (hz : z ∈ ann a 1) (hzr : r < ‖z‖) :
    wind h (h z) r = 0 := by
  have hr0 : 0 < r := ha.trans h1
  have hsub := sphere_sub h1 h2
  have hne : (sphere (0 : ℂ) r).Nonempty := NormedSpace.sphere_nonempty.2 hr0.le
  obtain ⟨v0, hv0, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hne
    ((hd.continuousOn.mono hsub).norm)
  set t := ‖h v0‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t < 1 := mem_ball_zero_iff.1 (hb.mapsTo (hsub hv0)).1
  have hosub : ann r 1 ⊆ ann a 1 := fun v hv => ⟨h1.trans hv.1, hv.2⟩
  set O := h '' ann r 1 ∪ {w : ℂ | t < ‖w‖} with hO
  have hOo : IsOpen O :=
    (open_image hd hb ha.le hosub (isOpen_ann _ _)).union (isOpen_lt continuous_const continuous_norm)
  have hOp : IsPreconnected O := by
    obtain ⟨ρ, hρ, hρt⟩ := hout t ht1
    obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt h2 (max_lt hρ h2))
    have hs0 : 0 < s := hr0.trans (lt_of_le_of_lt (le_max_left _ _) hs1)
    have hsmem : (s : ℂ) ∈ ann r 1 := by
      simp only [ann, mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hs1, hs2⟩
    have hsρ : ρ < ‖(s : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hs1
    refine IsPreconnected.union (h s) ⟨s, hsmem, rfl⟩ (hρt s (hosub hsmem) hsρ) ?_ (preconnected_outside ht0)
    exact (preconnected_ann hr0.le).image _ (hd.continuousOn.mono hosub)
  have hOΓ : ∀ w ∈ O, w ∉ h '' sphere 0 r := by
    rintro w (⟨v, hv, rfl⟩ | hw) ⟨u, hu, e⟩
    · have := hb.injOn (hsub hu) (hosub hv) e
      rw [mem_sphere_zero_iff_norm, this] at hu
      exact absurd hv.1 (by rw [hu]; exact lt_irrefl _)
    · have h3 : ‖h u‖ ≤ t := hmax hu
      rw [e] at h3
      exact absurd hw (not_lt.2 h3)
  have hder : ∀ w ∈ O, HasDerivAt (fun w => wind h w r) 0 w := fun w hw =>
    (hasDerivAt_const w (wind h w r)).congr_of_eventuallyEq (wind_locConst ha hd h1 h2 (hOΓ w hw))
  have h2O : (2 : ℂ) ∈ O := by
    refine Or.inr ?_
    show t < ‖(2 : ℂ)‖
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hzO : h z ∈ O := Or.inl ⟨z, ⟨hzr, hz.2⟩, rfl⟩
  have := hOo.is_const_of_deriv_eq_zero hOp
    (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hder w hw).deriv)
    hzO h2O
  rw [this]
  exact wind_two ha hd hb h1 h2

include ha ha1 hd hb hout in
lemma wind_inner {r : ℝ} (h1 : a < r) (h2 : r < 1) {z : ℂ} (hz : z ∈ ann a 1) (hzr : ‖z‖ < r) :
    wind h (h z) r = 2 * π * I := by
  obtain ⟨r1, hr1a, hr1z⟩ := exists_between hz.1
  have h3 := wind_jump ha hd hb hz hr1a hr1z hzr h2
  rw [wind_outer ha ha1 hd hb hout hr1a (hr1z.trans hz.2) hz hr1z, sub_zero] at h3
  exact h3

variable (hin : ∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (h z) K < ε)
  (hKne : K.Nonempty) (hKc : IsPreconnected K) (hKD : K ⊆ ball 0 1)

include ha ha1 hK hd hb hout hin hKne hKc in
lemma wind_hull {r : ℝ} (h1 : a < r) (h2 : r < 1) {k : ℂ} (hk : k ∈ K) :
    wind h k r = 2 * π * I := by
  have hr0 : 0 < r := ha.trans h1
  have hsub := sphere_sub h1 h2
  have hΓ : IsCompact (h '' sphere 0 r) := (isCompact_sphere _ _).image_of_continuousOn (hd.continuousOn.mono hsub)
  have hKΓ : K ⊆ (h '' sphere 0 r)ᶜ := by
    rintro x hx ⟨v, hv, e⟩
    exact (hb.mapsTo (hsub hv)).2 (e ▸ hx)
  have hisub : ann a r ⊆ ann a 1 := fun v hv => ⟨hv.1, hv.2.trans h2⟩
  have hiΓ : h '' ann a r ⊆ (h '' sphere 0 r)ᶜ := by
    rintro x ⟨v, hv, rfl⟩ ⟨u, hu, e⟩
    have := hb.injOn (hsub hu) (hisub hv) e
    rw [mem_sphere_zero_iff_norm, this] at hu
    exact absurd hv.2 (by rw [hu]; exact lt_irrefl _)
  -- a point of `K` that the inner ring accumulates at
  have hseq : ∀ n : ℕ, ∃ v ∈ ann a r, infDist (h v) K < 1 / (n + 1) := by
    intro n
    obtain ⟨ρ, hρ, hρd⟩ := hin (1 / (n + 1)) Nat.one_div_pos_of_nat
    obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min hρ (lt_min h1 ha1))
    have hs0 : 0 < s := ha.trans hs1
    have hn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have hsr : s < r := hs2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hmem : (s : ℂ) ∈ ann a r := by
      simp only [ann, mem_setOf_eq, hn]; exact ⟨hs1, hsr⟩
    exact ⟨s, hmem, hρd s (hisub hmem) (by rw [hn]; exact hs2.trans_le (min_le_left _ _))⟩
  choose v hv hvd using hseq
  obtain ⟨x, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n => h (v n))
    fun n => ball_subset_closedBall (hb.mapsTo (hisub (hv n))).1
  have hxK : x ∈ K := by
    have h3 : Tendsto (fun n => infDist (h (v (φ n))) K) atTop (𝓝 (infDist x K)) :=
      ((continuous_infDist_pt K).tendsto x).comp hlim
    have h4 : Tendsto (fun n => infDist (h (v (φ n))) K) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => infDist_nonneg) (fun n => (hvd (φ n)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
    exact (hK.isClosed.mem_iff_infDist_zero hKne).2 (tendsto_nhds_unique h3 h4)
  have hxcl : x ∈ closure (h '' ann a r) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨_, hv (φ n), rfl⟩)
  have hins : IsPreconnected (insert x (h '' ann a r)) :=
    ((preconnected_ann ha.le).image _ (hd.continuousOn.mono hisub)).subset_closure (subset_insert _ _)
      (insert_subset hxcl subset_closure)
  have hU : IsPreconnected (K ∪ insert x (h '' ann a r)) :=
    hKc.union x hxK (mem_insert _ _) hins
  have hUΓ : K ∪ insert x (h '' ann a r) ⊆ (h '' sphere 0 r)ᶜ :=
    union_subset hKΓ (insert_subset (hKΓ hxK) hiΓ)
  set C := connectedComponentIn (h '' sphere 0 r)ᶜ k with hC
  have hCo : IsOpen C := hΓ.isClosed.isOpen_compl.connectedComponentIn
  have hUC : K ∪ insert x (h '' ann a r) ⊆ C := hU.subset_connectedComponentIn (Or.inl hk) hUΓ
  have hder : ∀ w ∈ C, HasDerivAt (fun w => wind h w r) 0 w := fun w hw =>
    (hasDerivAt_const w (wind h w r)).congr_of_eventuallyEq
      (wind_locConst ha hd h1 h2 (connectedComponentIn_subset _ _ hw))
  have h5 := hCo.is_const_of_deriv_eq_zero isPreconnected_connectedComponentIn
    (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hder w hw).deriv)
    (hUC (Or.inl hk)) (hUC (Or.inr (mem_insert_of_mem _ ⟨v 0, hv 0, rfl⟩)))
  rw [h5]
  exact wind_inner ha ha1 hd hb hout h1 h2 (hisub (hv 0)) (hv 0).2

include ha hd in
lemma circle_cont {r : ℝ} (h1 : a < r) (h2 : r < 1) : Continuous (fun θ => h (circleMap 0 r θ)) :=
  hd.continuousOn.comp_continuous (continuous_circleMap _ _) fun θ =>
    sphere_sub h1 h2 (circleMap_mem_sphere _ (ha.trans h1).le _)

/-- Derivative of the logarithm of the modulus of a complex curve. -/
lemma hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun y => Real.log ‖f y‖) (f' / f x).re x := by
  have h1 := (hf.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).div_const 2
  have e : (fun y => Real.log (‖f y‖ ^ 2) / 2) = fun y => Real.log ‖f y‖ := by
    funext y
    rw [Real.log_pow]
    push_cast
    ring
  rw [e] at h1
  refine h1.congr_deriv ?_
  rw [Complex.inner, Complex.div_re, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

include ha hd hb hout in
/-- The mean of the kernel over the image circles is `-log r`. -/
lemma mean_eq {w : ℂ} (hw : ‖w‖ < 1) {r0 : ℝ} (hr0 : a ≤ r0)
    (hwind : ∀ r, r0 < r → r < 1 → wind h w r = 2 * π * I)
    (hmiss : ∀ r, r0 < r → r < 1 → w ∉ h '' sphere 0 r) {r : ℝ} (h1 : r0 < r) (h2 : r < 1) :
    ∫ θ in (0 : ℝ)..2 * π, gk w (h (circleMap 0 r θ)) = 2 * π * (-Real.log r) := by
  set F := fun r : ℝ => (∫ θ in (0 : ℝ)..2 * π, gk w (h (circleMap 0 r θ))) + 2 * π * Real.log r with hF
  have hmem : ∀ s, a < s → s < 1 → ∀ θ, circleMap 0 s θ ∈ sphere (0 : ℂ) s := fun s hs _ θ =>
    circleMap_mem_sphere _ (ha.trans hs).le _
  have hin1 : ∀ s, a < s → s < 1 → ∀ θ, ‖h (circleMap 0 s θ)‖ < 1 := fun s hs hs1 θ =>
    mem_ball_zero_iff.1 (hb.mapsTo (sphere_sub hs hs1 (hmem s hs hs1 θ))).1
  have hne : ∀ s, r0 < s → s < 1 → ∀ θ, h (circleMap 0 s θ) ≠ w := fun s hs hs1 θ e =>
    hmiss s hs hs1 ⟨_, hmem s (hr0.trans_lt hs) hs1 θ, e⟩
  have hn1 : ∀ x : ℂ, ‖x‖ < 1 → 1 - conj w * x ≠ 0 := by
    intro x hx e
    have := one_sub_pos hx hw
    rw [mul_comm] at e
    rw [e, norm_zero] at this
    exact lt_irrefl _ this
  have hgk : ∀ x : ℂ, ‖x‖ < 1 → x ≠ w → gk w x = Real.log ‖1 - conj w * x‖ - Real.log ‖x - w‖ := by
    intro x hx hxw
    rw [gk_eq_sub hw hx hxw.symm, norm_one_sub_comm w x, mul_comm x, norm_sub_rev w x]
  have hderiv : ∀ s ∈ Ioo r0 1, HasDerivAt F 0 s := by
    intro s hs
    have hsa : a < s := hr0.trans_lt hs.1
    have hs0 : 0 < s := ha.trans hsa
    obtain ⟨s1, hs1a, hs1b⟩ := exists_between hs.1
    obtain ⟨s2, hs2a, hs2b⟩ := exists_between hs.2
    have hs1r : a < s1 := hr0.trans_lt hs1a
    have hIcc : ∀ x ∈ Icc s1 s2, r0 < x ∧ x < 1 := fun x hx =>
      ⟨hs1a.trans_le hx.1, hx.2.trans_lt hs2b⟩
    set A := fun (x θ : ℝ) => -(conj w * (deriv h (circleMap 0 x θ) * circleMap 0 1 θ))
      / (1 - conj w * h (circleMap 0 x θ)) with hA
    set B := fun (x θ : ℝ) => (deriv h (circleMap 0 x θ) * circleMap 0 1 θ)
      / (h (circleMap 0 x θ) - w) with hB
    have hcirc : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
      unfold circleMap; fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) (ann a 1) := by
      rintro p ⟨hp, -⟩
      have h3 := hIcc p.1 hp
      exact sphere_sub (hr0.trans_lt h3.1) h3.2 (hmem _ (hr0.trans_lt h3.1) h3.2 _)
    have c1 : ContinuousOn (fun p : ℝ × ℝ => h (circleMap 0 p.1 p.2)) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      hd.continuousOn.comp hcirc.continuousOn hmaps
    have c2 : ContinuousOn (fun p : ℝ × ℝ => deriv h (circleMap 0 p.1 p.2)) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      (deriv_cont hd).comp hcirc.continuousOn hmaps
    have c3 : ContinuousOn (fun p : ℝ × ℝ => circleMap 0 1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      ((continuous_circleMap _ _).comp continuous_snd).continuousOn
    have cA : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      ((continuousOn_const.mul (c2.mul c3)).neg).div (continuousOn_const.sub (continuousOn_const.mul c1))
        fun p hp => hn1 _ (hin1 _ (hr0.trans_lt (hIcc p.1 hp.1).1) (hIcc p.1 hp.1).2 _)
    have cB : ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      (c2.mul c3).div (c1.sub continuousOn_const)
        fun p hp => sub_ne_zero.2 (hne _ (hIcc p.1 hp.1).1 (hIcc p.1 hp.1).2 _)
    have cD : ContinuousOn (fun p : ℝ × ℝ => (A p.1 p.2 - B p.1 p.2).re) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) :=
      Complex.continuous_re.comp_continuousOn (cA.sub cB)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn cD
    have hsl : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) →
        ∀ x ∈ Icc s1 s2, ContinuousOn (f x) (uIcc 0 (2 * π)) := fun hf x hx =>
      hf.comp (f := fun θ => (x, θ)) (by fun_prop) fun θ hθ => ⟨hx, hθ⟩
    have cG : ContinuousOn (fun p : ℝ × ℝ => gk w (h (circleMap 0 p.1 p.2))) (Icc s1 s2 ×ˢ uIcc 0 (2 * π)) := by
      intro p hp
      have h3 := hIcc p.1 hp.1
      have h4 : ContinuousAt (fun q : ℂ × ℂ => gk q.1 q.2) (w, h (circleMap 0 p.1 p.2)) :=
        gk_contAt hw (hin1 _ (hr0.trans_lt h3.1) h3.2 _) (Ne.symm (hne _ h3.1 h3.2 _))
      exact h4.comp_continuousWithinAt (f := fun p : ℝ × ℝ => (w, h (circleMap 0 p.1 p.2)))
        (continuousWithinAt_const.prodMk (c1 p hp))
    have hsIcc : s ∈ Icc s1 s2 := ⟨hs1b.le, hs2a.le⟩
    have hnbhd : Ioo s1 s2 ∈ 𝓝 s := Ioo_mem_nhds hs1b hs2a
    have hD1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x θ => gk w (h (circleMap 0 x θ))) (F' := fun x θ => (A x θ - B x θ).re)
      (bound := fun _ => C) (μ := volume) (a := 0) (b := 2 * π) hnbhd
      (by
        filter_upwards [hnbhd] with x hx
        exact ((hsl (f := fun x θ => gk w (h (circleMap 0 x θ))) cG x (Ioo_subset_Icc_self hx)).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
      ((hsl (f := fun x θ => gk w (h (circleMap 0 x θ))) cG s hsIcc).intervalIntegrable)
      (((hsl (f := fun x θ => (A x θ - B x θ).re) cD s hsIcc).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun θ hθ x hx => hC (x, θ) ⟨Ioo_subset_Icc_self hx, uIoc_subset_uIcc hθ⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ x hx => by
        have h3 := hIcc x (Ioo_subset_Icc_self hx)
        have hxa : a < x := hr0.trans_lt h3.1
        have hc : HasDerivAt (fun x : ℝ => circleMap 0 x θ) (circleMap 0 1 θ) x := by
          have : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.exp (θ * I)) (Complex.exp (θ * I)) x := by
            simpa using (hasDerivAt_id x).ofReal_comp.mul_const (Complex.exp (θ * I))
          simpa [circleMap] using this
        have hz := sphere_sub hxa h3.2 (hmem _ hxa h3.2 θ)
        have hf : HasDerivAt (fun x : ℝ => h (circleMap 0 x θ))
            (deriv h (circleMap 0 x θ) * circleMap 0 1 θ) x :=
          HasDerivAt.comp x (hasDerivAt_h hd hz) hc
        have hx1 := hin1 x hxa h3.2 θ
        have l1 : HasDerivAt (fun x : ℝ => Real.log ‖1 - conj w * h (circleMap 0 x θ)‖) (A x θ).re x := by
          have := ((hf.const_mul (conj w)).const_sub 1)
          exact hasDerivAt_log_norm this (hn1 _ hx1)
        have l2 : HasDerivAt (fun x : ℝ => Real.log ‖h (circleMap 0 x θ) - w‖) (B x θ).re x :=
          hasDerivAt_log_norm (hf.sub_const w) (sub_ne_zero.2 (hne _ h3.1 h3.2 _))
        rw [Complex.sub_re]
        refine (l1.sub l2).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have h5 := hIcc y (Ioo_subset_Icc_self hy)
        exact hgk _ (hin1 y (hr0.trans_lt h5.1) h5.2 θ) (hne _ h5.1 h5.2 θ))).2
    have hD2 : HasDerivAt (fun x => 2 * π * Real.log x) (2 * π * s⁻¹) s :=
      (Real.hasDerivAt_log hs0.ne').const_mul _
    refine (hD1.add hD2).congr_deriv ?_
    have iA : IntervalIntegrable (A s) volume 0 (2 * π) :=
      (cA.comp (f := fun θ => (s, θ)) (by fun_prop) fun θ hθ => ⟨hsIcc, hθ⟩).intervalIntegrable
    have iB : IntervalIntegrable (B s) volume 0 (2 * π) :=
      (cB.comp (f := fun θ => (s, θ)) (by fun_prop) fun θ hθ => ⟨hsIcc, hθ⟩).intervalIntegrable
    have hre : ∫ θ in (0 : ℝ)..2 * π, (A s θ - B s θ).re
        = ((∫ θ in (0 : ℝ)..2 * π, A s θ) - ∫ θ in (0 : ℝ)..2 * π, B s θ).re := by
      rw [← intervalIntegral.integral_sub iA iB]
      exact Complex.reCLM.intervalIntegral_comp_comm (iA.sub iB)
    have hcirc' : ∀ f : ℂ → ℂ, (∮ z in C(0, s), f z)
        = (s * I) * ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 s θ) * circleMap 0 1 θ := by
      intro f
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [deriv_circleMap, smul_eq_mul]
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
      ring
    have hsI : (s : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hs0.ne') Complex.I_ne_zero
    have IA : ∫ θ in (0 : ℝ)..2 * π, A s θ = 0 := by
      have h0 : (∮ z in C(0, s), -(conj w * deriv h z) / (1 - conj w * h z)) = 0 := by
        refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
          (f := fun z => Complex.log (1 - conj w * h z)) hs0.le fun z hz => ?_
        have hza := sphere_sub hsa hs.2 hz
        have hx1 : ‖h z‖ < 1 := mem_ball_zero_iff.1 (hb.mapsTo hza).1
        have hsl' : 1 - conj w * h z ∈ slitPlane := by
          refine Or.inl ?_
          have h3 : ‖conj w * h z‖ < 1 := by
            rw [norm_mul, Complex.norm_conj]
            exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hw hx1.le
          have h4 := (Complex.re_le_norm (conj w * h z)).trans_lt h3
          rw [Complex.sub_re, Complex.one_re]
          linarith
        have hq : HasDerivAt (fun z => 1 - conj w * h z) (-(conj w * deriv h z)) z :=
          ((hasDerivAt_h hd hza).const_mul (conj w)).const_sub 1
        exact (hq.clog hsl').hasDerivWithinAt
      rw [hcirc'] at h0
      have h1' := (mul_eq_zero.1 h0).resolve_left hsI
      rw [← h1']
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hA]
      ring
    have IB : ∫ θ in (0 : ℝ)..2 * π, B s θ = 2 * π * s⁻¹ := by
      have h0 := hwind s hs.1 hs.2
      rw [wind, hcirc'] at h0
      have h3 : (∫ θ in (0 : ℝ)..2 * π, deriv h (circleMap 0 s θ) / (h (circleMap 0 s θ) - w) * circleMap 0 1 θ)
          = ∫ θ in (0 : ℝ)..2 * π, B s θ := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [hB]
        ring
      rw [h3] at h0
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      refine mul_left_cancel₀ hsI (h0.trans ?_)
      push_cast
      field_simp
    rw [hre, IA, IB, zero_sub, Complex.neg_re,
      show (2 * (π : ℂ) * ((s⁻¹ : ℝ) : ℂ)) = ((2 * π * s⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    ring
  have hconst : ∀ x ∈ Ioo r0 1, F x = F r := fun x hx =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hderiv y hy).deriv)
      hx ⟨h1, h2⟩
  have hF0 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have l1 : Tendsto (fun x : ℝ => 2 * π * Real.log x) (𝓝[<] 1) (𝓝 0) := by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.const_mul (2 * π))
      rw [Real.log_one, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun x => ∫ θ in (0 : ℝ)..2 * π, gk w (h (circleMap 0 x θ))) (𝓝[<] 1) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set d := (1 - ‖w‖) / 2 with hd'
      have hd0 : 0 < d := by rw [hd']; linarith
      set c := ε / (4 * π) with hc
      have hc0 : 0 < c := by positivity
      have e1 : ∀ᶠ t : ℝ in 𝓝 1, (1 - t ^ 2) / (2 * d ^ 2) < c ∧ ‖w‖ + d < t := by
        have c4 : Continuous (fun t : ℝ => (1 - t ^ 2) / (2 * d ^ 2)) := by fun_prop
        exact (c4.continuousAt.eventually (gt_mem_nhds (by simpa using hc0))).and
          (lt_mem_nhds (by linarith [show ‖w‖ + d = (1 + ‖w‖) / 2 by rw [hd']; ring]))
      obtain ⟨t0, ht0, ht⟩ := Metric.eventually_nhds_iff.1 e1
      set t := max (1 - t0 / 2) 0 with htdef
      have ht1 : t < 1 := max_lt (by linarith) one_pos
      obtain ⟨ρ, hρ, hρt⟩ := hout t ht1
      have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (max ρ (max r0 0)) 1 := by
        have : max ρ (max r0 0) < 1 := max_lt hρ (max_lt (h1.trans h2) one_pos)
        exact Ioo_mem_nhdsLT this
      filter_upwards [hev] with x hx
      have hx0 : r0 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx.1
      have hxp : 0 < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx.1
      have hxa : a < x := hr0.trans_lt hx0
      have hb' : ∀ θ, ‖gk w (h (circleMap 0 x θ))‖ ≤ c := by
        intro θ
        set v := h (circleMap 0 x θ) with hv
        have hv1 : ‖v‖ < 1 := hin1 x hxa hx.2 θ
        have hvt : t < ‖v‖ := by
          refine hρt _ (sphere_sub hxa hx.2 (hmem x hxa hx.2 θ)) ?_
          rw [norm_circleMap_zero, abs_of_pos hxp]
          exact lt_of_le_of_lt (le_max_left _ _) hx.1
        have h3 := ht (y := ‖v‖) (by
          rw [Real.dist_eq, abs_lt]
          have := le_max_left (1 - t0 / 2) (0 : ℝ)
          constructor <;> linarith)
        have hwv : w ≠ v := Ne.symm (hne x hx0 hx.2 θ)
        have hdist : d ≤ ‖w - v‖ := by
          have := norm_sub_norm_le v w
          rw [norm_sub_rev]
          linarith [h3.2]
        rw [Real.norm_of_nonneg (gk_nonneg hw hv1)]
        refine (gk_le hw hv1 hwv).trans (le_of_lt (lt_of_le_of_lt ?_ h3.1))
        have h5 : 0 ≤ 1 - ‖v‖ ^ 2 := by
          have := pow_le_one₀ (n := 2) (norm_nonneg v) hv1.le
          linarith
        have h6 : 1 - ‖w‖ ^ 2 ≤ 1 := by
          have := sq_nonneg ‖w‖
          linarith
        exact div_le_div₀ h5 (mul_le_of_le_one_left h5 h6) (by positivity)
          (by have := pow_le_pow_left₀ hd0.le hdist 2; linarith)
      have h7 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
        (C := c) (f := fun θ => gk w (h (circleMap 0 x θ))) fun θ _ => hb' θ
      rw [dist_zero_right]
      refine h7.trans_lt ?_
      rw [sub_zero, abs_of_pos Real.two_pi_pos, hc]
      have h8 : ε / (4 * π) * (2 * π) = ε / 2 := by
        field_simp
        ring
      rw [h8]
      linarith
    simpa [hF] using l2.add l1
  have hF1 : Tendsto F (𝓝[<] 1) (𝓝 (F r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (h1.trans h2)] with x hx
    exact (hconst x hx).symm
  have h3 : F r = 0 := tendsto_nhds_unique hF1 hF0
  simp only [hF] at h3
  linarith

end Ring

/-! ### The image circles as measures -/

noncomputable def arc : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

instance : IsProbabilityMeasure arc := by
  constructor
  rw [arc, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top]

noncomputable def circ (h : ℂ → ℂ) (r : ℝ) : Measure ℂ := arc.map fun θ => h (circleMap 0 r θ)

lemma integral_arc (f : ℝ → ℝ) : ∫ θ, f θ ∂arc = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ := by
  rw [arc, integral_smul_measure, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]

section Main
variable {a : ℝ} {K : Set ℂ} {h : ℂ → ℂ} (ha : 0 < a) (ha1 : a < 1) (hK : IsCompact K)
  (hd : DifferentiableOn ℂ h (ann a 1)) (hb : BijOn h (ann a 1) (ball 0 1 \ K))
  (hout : ∀ t < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t < ‖h z‖)
  (hin : ∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (h z) K < ε)
  (hKne : K.Nonempty) (hKc : IsPreconnected K) (hKD : K ⊆ ball 0 1)

include ha hd in
lemma circ_prob {r : ℝ} (h1 : a < r) (h2 : r < 1) : IsProbabilityMeasure (circ h r) :=
  (Measure.isProbabilityMeasure_map_iff (circle_cont ha hd h1 h2).measurable.aemeasurable).2 inferInstance

include ha hd hb in
lemma circ_ae {r : ℝ} (h1 : a < r) (h2 : r < 1) {P : ℂ → Prop} (hP : MeasurableSet {x | P x})
    (hh : ∀ z ∈ sphere (0 : ℂ) r, P (h z)) : ∀ᵐ x ∂circ h r, P x := by
  rw [circ, ae_map_iff (circle_cont ha hd h1 h2).measurable.aemeasurable hP]
  exact ae_of_all _ fun θ => hh _ (circleMap_mem_sphere _ (ha.trans h1).le _)

include ha hd hb hout in
lemma pot_circ {w : ℂ} (hw : ‖w‖ < 1) {r0 : ℝ} (hr0 : a ≤ r0)
    (hwind : ∀ r, r0 < r → r < 1 → wind h w r = 2 * π * I)
    (hmiss : ∀ r, r0 < r → r < 1 → w ∉ h '' sphere 0 r) {r : ℝ} (h1 : r0 < r) (h2 : r < 1) :
    pot (circ h r) w = ENNReal.ofReal (-Real.log r) := by
  have hra : a < r := hr0.trans_lt h1
  have hmem : ∀ θ, circleMap 0 r θ ∈ sphere (0 : ℂ) r := fun θ => circleMap_mem_sphere _ (ha.trans hra).le _
  have hv1 : ∀ θ, ‖h (circleMap 0 r θ)‖ < 1 := fun θ =>
    mem_ball_zero_iff.1 (hb.mapsTo (sphere_sub hra h2 (hmem θ))).1
  have hvw : ∀ θ, w ≠ h (circleMap 0 r θ) := fun θ e => hmiss r h1 h2 ⟨_, hmem θ, e.symm⟩
  have hc : Continuous (fun θ => gk w (h (circleMap 0 r θ))) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have h4 : ContinuousAt (fun q : ℂ × ℂ => gk q.1 q.2) (w, h (circleMap 0 r θ)) :=
      gk_contAt hw (hv1 θ) (hvw θ)
    exact h4.comp (f := fun θ => (w, h (circleMap 0 r θ)))
      (continuousAt_const.prodMk (circle_cont ha hd hra h2).continuousAt)
  have hfin : IsFiniteMeasure arc := inferInstance
  have hi : Integrable (fun θ => gk w (h (circleMap 0 r θ))) arc := by
    rw [arc]
    exact Integrable.smul_measure (hc.integrableOn_Ioc) (ENNReal.inv_ne_top.2
      (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne')
  unfold pot circ
  rw [lintegral_map (f := fun y => kk w y) (kk_meas.comp measurable_prodMk_left)
    (circle_cont ha hd hra h2).measurable]
  have e : ∀ θ, kk w (h (circleMap 0 r θ)) = ENNReal.ofReal (gk w (h (circleMap 0 r θ))) := fun θ =>
    if_neg (hvw θ)
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun θ => gk_nonneg hw (hv1 θ)),
    integral_arc, mean_eq ha hd hb hout hw hr0 hwind hmiss h1 h2, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

include ha ha1 hK hd hb hout hin hKne hKc hKD in
lemma pot_circ_hull {r : ℝ} (h1 : a < r) (h2 : r < 1) {k : ℂ} (hk : k ∈ K) :
    pot (circ h r) k = ENNReal.ofReal (-Real.log r) := by
  refine pot_circ ha hd hb hout (mem_ball_zero_iff.1 (hKD hk)) le_rfl
    (fun s hs hs1 => wind_hull ha ha1 hK hd hb hout hin hKne hKc hs hs1 hk)
    (fun s hs hs1 => ?_) h1 h2
  rintro ⟨z, hz, e⟩
  exact (hb.mapsTo (sphere_sub hs hs1 hz)).2 (e ▸ hk)

include ha ha1 hd hb hout in
lemma pot_circ_inner {r : ℝ} (h2 : r < 1) {z : ℂ} (hz : z ∈ ann a 1) (hzr : ‖z‖ < r) :
    pot (circ h r) (h z) = ENNReal.ofReal (-Real.log r) := by
  refine pot_circ ha hd hb hout (mem_ball_zero_iff.1 (hb.mapsTo hz).1) hz.1.le
    (fun s hs hs1 => wind_inner ha ha1 hd hb hout (hz.1.trans hs) hs1 hz hs)
    (fun s hs hs1 => ?_) hzr h2
  rintro ⟨u, hu, e⟩
  have := hb.injOn (sphere_sub (hz.1.trans hs) hs1 hu) hz e
  rw [mem_sphere_zero_iff_norm, this] at hu
  exact absurd hs (by rw [hu]; exact lt_irrefl _)

include ha ha1 hd hb hout in
lemma en_circ {r : ℝ} (h1 : a < r) (h2 : r < 1) : en (circ h r) ≤ ENNReal.ofReal (-Real.log r) := by
  have hp := circ_prob (h := h) ha hd h1 h2
  have hsupp : ∀ᵐ y ∂circ h r, y ∈ ball (0 : ℂ) 1 :=
    circ_ae ha hd hb h1 h2 measurableSet_ball fun z hz => (hb.mapsTo (sphere_sub h1 h2 hz)).1
  have hbd : ∀ᵐ x ∂circ h r, pot (circ h r) x ≤ ENNReal.ofReal (-Real.log r) := by
    refine circ_ae ha hd hb h1 h2 (measurableSet_le (pot_meas _) measurable_const) fun z hz => ?_
    have hza := sphere_sub h1 h2 hz
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.1 hz
    by_contra hcon
    rw [not_le] at hcon
    have hev := pot_lsc _ hsupp (hb.mapsTo hza).1 hcon
    have hc : ContinuousAt (fun t : ℝ => h (t * z)) 1 := by
      have h3 : ContinuousAt h (((1 : ℝ) : ℂ) * z) := by
        rw [Complex.ofReal_one, one_mul]
        exact (hasDerivAt_h hd hza).continuousAt
      exact h3.comp (f := fun t : ℝ => (t : ℂ) * z) (by fun_prop)
    have h4 : ∀ᶠ t : ℝ in 𝓝 1, ENNReal.ofReal (-Real.log r) < pot (circ h r) (h (t * z)) := by
      have h5 : Tendsto (fun t : ℝ => h (t * z)) (𝓝 1) (𝓝 (h z)) := by
        have := hc.tendsto
        rwa [Complex.ofReal_one, one_mul] at this
      exact h5.eventually hev
    have h6 : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (a / r) 1 :=
      Ioo_mem_nhdsLT ((div_lt_one (ha.trans h1)).2 h1)
    obtain ⟨t, ht1, ht2⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and h6).exists
    have ht0 : 0 < t := lt_trans (div_pos ha (ha.trans h1)) ht2.1
    have hn : ‖(t : ℂ) * z‖ = t * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hzr]
    have htr : t * r < r := mul_lt_of_lt_one_left (ha.trans h1) ht2.2
    have hmem : (t : ℂ) * z ∈ ann a 1 := by
      refine ⟨?_, ?_⟩
      · rw [hn]; exact (div_lt_iff₀ (ha.trans h1)).1 ht2.1
      · rw [hn]; exact htr.trans h2
    rw [pot_circ_inner ha ha1 hd hb hout h2 hmem (hn ▸ htr)] at ht1
    exact lt_irrefl _ ht1
  unfold en
  refine (lintegral_mono_ae hbd).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

end Main

/-! ### Measures on a compact part of the disk -/

section Compact
variable {L : Set ℂ} (hL : IsCompact L) (hLD : L ⊆ ball 0 1)

lemma map_val_supp (l : Measure L) (hL : IsCompact L) : (l.map Subtype.val) Lᶜ = 0 := by
  rw [Measure.map_apply measurable_subtype_coe hL.measurableSet.compl]
  have : (Subtype.val : L → ℂ) ⁻¹' Lᶜ = ∅ := by
    ext x; simp [x.2]
  rw [this, measure_empty]

include hL hLD in
lemma en_lsc : LowerSemicontinuous fun l : ProbabilityMeasure L => en ((l : Measure L).map Subtype.val) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  set k : L × L → ℝ≥0∞ := fun p => kk p.1 p.2 with hk
  have hkc : Continuous k := by
    have h1 : Continuous (fun p : L × L => ((p.1 : ℂ), (p.2 : ℂ))) := by fun_prop
    exact kk_cont.comp_continuous h1 fun p => ⟨hLD p.1.2, hLD p.2.2⟩
  have hmin : ∀ n : ℕ, Continuous fun p => (min (k p) n).toNNReal := by
    intro n
    refine ENNReal.continuousOn_toNNReal.comp_continuous (hkc.min continuous_const) fun p => ?_
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  set f : ℕ → BoundedContinuousFunction (L × L) ℝ≥0 := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨_, hmin n⟩ with hf
  have hfk : ∀ n p, (f n p : ℝ≥0∞) = min (k p) n := fun n p =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
  have hcont : ∀ n, Continuous fun l : ProbabilityMeasure L =>
      ∫⁻ p, (f n p : ℝ≥0∞) ∂((l : Measure L).prod (l : Measure L)) := by
    intro n
    rw [continuous_iff_continuousAt]
    intro l
    have h1 : Continuous fun l : ProbabilityMeasure L => l.prod l :=
      ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
    have h2 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 (h1.tendsto l)) (f n)
    simp only [ProbabilityMeasure.toMeasure_prod] at h2
    exact h2
  have heq : (fun l : ProbabilityMeasure L => en ((l : Measure L).map Subtype.val))
      = fun l : ProbabilityMeasure L => ⨆ n : ℕ, ∫⁻ p, (f n p : ℝ≥0∞) ∂((l : Measure L).prod (l : Measure L)) := by
    funext l
    have h1 : en ((l : Measure L).map Subtype.val) = ∫⁻ p, k p ∂((l : Measure L).prod (l : Measure L)) := by
      rw [lintegral_prod _ hkc.measurable.aemeasurable]
      unfold en
      rw [lintegral_map (pot_meas _) measurable_subtype_coe]
      refine lintegral_congr fun x => ?_
      unfold pot
      rw [lintegral_map (f := fun y => kk x y) (kk_meas.comp measurable_prodMk_left) measurable_subtype_coe]
    have h2 : ∀ p, k p = ⨆ n : ℕ, (f n p : ℝ≥0∞) := by
      intro p
      simp only [hfk]
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [h1]
    simp only [h2]
    refine lintegral_iSup (fun n => ((f n).continuous.measurable).coe_nnreal_ennreal) fun m n hmn p => ?_
    simp only [hfk]
    exact min_le_min le_rfl (Nat.cast_le.2 hmn)
  rw [heq]
  exact lowerSemicontinuous_iSup fun n => (hcont n).lowerSemicontinuous

end Compact

end IGBlueprint.PieceE
end PieceCore
