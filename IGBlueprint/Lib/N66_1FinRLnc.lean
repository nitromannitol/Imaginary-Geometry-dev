import IGBlueprint.Lib.N66_1FinRLnd

/-!
# Node 66.1, `ReadStep`: the chart at a landing exists

`land_chart`: the chart `Ψ` of the cover at a landing (`LandCht`). The chart `f` is injective in a small closed half disc: on the bank side by
`no_two_loc`, on the free side because it is increasing there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N65_3Fin (Cht seg seg_base)
open QuantumZipper (Hbar)

variable {u : ℂ} {J : Curve} {a : ℝ → ℝ → ℝ} {σ : Side} {m : ℕ} {t₀ b v₀ y : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ}

theorem abs_side (σ : Side) (x : ℝ) : |σ.sign * x| = |x| := by cases σ <;> simp [Side.sign]

theorem opp_sign (σ : Side) (x : ℝ) : σ.opp.sign * x = -(σ.sign * x) := by cases σ <;> simp [Side.opp, Side.sign]

/-- **The chart at a landing is injective near the tip.** -/
theorem land_inj (h : LandAt u J a σ m t₀ b v₀ y f θ) {c : ℝ} (hc : c ∈ Ioo t₀ b) (hinj : InjOn (fun r => cov u ((cp J a).pos r)) (Icc c b))
    (hcov : ∀ r ∈ Icc c b, pt (cov u ((cp J a).pos r)) = coverOut u (J.run r)) (hcont : ContinuousOn (fun r => cov u ((cp J a).pos r)) (Icc c b)) :
    ∃ R > 0, InjOn f (base R) ∧ (∀ x : ℝ, 0 < σ.sign * x → |x| < R → (f x).im = 0 ∧ Tendsto θ (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
      ∀ x : ℝ, σ.sign * x < 0 → |x| < R → ∃ r ∈ Ioo c b, f x = cov u ((cp J a).pos r) := by
  have hcb : c < b := hc.2
  have hyb : cov u ((cp J a).pos b) = y := by
    have h1 := hcov b ⟨hcb.le, le_rfl⟩
    rw [h.at_, h.img] at h1
    exact OnePoint.coe_injective h1
  -- the stem
  let q : ℝ → ℂ := fun w => cov u ((cp J a).pos (c + w * (b - c)))
  have hqm : ∀ w ∈ Icc (0 : ℝ) 1, c + w * (b - c) ∈ Icc c b := fun w hw => ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
  have hqc : ContinuousOn q (Icc 0 1) := hcont.comp (by fun_prop) hqm
  have hqi : InjOn q (Icc 0 1) := fun w hw w' hw' e => by
    have h1 := hinj (hqm w hw) (hqm w' hw') e
    have h2 : (w - w') * (b - c) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_right (sub_pos.2 hcb).ne']
  have hq1 : q 1 = f 0 := by show cov u ((cp J a).pos (c + 1 * (b - c))) = _; rw [one_mul, add_sub_cancel, hyb, h.tip]
  have hq1' : q 1 = y := hq1.trans h.tip
  have hqim : ∀ r ∈ Icc c b, cov u ((cp J a).pos r) ∈ q '' Icc 0 1 := fun r hr => by
    refine ⟨(r - c) / (b - c), ⟨div_nonneg (by linarith [hr.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hr.2])⟩, ?_⟩
    show cov u ((cp J a).pos (c + (r - c) / (b - c) * (b - c))) = _
    rw [div_mul_cancel₀ _ (sub_pos.2 hcb).ne', add_sub_cancel]
  have hoff : ∀ z ∈ H, f z ∉ q '' Icc 0 1 := by
    rintro z hz ⟨w, hw, e⟩
    have h1 := hqm w hw
    refine h.off z hz _ ⟨hc.1.le.trans h1.1, h1.2⟩ ?_
    rw [← hcov _ h1]; exact congrArg _ e.symm
  have hρ₁ : 0 < ‖q 0 - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => zero_ne_one (hqi ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hq1'.symm)))
  -- the radius
  have h0H : (0 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
  have h1 : ∀ᶠ z in 𝓝[Hbar] (0 : ℂ), f z ∈ ball (y : ℂ) ‖q 0 - y‖ :=
    (h.plate.cont 0 h0H).eventually_mem (by show _ ∈ 𝓝 (f 0); rw [h.tip]; exact ball_mem_nhds _ hρ₁)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨δ₂, hδ₂, hb₂⟩ := h.bank c hcb
  obtain ⟨δ₃, hδ₃, hb₃⟩ := h.free
  obtain ⟨R, hR, R1, R2, R3, R4⟩ : ∃ R > 0, 2 * R ≤ δ₁ ∧ R ≤ δ₂ ∧ R ≤ δ₃ ∧ R ≤ 1 := by
    refine ⟨min (min (δ₁ / 2) δ₂) (min δ₃ 1), by positivity, ?_, ?_, ?_, ?_⟩
    · have := (min_le_left (min (δ₁ / 2) δ₂) (min δ₃ 1)).trans (min_le_left _ _); linarith
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hbk : ∀ x : ℝ, σ.sign * x < 0 → |x| < R → ∃ r ∈ Ioc c b, f x = cov u ((cp J a).pos r) := fun x hx hxR => by
    obtain ⟨r, hr, e⟩ := hb₂ x hx (hxR.trans_le R2)
    refine ⟨r, hr, OnePoint.coe_injective ?_⟩
    show pt (f x) = pt _
    rw [hcov r ⟨hr.1.le, hr.2⟩, e]
  have hfr : ∀ x : ℝ, 0 < σ.sign * x → |x| < R → (f x).im = 0 := fun x hx hxR => (hb₃ x hx (hxR.trans_le R3)).1
  have hcase : ∀ x : ℝ, |x| < R → f x ∈ q '' Icc 0 1 ∨ (f x).im = 0 := fun x hxR => by
    rcases lt_trichotomy (σ.sign * x) 0 with h2 | h2 | h2
    · obtain ⟨r, hr, e⟩ := hbk x h2 hxR
      exact Or.inl (e ▸ hqim r ⟨hr.1.le, hr.2⟩)
    · have hx0 : x = 0 := by cases σ <;> simp [Side.sign] at h2 <;> exact h2
      right; rw [hx0, Complex.ofReal_zero, h.tip, Complex.ofReal_im]
    · exact Or.inr (hfr x h2 hxR)
  have two : ∀ x x' : ℝ, |x| < R → |x'| < R → x < x' → (0 : ℝ) ∉ Ioo x x' → f x ∈ q '' Icc 0 1 → f x ≠ f x' := fun x x' hx hx' hxx h0 hq e => by
    refine no_two_loc (y₀ := (y : ℂ)) (ρ := ‖q 0 - y‖) h.plate hqc hqi le_rfl (fun s hs => ?_) hq1 hoff (fun t ht => hcase t ?_) hxx h0 hq e
    · refine hb₁ ⟨?_, N64_8Fin.ac_im hxx hs⟩
      rw [mem_ball_zero_iff]; exact (ac_norm hx hx' R4 hs).trans_le R1
    · rw [abs_lt] at hx hx' ⊢; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have two' : ∀ x x' : ℝ, |x| < R → |x'| < R → x ≠ x' → 0 ≤ (σ.sign * x) * (σ.sign * x') → f x ∈ q '' Icc 0 1 → f x ≠ f x' := fun x x' hx hx' hne hs hq e => by
    have hs' : 0 ≤ x * x' := by cases σ <;> simp only [Side.sign] at hs <;> linarith
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact two x x' hx hx' h2 (fun h3 => by nlinarith [mul_pos (neg_pos.2 h3.1) h3.2]) hq e
    · exact two x' x hx' hx h2 (fun h3 => by nlinarith [mul_pos (neg_pos.2 h3.1) h3.2]) (e ▸ hq) e.symm
  have hf0 : f ((0 : ℝ) : ℂ) ∈ q '' Icc 0 1 := by rw [Complex.ofReal_zero, ← hq1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hR0 : |(0 : ℝ)| < R := by rwa [abs_zero]
  have hbk' : ∀ x : ℝ, σ.sign * x < 0 → |x| < R → ∃ r ∈ Ioo c b, f x = cov u ((cp J a).pos r) := fun x hx hxR => by
    obtain ⟨r, hr, e⟩ := hbk x hx hxR
    refine ⟨r, ⟨hr.1, lt_of_le_of_ne hr.2 fun e' => ?_⟩, e⟩
    rw [e', hyb, ← h.tip] at e
    refine two' 0 x hR0 hxR (fun e2 => by rw [← e2, mul_zero] at hx; exact lt_irrefl _ hx) (by rw [mul_zero, zero_mul]) hf0 ?_
    rw [e, Complex.ofReal_zero]
  have hbup : ∀ x : ℝ, σ.sign * x < 0 → |x| < R → 0 < (f x).im := fun x hx hxR => by
    obtain ⟨r, hr, e⟩ := hbk' x hx hxR
    have h2 := h.up r ⟨hc.1.trans hr.1, hr.2⟩
    rw [← hcov r ⟨hr.1.le, hr.2.le⟩, ← e] at h2
    obtain ⟨z, hz, e2⟩ := h2
    rw [← OnePoint.coe_injective e2]; exact hz
  -- real points
  have hreal : ∀ x x' : ℝ, |x| < R → |x'| < R → x ≠ x' → f x ≠ f x' := fun x x' hx hx' hne e => by
    have s0 : ∀ x : ℝ, σ.sign * x = 0 → x = 0 := fun x hx => by cases σ <;> simp [Side.sign] at hx <;> exact hx
    rcases lt_trichotomy (σ.sign * x) 0 with h2 | h2 | h2
    · by_cases h3 : 0 < σ.sign * x'
      · have h4 := hbup x h2 hx
        rw [e, hfr x' h3 hx'] at h4; exact lt_irrefl _ h4
      · obtain ⟨r, hr, e'⟩ := hbk x h2 hx
        exact two' x x' hx hx' hne (mul_nonneg_of_nonpos_of_nonpos h2.le (not_lt.1 h3)) (e' ▸ hqim r ⟨hr.1.le, hr.2⟩) e
    · obtain rfl := s0 x h2
      exact two' 0 x' hx hx' hne (by rw [h2, zero_mul]) hf0 e
    · rcases lt_trichotomy (σ.sign * x') 0 with h3 | h3 | h3
      · have h4 := hbup x' h3 hx'
        rw [← e, hfr x h2 hx] at h4; exact lt_irrefl _ h4
      · obtain rfl := s0 x' h3
        exact two' 0 x hx' hx hne.symm (by rw [h3, zero_mul]) hf0 e.symm
      · -- two free points
        have h4 := N59_1Fin.real_strict h.plate (x := σ.sign * (R / 2)) (δ := R / 2) fun v hv => by
          rw [N67_1Fin.ball_real, abs_lt] at hv
          refine hfr v ?_ ?_
          · cases σ <;> simp only [Side.sign] at hv ⊢ <;> linarith [hv.1, hv.2]
          · rw [abs_lt]; cases σ <;> simp only [Side.sign] at hv ⊢ <;> constructor <;> linarith [hv.1, hv.2]
        have h5 : ∀ x : ℝ, 0 < σ.sign * x → |x| < R → x ∈ Ioo (σ.sign * (R / 2) - R / 2) (σ.sign * (R / 2) + R / 2) := fun x hx hxR => by
          rw [abs_lt] at hxR
          cases σ <;> simp only [Side.sign] at hx ⊢ <;> constructor <;> linarith [hxR.1, hxR.2]
        exact hne (h4.injOn (h5 x h2 hx) (h5 x' h3 hx') (congrArg Complex.re e))
  refine ⟨R, hR, fun z hz w hw e => ?_, fun x hx hxR => hb₃ x hx (hxR.trans_le R3), hbk'⟩
  have hre : ∀ z ∈ base R, z.im = 0 → z = ((z.re : ℝ) : ℂ) ∧ |z.re| < R := fun z hz hi => ⟨Complex.ext rfl hi, (Complex.abs_re_le_norm z).trans_lt hz.2⟩
  have mix : ∀ z ∈ base R, ∀ w ∈ base R, 0 < z.im → w.im = 0 → f z ≠ f w := fun z hz w hw hzi hwi e => by
    obtain ⟨e1, e2⟩ := hre w hw hwi
    rw [e1] at e
    rcases hcase _ e2 with h2 | h2
    · exact hoff z hzi (e ▸ h2)
    · have h3 : 0 < (f z).im := h.plate.up hzi
      rw [e, h2] at h3; exact lt_irrefl _ h3
  rcases hz.1.eq_or_lt with hzi | hzi <;> rcases hw.1.eq_or_lt with hwi | hwi
  · obtain ⟨e1, e2⟩ := hre z hz hzi.symm
    obtain ⟨e3, e4⟩ := hre w hw hwi.symm
    by_contra hne
    rw [e1, e3] at e
    exact hreal _ _ e2 e4 (fun h2 => hne (by rw [e1, e3, h2])) e
  · exact (mix w hw z hz hwi hzi.symm e.symm).elim
  · exact (mix z hz w hw hzi hwi.symm e).elim
  · exact h.plate.inj hzi hwi e

end IGBlueprint.Lib.N66_1Fin
