import IGBlueprint.Lib.N66_1FinRFar
import IGBlueprint.Lib.N66_1FinRWin
import IGBlueprint.Lib.N59_1FinTrkFar

/-!
# Node 66.1, `ReadStep`: the cover and the charts of a walk near infinity

`far_cover`, `far_plate`: both satisfy `Far`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)

/-- The real points on the left and on the right are in the lap `0`. -/
theorem lap_zero {x : ℝ} (hx : 1 < |x|) : ∃ σ, InLap σ 0 x := by
  have hp := Real.pi_gt_three
  have h1 : ∀ y : ℝ, 1 < y → 1 / (2 * π * y) ∈ Ioo (0 : ℝ) 1 := fun y hy => by
    have : 1 < 2 * π * y := by nlinarith
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; exact this⟩
  rcases lt_abs.1 hx with h | h
  · refine ⟨.right, ?_⟩
    obtain ⟨a1, a2⟩ := h1 x h
    have e : Side.right.sign * coverLap x = -(1 / (2 * π * x)) := by unfold coverLap fullTurn; simp only [Side.sign]; ring
    unfold InLap; rw [e]
    constructor <;> push_cast <;> linarith
  · refine ⟨.left, ?_⟩
    obtain ⟨a1, a2⟩ := h1 (-x) h
    have e : Side.left.sign * coverLap x = -(1 / (2 * π * (-x))) := by
      unfold coverLap fullTurn; simp only [Side.sign]
      rw [mul_neg, one_div, inv_neg, neg_neg, neg_div, one_div]; ring
    unfold InLap; rw [e]
    constructor <;> push_cast <;> linarith

/-- **The cover near infinity.** -/
theorem far_cover {u : ℂ} (hu : u ∈ H) : ∃ R, 1 ≤ R ∧ Far (cov u) coverArgument R := by
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu (show pole ≠ pt 0 from fun e => OnePoint.coe_ne_infty 0 e.symm)
  have h1 : ∀ᶠ v : ℂ in cocompact ℂ, pt v ∈ O := by
    have : Tendsto (fun v : ℂ => pt v) (cocompact ℂ) (𝓝 pole) := by
      have := OnePoint.tendsto_coe_infty (X := ℂ); rwa [coclosedCompact_eq_cocompact] at this
    exact this.eventually hO
  have h2 : ∀ᶠ v : ℂ in cocompact ℂ, 0 < (cov u v / v).re :=
    ((Complex.continuous_re.tendsto _).comp (N59_2Fin.tendsto_cv_div hu)).eventually (lt_mem_nhds (by simpa using N59_2Fin.kap_pos hu))
  have h3 := (h1.and h2).and N59_2Fin.eventually_ec
  rw [← Metric.cobounded_eq_cocompact, (hasBasis_cobounded_norm (E := ℂ)).eventually_iff] at h3
  obtain ⟨M, -, h4⟩ := h3
  set R := max 1 M with hR
  have h1R : 1 ≤ R := le_max_left _ _
  have key : ∀ z : ℂ, R < ‖z‖ → (pt z ∈ O ∧ 0 < (cov u z / z).re) ∧ z ≠ 0 ∧ N59_2Fin.ec z ≠ 1 := fun z hz =>
    h4 (show M ≤ ‖z‖ from (le_max_right _ _).trans hz.le)
  have hE : ∀ z : ℂ, R < ‖z‖ → coverOut u (pt z) = pt (cov u z) := fun z hz => N59_2Fin.pt_cv hu (key z hz).2.1 (key z hz).2.2
  have hd : ∀ z : ℂ, R < ‖z‖ → DifferentiableAt ℂ (cov u) z := fun z hz => (N59_2Fin.hasDerivAt_cv hu (key z hz).2.1 (key z hz).2.2).differentiableAt
  have hre : ∀ x : ℝ, R < |x| → (cov u x).im = 0 := fun x hx => by
    obtain ⟨σ, hσ⟩ := lap_zero (h1R.trans_lt hx)
    obtain ⟨ρ, hρ, -, -, h⟩ := cov_win hu hσ
    exact (h x (mem_ball_self hρ)).2.1.1 (Complex.ofReal_im x)
  have hL := N59_2Fin.lift_cover hu
  refine ⟨R, h1R, by linarith, fun z hz => (hd z hz.2).continuousAt.continuousWithinAt, fun z hz => (hd z hz.2).differentiableWithinAt,
    fun z hz w hw e => ?_, fun z hz => ?_, hre, fun x hx => ?_, ?_, ⟨hL.1.mono fun z hz => hz.1, fun z hz => hL.2 z hz.1⟩, fun x hx => ?_⟩
  · refine OnePoint.coe_injective (hi (key z hz.2).1.1 (key w hw.2).1.1 ?_)
    show coverOut u (pt z) = coverOut u (pt w)
    rw [hE z hz.2, hE w hw.2, e]
  · obtain ⟨w, hw, e⟩ := N57_2Fin.out_half hu (show pt z ∈ half from ⟨z, hz.1, rfl⟩)
    rw [hE z hz.2] at e
    rw [← OnePoint.coe_injective e]; exact hw
  · have a1 := (key x (by rwa [Complex.norm_real])).1.2
    rw [Complex.div_ofReal_re] at a1
    have hx0 : x ≠ 0 := by rintro rfl; rw [abs_zero] at hx; linarith
    have := mul_pos a1 (pow_pos (abs_pos.2 hx0) 2)
    rw [sq_abs] at this
    calc 0 < _ := this
      _ = _ := by field_simp
  · have := tendsto_norm_atTop_iff_cobounded.2 ((N59_2Fin.tendsto_cv hu).mono_right (Metric.cobounded_eq_cocompact).ge)
    rw [← Metric.cobounded_eq_cocompact] at this
    exact this.mono_left inf_le_left
  · obtain ⟨σ, hσ⟩ := lap_zero (h1R.trans_lt hx)
    simpa using hσ.tendsto

/-- **The chart of a walk near infinity.** -/
theorem far_plate {f : ℂ → ℂ} {θ : ℂ → ℝ} (hf : Plate f θ) (ht : ∀ e, FarTame e f θ) : ∃ R, Far f θ R := by
  obtain ⟨R₁, h₁⟩ := ht .left 1 one_pos
  obtain ⟨R₂, h₂⟩ := ht .right 1 one_pos
  set c := max (max R₁ R₂) 1 with hc
  have c1 : 1 ≤ c := le_max_right _ _
  have cR₁ : R₁ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have cR₂ : R₂ ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have real : ∀ e : Side, ∀ v : ℝ, c < e.sign * v → (f v).im = 0 := fun e v hv => by
    cases e
    · have := (h₁ (-v) (cR₁.trans_lt (by simpa [Side.sign] using hv))).1.self_of_nhds
      simpa [Side.sign] using this
    · have := (h₂ v (cR₂.trans_lt (by simpa [Side.sign] using hv))).1.self_of_nhds
      simpa [Side.sign] using this
  have hside : ∀ x : ℝ, c < |x| → ∃ e : Side, c < e.sign * x := fun x hx => by
    rcases lt_abs.1 hx with h | h
    · exact ⟨.right, by simpa [Side.sign] using h⟩
    · exact ⟨.left, by simpa [Side.sign] using h⟩
  have mR : ∀ x y : ℝ, c < x → x < y → (f x).re < (f y).re := fun x y hx hxy => by
    refine N59_1Fin.real_strict hf (x := c + y) (δ := y) (fun v hv => ?_) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hv
    exact real .right v (by simp only [Side.sign, reduceCtorEq, ite_false, one_mul]; linarith [hv.1])
  have mL : ∀ x y : ℝ, y < -c → x < y → (f x).re < (f y).re := fun x y hx hxy => by
    refine N59_1Fin.real_strict hf (x := -c + x) (δ := -x) (fun v hv => ?_) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hv
    exact real .left v (by simp only [Side.sign, ite_true]; linarith [hv.2])
  -- the signs
  have hnr : ∀ x : ℝ, c < |x| → ‖f x‖ = |(f x).re| := fun x hx => by
    obtain ⟨e, he⟩ := hside x hx
    rw [show f x = (((f x).re : ℝ) : ℂ) from Complex.ext rfl (by rw [real e x he]; rfl), Complex.norm_real]; rfl
  have big : ∀ e : Side, ∀ M : ℝ, ∀ᶠ t : ℝ in atTop, M < |(f ((e.sign * t : ℝ) : ℂ)).re| := fun e M => by
    filter_upwards [(N27_4Fin.real_tendsto hf e).eventually (eventually_gt_atTop M), eventually_gt_atTop c] with t h1 h2
    rwa [hnr] at h1
    rw [N27_4Fin.side_abs]; exact h2.trans_le (le_abs_self t)
  obtain ⟨T₁, g₁⟩ := eventually_atTop.1 (big .left |(f ((-(c + 1) : ℝ) : ℂ)).re|)
  obtain ⟨T₂, g₂⟩ := eventually_atTop.1 (big .right |(f ((c + 1 : ℝ) : ℂ)).re|)
  set R := max (max T₁ T₂) (c + 1) with hR
  have hcR : c + 1 ≤ R := le_max_right _ _
  have posR : ∀ x : ℝ, R < x → 0 < (f x).re := fun x hx => by
    have a1 := g₂ x (((le_max_right _ _).trans (le_max_left _ _)).trans hx.le)
    have a2 := mR (c + 1) x (by linarith) (by linarith)
    simp only [Side.sign, reduceCtorEq, ite_false, one_mul] at a1
    rcases lt_or_ge 0 (f x).re with h | h
    · exact h
    · rw [abs_of_nonpos h] at a1
      linarith [neg_abs_le (f ((c + 1 : ℝ) : ℂ)).re]
  have negR : ∀ x : ℝ, x < -R → (f x).re < 0 := fun x hx => by
    have a1 := g₁ (-x) (((le_max_left _ _).trans (le_max_left _ _)).trans (by linarith))
    have a2 := mL x (-(c + 1)) (by linarith) (by linarith)
    simp only [Side.sign, ite_true, neg_mul, one_mul, neg_neg] at a1
    rcases lt_or_ge (f x).re 0 with h | h
    · exact h
    · rw [abs_of_nonneg h] at a1
      linarith [le_abs_self (f ((-(c + 1) : ℝ) : ℂ)).re]
  have hcx : ∀ x : ℝ, R < |x| → c < |x| := fun x hx => by linarith
  have re0 : ∀ x : ℝ, R < |x| → (f x).im = 0 := fun x hx => by obtain ⟨e, he⟩ := hside x (hcx x hx); exact real e x he
  have rr : ∀ x y : ℝ, R < |x| → R < |y| → x < y → (f x).re < (f y).re := fun x y hx hy hxy => by
    rcases lt_abs.1 hx with h | h <;> rcases lt_abs.1 hy with h' | h'
    · exact mR x y (by linarith) hxy
    · linarith
    · exact (negR x (by linarith)).trans (posR y h')
    · exact mL x y (by linarith) hxy
  have rz : ∀ z : ℂ, z.im = 0 → R < ‖z‖ → z = ((z.re : ℝ) : ℂ) ∧ R < |z.re| := fun z h1 h2 => by
    have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h1
    exact ⟨h3, by rwa [h3, Complex.norm_real] at h2⟩
  refine ⟨R, by linarith, hf.cont.mono fun z hz => hz.1, hf.hol.mono fun z hz => hz.1, fun z hz w hw e => ?_, fun z hz => hf.up hz.1, re0, fun x hx => ?_, hf.far,
    ⟨hf.lift.1.mono fun z hz => hz.1, fun z hz => hf.lift.2 z hz.1⟩, fun x hx => ?_⟩
  · rcases hz.1.eq_or_lt with a1 | a1 <;> rcases hw.1.eq_or_lt with a2 | a2
    · obtain ⟨b1, b2⟩ := rz z a1.symm hz.2
      obtain ⟨b3, b4⟩ := rz w a2.symm hw.2
      rw [b1, b3] at e ⊢
      rcases lt_trichotomy z.re w.re with h | h | h
      · exact ((rr _ _ b2 b4 h).ne (congrArg Complex.re e)).elim
      · rw [h]
      · exact ((rr _ _ b4 b2 h).ne (congrArg Complex.re e).symm).elim
    · obtain ⟨b1, b2⟩ := rz z a1.symm hz.2
      have b5 : 0 < (f w).im := hf.up a2
      rw [← e, b1, re0 _ b2] at b5; exact (lt_irrefl _ b5).elim
    · obtain ⟨b1, b2⟩ := rz w a2.symm hw.2
      have b5 : 0 < (f z).im := hf.up a1
      rw [e, b1, re0 _ b2] at b5; exact (lt_irrefl _ b5).elim
    · exact hf.inj a1 a2 e
  · rcases lt_abs.1 hx with h | h
    · exact mul_pos (by linarith) (posR x h)
    · exact mul_pos_of_neg_of_neg (by linarith) (negR x (by linarith))
  · obtain ⟨e, he⟩ := hside x (hcx x hx)
    exact N59_1Fin.flat_of_tame hf (ht e) he (real e)

end IGBlueprint.Lib.N66_1Fin
