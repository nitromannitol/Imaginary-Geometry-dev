import IGBlueprint.Lib.N67_1FinPre

/-!
# Node 67.1: the turn at a common landing, opposite sides

`opp_turn`: two walks land together, up to the exchange, the first on the left side of its root and the second on the right side. Then the angles
differ by the exchange and one full turn (`n = 1`). The chart of the first walk at the landing is compared with a chart of the second walk before it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh LocalRead)
open IGBlueprint.Lib.N33_1Fin (exchange_pt)
open QuantumZipper (Hbar)

variable {A B S S' : Curve} {a b t v y r r' ρ k : ℝ} {gA gB : HField} {fA fB₀ : ℂ → ℂ} {θA θB₀ : ℂ → ℝ}

theorem opp_turn (hk : chi k ≠ 0) (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ≤ 1) (ha : a ∈ Ico (0 : ℝ) t) (hb : b ∈ Ico (0 : ℝ) v)
    (h : A.part a t = (B.part b v).map exchange) (hop : ∀ s ∈ Ioo a t, A.run s ∈ half) (hy : A.run t = realPt y) (hρ : 0 < ρ) (hyρ : ρ < |y|)
    (hfar : ∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) ∧ exchange (pt z) ∉ S'.trace ∧ exchange (pt z) ∉ B.run '' Icc 0 b)
    (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < Side.left.sign * (w - r)) (tA : Tip r .left (seen S A t) y fA θA)
    (cA : ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧ ∃ h η Φ ϕ Z Y, CutBoth k gA r .left S A a t u fA θA h η Φ ϕ Z Y)
    (tB : Tip r' .right (seen S' B v) (-y⁻¹) fB₀ θB₀)
    (cB : ∀ t₀ < v, ∃ u ∈ Ioo b v, t₀ < u ∧ ∃ h η Φ ϕ Z Y, CutBoth k gB r' .right S' B b v u fB₀ θB₀ h η Φ ϕ Z Y) {n : ℤ}
    (hg : gA = shift (coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (y * ζ)) (chi k) gB) (2 * π * n * chi k)) : n = 1 := by
  have hy0 : y ≠ 0 := fun h => by rw [h, abs_zero] at hyρ; linarith
  obtain ⟨hyB, hpA, hpB⟩ := image_fin hA hB ha.1 ha.2 ht hb.1 hb.2 hv h hop hy hy0
  obtain ⟨-, htv, harc, -⟩ := arc_ex hA hB ha.1 ha.2 ht hb.1 hb.2 hv h
  have hsl : Side.left.sign = -1 := rfl
  -- the smaller disc
  set ρ₁ := ρ / 2 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hsub : ∀ z ∈ ball (y : ℂ) ρ₁, z ∈ ball (y : ℂ) ρ := fun z hz => ball_subset_ball (by linarith) hz
  have hyρ₁ : ρ₁ < |y| := by linarith
  obtain ⟨δ₀, hδ₀, hb₀⟩ : ∃ δ₀ > 0, ∀ z ∈ ball (0 : ℂ) δ₀, fA (fold z) ∈ ball (y : ℂ) ρ₁ := by
    refine Metric.eventually_nhds_iff_ball.1 ?_
    have h1 := (cont_fold tA.plate).tendsto (0 : ℂ)
    rw [fold_zero, tA.tip] at h1
    exact h1.eventually (ball_mem_nhds _ hρ₁0)
  have hreal₀ : ∀ x : ℝ, |x| < δ₀ → fA x ∈ ball (y : ℂ) ρ₁ := fun x hx => by
    have := hb₀ x (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs])
    rwa [fold_real] at this
  obtain ⟨x', hx'1, hx'2, s, hs, hxs⟩ := bank_point ha.2.le ha.1 ht hy tA (fun z hz => (hfar z (hsub z hz)).1) (fun w hw => hside w (hsub _ hw)) hδ₀ hreal₀
  have hx'0 : 0 < x' := by rw [hsl] at hx'1; linarith
  rw [abs_of_pos hx'0] at hx'2
  obtain ⟨s', hs', hss⟩ := harc s hs
  obtain ⟨u, hu, hsu, _, _, _, _, _, _, C₁⟩ := cA s hs.2
  obtain ⟨u', hu', hsu', fB, θB, Φ, ϕ, Z, Y, C₂⟩ := cB s' hs'.2
  obtain ⟨ε₁, hε₁, R₁⟩ := read_side C₁ tA.plate hA ha.1 ht hpA hu.2.le ⟨hs.1, hsu⟩ (e := .right) (by show (0 : ℝ) < 1 * x'; linarith) hxs
  have hu0 : 0 ≤ u' := hb.1.trans hu'.1.le
  have hu1 : u' ≤ 1 := hu'.2.le.trans hv
  have hex : ∀ {z : ℂ}, z ∈ ball (y : ℂ) ρ → exchange (pt z) = pt (-z⁻¹) := fun hz => exchange_pt (ball_ne hyρ hz)
  -- the closed set of `B` close to the landing
  have hTv : ∀ z ∈ ball (y : ℂ) ρ, -z⁻¹ ∈ seen S' B v → z ∈ seen S A t := fun z hz h1 =>
    (seen_ex ha.1 ha.2.le ht hb.1 hb.2.le hv h (ball_ne hyρ hz) (hfar z hz)).2 h1
  have hTT : ∀ z ∈ ball (y : ℂ) ρ, -z⁻¹ ∈ seen S' B u' → z ∈ seen S A t := fun z hz h1 => hTv z hz (by
    rcases (seen_iff hu0 hu1).1 h1 with h2 | ⟨w, hw, h2⟩
    · exact (seen_iff (hb.1.trans hb.2.le) hv).2 (Or.inl h2)
    · exact (seen_iff (hb.1.trans hb.2.le) hv).2 (Or.inr ⟨w, ⟨hw.1, hw.2.trans hu'.2.le⟩, h2⟩))
  have hyb : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  have hY : fB Y = ((-y⁻¹ : ℝ) : ℂ) := by
    have h1 := C₂.comp 0 (by have := real_mem 0; rwa [Complex.ofReal_zero] at this)
    rw [tB.tip, C₂.tip.tip] at h1; exact h1.symm
  have hY0 : 0 < Y := by have h1 : (0 : ℝ) < 1 * (Y - 0) := C₂.tip.side; linarith
  have hyT : ((-y⁻¹ : ℝ) : ℂ) ∉ seen S' B u' := fun h1 =>
    hu'.2.ne' (not_seen hB hu0 hu'.2.le hv hyB.symm (by
      have h2 := (hfar y hyb).2.1
      rw [hex hyb, ← Complex.ofReal_inv, ← Complex.ofReal_neg] at h2; exact h2) h1)
  -- the free point `q`
  obtain ⟨s₀, hs₀, hq⟩ := tA.pos_surj hρ₁0
  set pA : ℝ := Side.left.sign * s₀ with hpA'
  have hpAr : pA ∈ Side.left.ray := ray_of _ hs₀
  set q : ℝ := (fA pA).re with hqd
  have hqA : fA pA = q := real_of (tA.im_ray hpAr)
  have hqy : q = y - ρ₁ := by
    have h1 : (-1 : ℝ) * (q - y) = ρ₁ := hq
    linarith
  have hqT : (q : ℂ) ∉ seen S A t := hqA ▸ tA.free pA hpAr
  have hqb : ∀ w ∈ Icc q y, |w - y| < ρ := fun w hw => by rw [abs_lt]; constructor <;> linarith [hw.1, hw.2]
  have hq0 : q ≠ 0 := by
    have := ball_ne hyρ (ball_real.2 (hqb q ⟨le_rfl, by linarith⟩))
    exact Complex.ofReal_ne_zero.1 this
  have hfreeA : ∀ w ∈ Ico q y, (w : ℂ) ∉ seen S A t := fun w hw => by
    obtain ⟨s₁, hs₁, h1⟩ := tA.pos_surj (v := y - w) (by linarith [hw.2])
    have h2 : (-1 : ℝ) * ((fA ((Side.left.sign * s₁ : ℝ) : ℂ)).re - y) = y - w := h1
    have h3 := tA.free _ (ray_of .left hs₁)
    rw [real_of (tA.im_ray (ray_of .left hs₁)), show (fA ((Side.left.sign * s₁ : ℝ) : ℂ)).re = w by linarith] at h3
    exact h3
  obtain ⟨pB, hpB'⟩ : ∃ p : ℝ, fB p = ((-q⁻¹ : ℝ) : ℂ) := by
    refine pre_free C₂.slit hY fun w hw => ?_
    have hle : -q⁻¹ ≤ -y⁻¹ := (inv_lt_of hyρ (hqb q ⟨le_rfl, by linarith⟩) (by linarith)).le
    rw [uIcc_of_le hle] at hw
    rcases hw.2.eq_or_lt with e | e
    · rw [e]; exact hyT
    -- `w` is the image of a free point of `A`
    have hqy' : 0 < q * y := by
      have h2 := hqb q ⟨le_rfl, by linarith⟩
      have h3 : -(|y| * |q - y|) ≤ y * (q - y) := by rw [← abs_mul]; exact neg_abs_le _
      have h4 : 0 < |y| := by linarith
      have h5 : |y| * |q - y| < |y| * |y| := mul_lt_mul_of_pos_left (h2.trans hyρ) h4
      rw [abs_mul_abs_self] at h5; nlinarith
    have hw0 : w ≠ 0 := by
      rintro rfl
      have h2 : 0 ≤ q⁻¹ := by linarith [hw.1]
      have h3 : y⁻¹ < 0 := by linarith
      have h4 : 0 < q := lt_of_le_of_ne (inv_nonneg.1 h2) hq0.symm
      have h5 : y < 0 := inv_lt_zero.1 h3
      nlinarith
    have h6 : w * q < 0 ∧ w * y < 0 := by
      have h7 : 0 < q⁻¹ * y⁻¹ := by rw [← mul_inv]; exact inv_pos.2 hqy'
      have h8 : w * q⁻¹ < 0 ∧ w * y⁻¹ < 0 := by
        rcases lt_or_gt_of_ne (inv_ne_zero hy0) with h9 | h9
        · have h10 : q⁻¹ < 0 := by nlinarith
          have h11 : 0 < w := by linarith [hw.1]
          exact ⟨mul_neg_of_pos_of_neg h11 h10, mul_neg_of_pos_of_neg h11 h9⟩
        · have h10 : 0 < q⁻¹ := by nlinarith
          have h11 : w < 0 := by linarith
          exact ⟨mul_neg_of_neg_of_pos h11 h10, mul_neg_of_neg_of_pos h11 h9⟩
      constructor
      · have h9 : w * q = w * q⁻¹ * q ^ 2 := by field_simp
        rw [h9]; exact mul_neg_of_neg_of_pos h8.1 (by positivity)
      · have h9 : w * y = w * y⁻¹ * y ^ 2 := by field_simp
        rw [h9]; exact mul_neg_of_neg_of_pos h8.2 (by positivity)
    have h7 : -w⁻¹ ∈ Ico q y := by
      constructor
      · have h8 : -w⁻¹ - q = (w - -q⁻¹) * (-(w * q)) / w ^ 2 := by field_simp; ring
        have h9 : 0 ≤ (w - -q⁻¹) * (-(w * q)) / w ^ 2 := div_nonneg (mul_nonneg (by linarith [hw.1]) (by linarith [h6.1])) (by positivity)
        linarith
      · have h8 : -w⁻¹ - y = (w - -y⁻¹) * (-(w * y)) / w ^ 2 := by field_simp; ring
        have h9 : (w - -y⁻¹) * (-(w * y)) / w ^ 2 < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith [h6.2])) (by positivity)
        linarith
    intro h8
    refine hfreeA _ h7 (hTT _ (ball_real.2 (hqb _ ⟨h7.1, h7.2.le⟩)) ?_)
    rw [Complex.ofReal_neg, Complex.ofReal_inv, inv_neg, neg_neg, inv_inv]; exact h8
  have hqBT : ((-q⁻¹ : ℝ) : ℂ) ∉ seen S' B u' := fun h1 => by
    refine hqT (hTT q (ball_real.2 (hqb q ⟨le_rfl, by linarith⟩)) ?_)
    rwa [← Complex.ofReal_inv, ← Complex.ofReal_neg]
  -- the strip
  set η₀ := (δ₀ - x') / 2 with hη₀
  have hη0 : 0 < η₀ := by linarith
  set V := strip (-x') x' η₀ with hV
  have hVo : IsOpen V := strip_open _ _ _
  have hVb : ∀ z ∈ V, fA (fold z) ∈ ball (y : ℂ) ρ₁ := fun z hz => hb₀ z (by
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
    have h1 : |z.re| < x' + η₀ := abs_lt.2 ⟨by linarith [hz.1.1], hz.1.2⟩
    linarith [hz.2])
  have hVb' : ∀ z ∈ V, z ∈ Hbar → fA z ∈ ball (y : ℂ) ρ₁ := fun z hz hz' => by have := hVb z hz; rwa [fold_of hz'] at this
  have hrV : ∀ x : ℝ, x ∈ Ioo (-x' - η₀) (x' + η₀) → (x : ℂ) ∈ V := fun x hx => ⟨by rwa [Complex.ofReal_re], by
    rw [Complex.ofReal_im, abs_zero]; exact hη0⟩
  have hVA : ∀ z ∈ V, z ∈ H → -(fA z)⁻¹ ∈ fB '' H := by
    have h1 : IsPreconnected ((fun z => -(fA z)⁻¹) '' (V ∩ H)) := (strip_up _ _ _).image _ (by
      exact ((tA.plate.cont.mono fun w hw => H_sub hw.2).inv₀ fun w hw => h_ne (tA.plate.up hw.2)).neg)
    have h2 : (fun z => -(fA z)⁻¹) '' (V ∩ H) ⊆ fB '' H := by
      refine C₂.slit.grab h1 ?_ ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩; exact inv_up (tA.plate.up hw.2)
      · rintro _ ⟨w, hw, rfl⟩ h3; exact tA.disj w hw.2 (hTT _ (hsub _ (hVb' w hw.1 (H_sub hw.2))) h3)
      · obtain ⟨ε, hε, h3⟩ := C₂.slit.half_disk hY hyT
        have h4 := tendsto_real tA.plate 0
        rw [Complex.ofReal_zero, tA.tip] at h4
        have h4' : Tendsto (fun z => -(fA z)⁻¹) (𝓝[H] (0 : ℂ)) (𝓝 ((-y⁻¹ : ℝ) : ℂ)) := by
          have := (h4.inv₀ (Complex.ofReal_ne_zero.2 hy0)).neg
          rwa [← Complex.ofReal_inv, ← Complex.ofReal_neg] at this
        have : (𝓝[H] (0 : ℂ)).NeBot := by have := neBot_real 0; rwa [Complex.ofReal_zero] at this
        have h5 : V ∈ 𝓝 (0 : ℂ) := hVo.mem_nhds (by have := hrV 0 ⟨by linarith, by linarith⟩; rwa [Complex.ofReal_zero] at this)
        have h9 : ∀ᶠ z in 𝓝[H] (0 : ℂ), z ∈ H := self_mem_nhdsWithin
        obtain ⟨z, h6, h7, h8⟩ := ((h4'.eventually (ball_mem_nhds _ hε)).and (h9.and (nhdsWithin_le_nhds h5))).exists
        exact ⟨_, mem_image_of_mem _ ⟨h8, h7⟩, h3 ⟨h6, inv_up (tA.plate.up h7)⟩⟩
    exact fun z hz hz' => h2 (mem_image_of_mem _ ⟨hz, hz'⟩)
  have hseen : ∀ w ∈ Icc b v, ∀ z, pt z = B.run w → z ∈ seen S' B v := fun w hw z hz =>
    (seen_iff (hb.1.trans hb.2.le) hv).2 (Or.inr ⟨w, ⟨hb.1.trans hw.1, hw.2⟩, hz.symm⟩)
  have hnever : ∀ w ∈ Icc u' v, B.run w ≠ B.run s' := fun w hw h1 => by
    have h2 := hB ⟨hu0.trans hw.1, hw.2.trans hv⟩ ⟨hb.1.trans hs'.1.le, hs'.2.le.trans hv⟩ h1
    linarith [hw.1]
  have hxsB : exchange (pt (fA x')) = B.run s' := by rw [hxs, hss, N3_2.exchange_exchange]
  -- real points close to `x'`
  obtain ⟨δ₁, hδ₁, hb₁⟩ : ∃ δ₁ > 0, ∀ z ∈ ball (x' : ℂ) δ₁, exchange (pt (fA (fold z))) ∉ B.run '' Icc u' v := by
    have h1 : IsClosed (B.run '' Icc u' v) := (isCompact_Icc.image (N17_2Window.continuous_run B)).isClosed
    have h3 : Continuous fun z => exchange (pt (fA (fold z))) := ex_cont.comp (OnePoint.continuous_coe.comp (cont_fold tA.plate))
    refine Metric.eventually_nhds_iff_ball.1 (h3.continuousAt.eventually (h1.isOpen_compl.mem_nhds ?_))
    show exchange (pt (fA (fold x'))) ∉ _
    rw [fold_real, hxsB]
    rintro ⟨w, hw, h4⟩; exact hnever w hw h4
  obtain ⟨U, hU⟩ : ∃ U : Set ℂ, U = V ∩ ({z | z.im ≠ 0} ∪ ({z | 0 < z.re} ∩ ball (x' : ℂ) δ₁) ∪ {z | z.re < 0}) := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hU]
    exact hVo.inter (((isOpen_ne.preimage Complex.continuous_im).union
      ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball)).union (isOpen_lt Complex.continuous_re continuous_const))
  have hUV : ∀ z ∈ U, z ∈ V := fun z hz => by rw [hU] at hz; exact hz.1
  obtain ⟨G, L⟩ : ∃ G, Link fA fB U G := by
    refine exists_link tA.toSlit C₂.slit hq0 hqA hqT hpB' hqBT hUo ?_ (fun z hz hz' => ?_) (fun z hz hz' => hVA z (hUV z hz) hz') ?_
    · intro z hz
      rw [hU] at hz ⊢
      obtain ⟨h1, h2⟩ := hz
      refine ⟨⟨by rw [Complex.conj_re]; exact h1.1, by rw [Complex.conj_im, abs_neg]; exact h1.2⟩, ?_⟩
      rcases h2 with (h2 | h2) | h2
      · exact Or.inl (Or.inl (by show (conj z).im ≠ 0; rw [Complex.conj_im]; exact neg_ne_zero.2 h2))
      · exact Or.inl (Or.inr ⟨by show 0 < (conj z).re; rw [Complex.conj_re]; exact h2.1, ball_conj h2.2⟩)
      · exact Or.inr (by show (conj z).re < 0; rw [Complex.conj_re]; exact h2)
    · have h1 := hVb' z (hUV z hz) hz'
      refine ⟨ball_ne hyρ (hsub _ h1), fun h2 => ?_⟩
      rw [h2, ball_real, hqy, abs_lt] at h1; linarith [h1.1]
    · intro x hx h3
      rw [hU] at hx
      obtain ⟨h1, h2⟩ := hx
      obtain ⟨z, hz, h4⟩ := h3
      have h6 := hVb' _ h1 (real_mem x)
      rcases h2 with (h2 | h2) | h2
      · exact h2 (Complex.ofReal_im x)
      · have h5 := hb₁ _ h2.2
        rw [fold_real] at h5
        have h7 : 0 < x := by have := h2.1; simpa using this
        obtain ⟨w', hw', h8⟩ := bank_in ha.2.le ha.1 ht tA (fun z hz => (hfar z (hsub z hz)).1) (fun w hw => hside w (hsub _ hw)) (x := x)
          (by rw [hsl]; linarith) h6
        obtain ⟨w, hw, h9⟩ : ∃ w ∈ Icc b v, exchange (A.run w') = B.run w := by
          rcases hw'.2.eq_or_lt with e | e
          · exact ⟨v, ⟨hb.2.le, le_rfl⟩, by rw [e, htv, N3_2.exchange_exchange]⟩
          · obtain ⟨w, hw, h9⟩ := harc w' ⟨hw'.1, e⟩
            exact ⟨w, ⟨hw.1.le, hw.2.le⟩, by rw [h9, N3_2.exchange_exchange]⟩
        rw [h8, h9] at h5
        have h10 : w < u' := not_le.1 fun h11 => h5 ⟨w, ⟨h11, hw.2⟩, rfl⟩
        refine C₂.slit.disj z hz ((seen_iff hu0 hu1).2 (Or.inr ⟨w, ⟨hb.1.trans hw.1, h10.le⟩, ?_⟩))
        rw [h4, ← hex (hsub _ h6), h8, h9]
      · have h5 : x < 0 := by simpa using h2
        have h7 : 0 < (fB z).im := C₂.slit.plate.up hz
        rw [h4, real_of (tA.im_ray (show (0 : ℝ) < -1 * x by linarith)), ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_im] at h7
        exact lt_irrefl _ h7
  have hx'V : (x' : ℂ) ∈ V := hrV x' ⟨by linarith, by linarith⟩
  have hx'U : (x' : ℂ) ∈ U := by rw [hU]; exact ⟨hx'V, Or.inl (Or.inr ⟨by simpa using hx'0, mem_ball_self hδ₁⟩)⟩
  have hG₁ : G x' = ((G x').re : ℂ) := real_of (L.real x' hx'U).1
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, x₁ = (G x').re := ⟨_, rfl⟩
  rw [← hx₁] at hG₁
  have hfx₁ : pt (fB x₁) = B.run s' := by
    rw [← hG₁, (L.eq x' hx'U (real_mem x')).2, ← hex (hsub _ (hVb' _ hx'V (real_mem x')))]; exact hxsB
  have hx₁0 : x₁ ≠ 0 := fun h1 => hnever u' ⟨le_rfl, hu'.2.le⟩ (by
    rw [← hfx₁, h1, Complex.ofReal_zero, C₂.slit.tip, N17_2Chart.pt_value (hpB u' ⟨hu'.1, hu'.2.le⟩)])
  have hx₁Y : x₁ ≠ Y := fun h1 => hnever v ⟨hu'.2.le, le_rfl⟩ (by rw [← hfx₁, h1, hY, hyB]; rfl)
  -- a free point of `A` close to the tip
  obtain ⟨G₀, δ₂, hδ₂, hc₀, hG₀, hkey, hmono⟩ := near_free C₂.slit hY hyT
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = if x₁ < Y then max 0 x₁ else 0 := ⟨_, rfl⟩
  have hmY : m < Y := by
    rw [hm]; split_ifs with h1
    · exact max_lt hY0 h1
    · exact hY0
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun x : ℝ => -((fA x).re)⁻¹ := ⟨_, rfl⟩
  have hφ0 : φ 0 = -y⁻¹ := by rw [hφ]; show -((fA ((0 : ℝ) : ℂ)).re)⁻¹ = _; rw [Complex.ofReal_zero, tA.tip, Complex.ofReal_re]
  have hφc : ContinuousAt φ 0 := by
    have h1 : Continuous fun x : ℝ => fA x := tA.plate.cont.comp_continuous Complex.continuous_ofReal real_mem
    rw [hφ]
    refine ((Complex.continuous_re.comp h1).continuousAt.inv₀ ?_).neg
    show (fA ((0 : ℝ) : ℂ)).re ≠ 0
    rw [Complex.ofReal_zero, tA.tip, Complex.ofReal_re]; exact hy0
  have hyI : -y⁻¹ ∈ Ioo (-y⁻¹ - δ₂) (-y⁻¹ + δ₂) := ⟨by linarith, by linarith⟩
  have ev1 : ∀ᶠ x : ℝ in 𝓝 0, φ x ∈ Ioo (-y⁻¹ - δ₂) (-y⁻¹ + δ₂) := hφc.eventually (isOpen_Ioo.mem_nhds (by rw [hφ0]; exact hyI))
  have ev2 : ∀ᶠ x : ℝ in 𝓝 0, m < (G₀ (φ x : ℝ)).re := by
    have h1 : ContinuousAt (fun x : ℝ => (G₀ (φ x : ℝ)).re) 0 :=
      ContinuousAt.comp (g := fun v : ℝ => (G₀ v).re) (f := φ) (by rw [hφ0]; exact hc₀) hφc
    refine h1.eventually (lt_mem_nhds ?_)
    show m < (G₀ (φ 0 : ℝ)).re
    rw [hφ0, hG₀]; exact hmY
  obtain ⟨κ, hκ, hbκ⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and ev2)
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : ℝ, x₂ = -(min κ x' / 2) := ⟨_, rfl⟩
  have hmin : 0 < min κ x' := lt_min hκ hx'0
  have hx₂0 : x₂ < 0 := by linarith
  have hx₂' : -x' < x₂ := by have := min_le_right κ x'; linarith
  obtain ⟨hI, hmw⟩ := hbκ x₂ (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg hx₂0]; have := min_le_left κ x'; linarith)
  have hray : x₂ ∈ Side.left.ray := by show (0 : ℝ) < -1 * x₂; linarith
  have hfr := tA.free x₂ hray
  have hre₂ : fA x₂ = ((fA x₂).re : ℂ) := real_of (tA.im_ray hray)
  have hx₂V : (x₂ : ℂ) ∈ V := hrV x₂ ⟨by linarith, by linarith⟩
  have hx₂b := hsub _ (hVb' _ hx₂V (real_mem x₂))
  have hltY : φ x₂ < -y⁻¹ := by
    have h1 := tA.pos_pos (s := -x₂) (by linarith)
    have h2 : (0 : ℝ) < -1 * ((fA ((-1 * -x₂ : ℝ) : ℂ)).re - y) := h1
    rw [show (-1 : ℝ) * -x₂ = x₂ by ring] at h2
    rw [hφ]
    exact inv_lt_of hyρ (ball_real.1 (hre₂ ▸ hx₂b)) (by linarith)
  obtain ⟨hw1, hw2⟩ := hkey _ hI
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (G₀ (φ x₂ : ℝ)).re := ⟨_, rfl⟩
  rw [← hw] at hw1 hmw
  have hwY : w < Y := by rw [← hG₀, hw]; exact hmono hI hyI hltY
  have hx₂U : (x₂ : ℂ) ∈ U := by rw [hU]; exact ⟨hx₂V, Or.inr (by simpa using hx₂0)⟩
  have hfw : fB w = -(fA x₂)⁻¹ := by
    rw [← hw1, hw2, hφ]
    show ((-((fA x₂).re)⁻¹ : ℝ) : ℂ) = _
    rw [Complex.ofReal_neg, Complex.ofReal_inv, ← hre₂]
  have hwT : fB w ∉ seen S' B u' := fun h1 => hfr (hTT _ hx₂b (hfw ▸ h1))
  have hG₂ : G x₂ = w := by
    have h1 := real_of (L.real x₂ hx₂U).1
    have h2 : fB (G x₂) = -(fA x₂)⁻¹ := (L.eq x₂ hx₂U (real_mem x₂)).2
    refine C₂.slit.single (by rw [h1]; exact real_mem _) (real_mem w) (h2.trans hfw.symm) ?_
    rw [h2, ← hfw]; exact hwT
  have hm0 : 0 ≤ m := by rw [hm]; split_ifs; exacts [le_max_left _ _, le_rfl]
  -- the point `x₁` is before the landing point
  have hVU : V ∩ H ⊆ U := fun z hz => by rw [hU]; exact ⟨hz.1, Or.inl (Or.inl (show (0 : ℝ) < z.im from hz.2).ne')⟩
  have hclos : ∀ x : ℝ, (x : ℂ) ∈ V → (x : ℂ) ∈ U → G x ∈ closure (G '' (V ∩ H)) := fun x h1 h2 =>
    ((L.diff.continuousOn x h2).mono hVU).mem_closure_image (hVo.inter_closure ⟨h1, mem_closure_uh (real_mem x)⟩)
  obtain ⟨hx₁p, hx₁Y'⟩ := straddle C₂.tip C₂.cpt C₂.real ((strip_up _ _ _).image _ (L.diff.continuousOn.mono hVU))
    (by rintro _ ⟨z, hz, rfl⟩; exact L.up z (hVU hz) hz.2)
    (by
      rintro _ ⟨z, hz, rfl⟩ h1
      obtain ⟨w', hw', h2⟩ := C₂.image _ h1
      have h3 := (L.eq z (hVU hz) (H_sub hz.2)).2
      have h4 : pt (-(fA z)⁻¹) = B.run w' := by rw [← h3, h2]; exact N17_2Chart.pt_value (hpB w' ⟨hu'.1.trans_le hw'.1, hw'.2⟩)
      exact tA.disj z hz.2 (hTv _ (hsub _ (hVb' z hz.1 (H_sub hz.2))) (hseen w' ⟨hu'.1.le.trans hw'.1, hw'.2⟩ _ h4)))
    (x := x₁) (w := w) (hG₁ ▸ hclos x' hx'V hx'U) (hG₂ ▸ hclos x₂ hx₂V hx₂U) (hm0.trans_lt hmw) hwY hx₁0 hx₁Y
  have hlt : x₁ < w := by
    rw [hm, ite_eq_left hx₁Y'] at hmw; exact (le_max_right _ _).trans_lt hmw
  -- the turn
  have hflat := link_flat tA.toSlit C₂.slit hyρ hUo L hx₂U hx₂b hfr (by rw [hG₂, Complex.ofReal_re]; exact hwT)
  have hball : ∀ x ∈ Icc (-x') x', ball (x : ℂ) η₀ ∩ H ⊆ V ∩ H := by
    rintro x hx z ⟨hz, hz'⟩
    rw [mem_ball, Complex.dist_eq] at hz
    have h1 := (Complex.abs_re_le_norm (z - x)).trans_lt hz
    have h2 := (Complex.abs_im_le_norm (z - x)).trans_lt hz
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    exact ⟨⟨⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩, h2⟩, hz'⟩
  have hfull := turn_over hUo L.diff L.inj L.up L.real (link_lift hy0 tA.plate C₂.slit.plate hUo L) (hVo.inter isOpen_uh) (strip_up _ _ _)
    inter_subset_right hVU (p := x₂) (q := x') (by linarith) hx₂U hx'U hη0 (hball x₂ ⟨hx₂'.le, by linarith⟩) (hball x' ⟨by linarith, le_rfl⟩) hflat
    (by rw [hG₂, Complex.ofReal_re, ← hx₁]; exact hlt)
  have hfx₁' : fB x₁ = value (B.run s') := by rw [← hfx₁]; rfl
  obtain ⟨ε₂, hε₂, R₂⟩ := read_local C₂.slit.plate (C₂.bank s' ⟨hs'.1, hsu'⟩ x₁ hx₁p hfx₁')
  have := neBot_real x'
  have h5 := tendsto_nhds_unique hfull (link_read hy0 tA.plate C₂.slit.plate hUo L hk hg hx'U hε₁ hε₂
    (by simpa only [Side.sign, one_mul] using R₁) (by rw [← hx₁]; exact R₂))
  have h6 : (n : ℝ) = 1 := by
    have h7 : 2 * π * ((n : ℝ) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact absurd h8 (by positivity)
    · linarith
  exact_mod_cast h6

end IGBlueprint.Lib.N67_1Fin
