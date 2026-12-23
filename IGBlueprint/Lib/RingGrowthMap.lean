import IGBlueprint.Lib.RingGrowthFill
import IGBlueprint.Lib.N30_1Proof
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

/-!
# Ring growth: the ring map exists

Invert at a point `p` of the complement, apply Koebe's theorem for two holes, and map the two discs to the
complement of a ring by an explicit Möbius transformation. Which circle corresponds to the hull is decided by
connectedness; `w ↦ ρ / w` swaps them if necessary.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped ComplexConjugate
open IGBlueprint.Lib.N30_1FinKoebe (Ann Config Round dom)

namespace IGBlueprint.Lib.RingGrowth

/-- The automorphism of the disc which makes the circle through `x1`, `x2`, centred on the real axis, centred. -/
theorem exists_auto {x1 x2 : ℝ} (h1 : 0 < x1) (h12 : x1 < x2) (h2 : x2 < 1) :
    ∃ a ρ : ℝ, -1 < a ∧ a < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ u : ℂ,
      Complex.normSq (u - a) - ρ ^ 2 * Complex.normSq (1 - a * u) =
        (1 - ρ ^ 2 * a ^ 2) * (Complex.normSq u - (x1 + x2) * u.re + x1 * x2) := by
  set s := x1 + x2 with hs
  set P := 1 + x1 * x2 with hP
  have hsP : s < P := by
    have := mul_pos (show 0 < 1 - x1 by linarith) (show 0 < 1 - x2 by linarith)
    nlinarith
  have hs0 : 0 < s := by linarith
  obtain ⟨a, ha, haq⟩ : ∃ a ∈ Ioo (-1 : ℝ) 1, s * a ^ 2 - 2 * P * a + s = 0 := by
    have hc : ContinuousOn (fun a : ℝ => s * a ^ 2 - 2 * P * a + s) (Icc (-1) 1) := by fun_prop
    have h0 : (0 : ℝ) ∈ Ioo (s * (1 : ℝ) ^ 2 - 2 * P * 1 + s) (s * (-1 : ℝ) ^ 2 - 2 * P * (-1) + s) :=
      ⟨by nlinarith, by nlinarith⟩
    obtain ⟨a, ha, h⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1) hc h0
    exact ⟨a, ha, h⟩
  have hx1 : x1 < 1 := h12.trans h2
  have hden : ∀ x : ℝ, 0 ≤ x → x < 1 → 0 < 1 - a * x := by
    intro x hx hx'
    have : a * x ≤ 1 * x := mul_le_mul_of_nonneg_right ha.2.le hx
    linarith
  have hd1 := hden x1 h1.le hx1
  have hd2 := hden x2 (h1.trans h12).le h2
  set ρ := (x2 - a) / (1 - a * x2) with hρ
  have e2 : ρ * (1 - a * x2) = x2 - a := div_mul_cancel₀ _ hd2.ne'
  have e1 : ρ * (1 - a * x1) = -(x1 - a) := by
    have h3 : (x1 - a) * (1 - a * x2) + (x2 - a) * (1 - a * x1) = 0 := by
      have : (x1 - a) * (1 - a * x2) + (x2 - a) * (1 - a * x1) = s * a ^ 2 - 2 * P * a + s := by
        rw [hs, hP]; ring
      rw [this, haq]
    have h4 : (ρ * (1 - a * x1) + (x1 - a)) * (1 - a * x2) = 0 := by
      linear_combination (1 - a * x1) * e2 + h3
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · exact absurd h hd2.ne'
  have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
  have hρ0 : 0 < ρ := by
    have h3 : ρ * ((1 - a * x1) + (1 - a * x2)) = x2 - x1 := by linear_combination e1 + e2
    exact pos_of_mul_pos_left (h3.symm ▸ sub_pos.2 h12) (by linarith)
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one hd2]
    have := mul_pos (show 0 < 1 - x2 by linarith) (show 0 < 1 + a by linarith [ha.1])
    nlinarith
  have hk : 0 < 1 - ρ ^ 2 * a ^ 2 := by
    have h3 : ρ ^ 2 * a ^ 2 ≤ 1 * a ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0.le hρ1.le) (sq_nonneg _)
    linarith
  have q1 : (x1 - a) ^ 2 - ρ ^ 2 * (1 - a * x1) ^ 2 = 0 := by
    linear_combination (x1 - a - ρ * (1 - a * x1)) * e1
  have q2 : (x2 - a) ^ 2 - ρ ^ 2 * (1 - a * x2) ^ 2 = 0 := by
    linear_combination -(x2 - a + ρ * (1 - a * x2)) * e2
  have c1 : (1 - ρ ^ 2 * a ^ 2) * s = 2 * a * (1 - ρ ^ 2) := by
    have h3 : (x1 - x2) * ((1 - ρ ^ 2 * a ^ 2) * s - 2 * a * (1 - ρ ^ 2)) = 0 := by
      rw [hs]; linear_combination q1 - q2
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  have c2 : (1 - ρ ^ 2 * a ^ 2) * (x1 * x2) = a ^ 2 - ρ ^ 2 := by
    rw [hs] at c1
    linear_combination x1 * c1 - q1
  refine ⟨a, ρ, ha.1, ha.2, hρ0, hρ1, fun u => ?_⟩
  have c1' : (1 - ρ ^ 2 * a ^ 2) * (x1 + x2) = 2 * a * (1 - ρ ^ 2) := by rw [← hs]; exact c1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination u.re * c1' - c2

/-- A homeomorphism of `ball \ K` onto a ring which goes out at the unit circle gives a ring map. -/
theorem ringMap_of {K : Set ℂ} (hK : Hull K) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1 \ K)) (hb : BijOn h (ball 0 1 \ K) (Ann ρ 1)) :
    ∃ m f, RingMap K m f := by
  set U : Set ℂ := ball 0 1 \ K with hU
  have hUo : IsOpen U := isOpen_ball.sdiff hK.compact.isClosed
  set f := Function.invFunOn h U with hf
  have hfd : DifferentiableOn ℂ f (Ann ρ 1) := differentiableOn_inv hUo hd hb
  have hfm : MapsTo f (Ann ρ 1) U := fun w hw => hb.surjOn.mapsTo_invFunOn hw
  have hhf : ∀ w ∈ Ann ρ 1, h (f w) = w := fun w hw => hb.surjOn.rightInvOn_invFunOn hw
  have hfh : ∀ z ∈ U, f (h z) = z := fun z hz => hb.injOn.leftInvOn_invFunOn hz
  have hfbij : BijOn f (Ann ρ 1) U := by
    refine ⟨hfm, fun x hx y hy hxy => ?_, fun z hz => ⟨h z, hb.mapsTo hz, hfh z hz⟩⟩
    rw [← hhf x hx, ← hhf y hy, hxy]
  obtain ⟨rK, hrK0, hrK1, hrK⟩ := exists_radius hK.compact hK.sub
  -- preimages of compact subsets of the ring stay away from the unit circle
  have hcpt : ∀ c d : ℝ, ρ < c → d < 1 → ∃ r < 1, ∀ z ∈ U, r < ‖z‖ → ‖h z‖ < c ∨ d < ‖h z‖ := by
    intro c d hc hd1
    set C : Set ℂ := closedBall 0 d \ ball 0 c with hC
    have hCc : IsCompact C := (isCompact_closedBall (0 : ℂ) d).of_isClosed_subset
      (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
    have hCA : C ⊆ Ann ρ 1 := fun w hw =>
      ⟨hc.trans_le (not_lt.1 fun h' => hw.2 (mem_ball_zero_iff.2 h')), (mem_closedBall_zero_iff.1 hw.1).trans_lt hd1⟩
    have hfC : IsCompact (f '' C) := hCc.image_of_continuousOn (hfd.continuousOn.mono hCA)
    obtain ⟨r, hr0, hr1, hr⟩ := exists_radius hfC ((image_mono hCA).trans
      (hfm.image_subset.trans sdiff_subset))
    refine ⟨r, hr1, fun z hz hzr => ?_⟩
    by_contra hcon
    push Not at hcon
    have hzC : h z ∈ C := ⟨mem_closedBall_zero_iff.2 hcon.2, fun h' => absurd (mem_ball_zero_iff.1 h') (not_lt.2 hcon.1)⟩
    have := mem_closedBall_zero_iff.1 (hr ⟨h z, hzC, hfh z hz⟩)
    exact absurd this (not_le.2 hzr)
  -- the outer collar
  have hcol : ∀ r : ℝ, rK ≤ r → r < 1 → IsPreconnected (Ann r 1) ∧ Ann r 1 ⊆ U := by
    intro r hr hr1
    refine ⟨isPreconnected_ann (hrK0.trans hr), fun z hz => ⟨mem_ball_zero_iff.2 hz.2, fun h' => ?_⟩⟩
    have := mem_closedBall_zero_iff.1 (hrK h')
    linarith [hz.1]
  -- it goes to one of the two circles
  have hdich : (∀ t < 1, ∃ r < 1, ∀ z ∈ U, r < ‖z‖ → t < ‖h z‖) ∨
      (∀ c > ρ, ∃ r < 1, ∀ z ∈ U, r < ‖z‖ → ‖h z‖ < c) := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hA, hB⟩ := hcon
    push Not at hA hB
    obtain ⟨t, ht1, hA⟩ := hA
    obtain ⟨c, hcρ, hB⟩ := hB
    set c' := min c ((ρ + 1) / 2) with hc'
    set t' := max t ((ρ + 1) / 2) with ht'
    have hc'ρ : ρ < c' := lt_min hcρ (by linarith)
    have ht'1 : t' < 1 := max_lt ht1 (by linarith)
    have hct : c' ≤ t' := (min_le_right _ _).trans (le_max_right _ _)
    obtain ⟨r, hr1, hr⟩ := hcpt c' t' hc'ρ ht'1
    set r' := max r rK with hr'
    have hr'1 : r' < 1 := max_lt hr1 hrK1
    obtain ⟨hpre, hsub⟩ := hcol r' (le_max_right _ _) hr'1
    obtain ⟨z1, hz1, hz1r, hz1t⟩ := hA r' hr'1
    obtain ⟨z2, hz2, hz2r, hz2c⟩ := hB r' hr'1
    have hz1A : z1 ∈ Ann r' 1 := ⟨hz1r, mem_ball_zero_iff.1 hz1.1⟩
    have hz2A : z2 ∈ Ann r' 1 := ⟨hz2r, mem_ball_zero_iff.1 hz2.1⟩
    have hcn : ContinuousOn (fun z => ‖h z‖) (Ann r' 1) := (hd.continuousOn.mono hsub).norm
    have h1 : ‖h z1‖ < c' := by
      rcases hr z1 hz1 ((le_max_left _ _).trans_lt hz1r) with h' | h'
      · exact h'
      · exact absurd h' (not_lt.2 (hz1t.trans (le_max_left _ _)))
    have h2 : t' < ‖h z2‖ := by
      rcases hr z2 hz2 ((le_max_left _ _).trans_lt hz2r) with h' | h'
      · exact absurd h' (not_lt.2 ((min_le_left _ _).trans hz2c))
      · exact h'
    obtain ⟨z, hz, hzv⟩ := hpre.intermediate_value hz1A hz2A hcn
      (show c' ∈ Icc ‖h z1‖ ‖h z2‖ from ⟨h1.le, hct.trans h2.le⟩)
    have hzv' : ‖h z‖ = c' := hzv
    rcases hr z (hsub hz) ((le_max_left _ _).trans_lt hz.1) with h' | h'
    · exact absurd h' (by rw [hzv']; exact lt_irrefl _)
    · exact absurd h' (by rw [hzv']; exact not_lt.2 hct)
  -- the case in which it goes out
  have main : ∀ (g k : ℂ → ℂ), DifferentiableOn ℂ k (Ann ρ 1) → BijOn k (Ann ρ 1) U →
      (∀ z ∈ U, k (g z) = z) → (∀ w ∈ Ann ρ 1, g (k w) = w) → MapsTo g U (Ann ρ 1) →
      (∀ t < 1, ∃ r < 1, ∀ z ∈ U, r < ‖z‖ → t < ‖g z‖) → ∃ m f, RingMap K m f := by
    intro g k hkd hkb hkg hgk hgm hA
    have hm : Real.exp (-(-Real.log ρ)) = ρ := by rw [neg_neg, Real.exp_log hρ0]
    refine ⟨-Real.log ρ, k, ?_, ?_, ?_, ?_, ?_⟩
    · exact neg_pos.2 (Real.log_neg hρ0 hρ1)
    · rwa [hm]
    · rwa [hm]
    · intro ε hε
      rw [hm]
      obtain ⟨r0, hr01, hr02⟩ : ∃ r0, max rK (max (1 - ε) 0) < r0 ∧ r0 < 1 :=
        exists_between (max_lt hrK1 (max_lt (by linarith) one_pos))
      have hrKr : rK < r0 := (le_max_left _ _).trans_lt hr01
      have h00 : 0 ≤ r0 := hrK0.trans hrKr.le
      set S : Set ℂ := sphere (0 : ℂ) r0 with hS
      have hSU : S ⊆ U := fun z hz => by
        rw [hS, mem_sphere_zero_iff_norm] at hz
        refine ⟨mem_ball_zero_iff.2 (hz.symm ▸ hr02), fun h' => ?_⟩
        have := mem_closedBall_zero_iff.1 (hrK h')
        linarith
      have hgc : ContinuousOn g U := by
        have : DifferentiableOn ℂ (Function.invFunOn k (Ann ρ 1)) U := differentiableOn_inv (isOpen_ann _ _) hkd hkb
        refine this.continuousOn.congr fun z hz => ?_
        have h1 := hkb.surjOn.mapsTo_invFunOn hz
        have h2 := hkb.surjOn.rightInvOn_invFunOn hz
        have h3 := hgk _ h1
        rwa [h2] at h3
      have hSne : S.Nonempty := ⟨(r0 : ℂ), by
        rw [hS, mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg h00]⟩
      obtain ⟨z0, hz0, hmax⟩ := (isCompact_sphere (0 : ℂ) r0).exists_isMaxOn hSne (hgc.mono hSU).norm
      set t0 := max ‖g z0‖ ρ with ht0
      have ht01 : t0 < 1 := max_lt (hgm (hSU hz0)).2 hρ1
      refine ⟨t0, ht01, fun w hw hwt => ?_⟩
      -- the part of the ring near the unit circle goes to the outer collar
      have hwA : w ∈ Ann t0 1 := ⟨hwt, hw.2⟩
      have hAsub : Ann t0 1 ⊆ Ann ρ 1 := fun v hv => ⟨(le_max_right _ _).trans_lt hv.1, hv.2⟩
      have himg : IsPreconnected (k '' Ann t0 1) :=
        (isPreconnected_ann ((hρ0.le).trans (le_max_right _ _))).image _ (hkd.continuousOn.mono hAsub)
      have hdisj : ∀ z ∈ k '' Ann t0 1, ‖z‖ ≠ r0 := by
        rintro _ ⟨v, hv, rfl⟩ h'
        have h1 := hmax (show k v ∈ S from mem_sphere_zero_iff_norm.2 h')
        change ‖g (k v)‖ ≤ ‖g z0‖ at h1
        rw [hgk v (hAsub hv)] at h1
        exact absurd hv.1 (not_lt.2 (h1.trans (le_max_left _ _)))
      -- it meets the collar
      have hmeet : ∃ z ∈ k '' Ann t0 1, r0 < ‖z‖ := by
        obtain ⟨r1, hr11, hr1⟩ := hA t0 ht01
        obtain ⟨y, hy1, hy2⟩ : ∃ y, max r1 r0 < y ∧ y < 1 := exists_between (max_lt hr11 hr02)
        have hy0 : 0 ≤ y := h00.trans ((le_max_right _ _).trans hy1.le)
        have hyn : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy0]
        have hyU : (y : ℂ) ∈ U := by
          refine ⟨mem_ball_zero_iff.2 (hyn.symm ▸ hy2), fun h' => ?_⟩
          have := mem_closedBall_zero_iff.1 (hrK h')
          rw [hyn] at this
          exact absurd (hrKr.trans ((le_max_right _ _).trans_lt hy1)) (not_lt.2 this)
        have h1 := hr1 _ hyU (by rw [hyn]; exact (le_max_left _ _).trans_lt hy1)
        refine ⟨y, ⟨g y, ⟨h1, (hgm hyU).2⟩, hkg _ hyU⟩, ?_⟩
        rw [hyn]
        exact (le_max_right _ _).trans_lt hy1
      obtain ⟨z1, hz1, hz1r⟩ := hmeet
      have hkw : r0 < ‖k w‖ := by
        by_contra hcon
        push Not at hcon
        obtain ⟨z, hz, hzv⟩ := himg.intermediate_value (mem_image_of_mem k hwA) hz1
          continuous_norm.continuousOn (show r0 ∈ Icc ‖k w‖ ‖z1‖ from ⟨hcon, hz1r.le⟩)
        exact hdisj z hz hzv
      linarith [(le_max_left (1 - ε) 0).trans (le_max_right rK _), hr01]
    · intro ρ' hρ'
      obtain ⟨r, hr1, hr⟩ := hA ρ' hρ'
      refine ⟨max r 0, max_lt hr1 one_pos, fun w hw hwr => ?_⟩
      rw [hm] at hw
      have h1 := hr _ (hkb.mapsTo hw) ((le_max_left _ _).trans_lt hwr)
      rwa [hgk w hw] at h1
  rcases hdich with hA | hB
  · exact main h f hfd hfbij hfh hhf hb.mapsTo hA
  · set σ : ℂ → ℂ := fun w => (ρ : ℂ) / w with hσ
    have hn0 : ∀ w ∈ Ann ρ 1, w ≠ 0 := fun w hw => norm_pos_iff.1 (hρ0.trans hw.1)
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
    have hσn : ∀ w : ℂ, ‖σ w‖ = ρ / ‖w‖ := fun w => by
      rw [hσ, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have hσm : MapsTo σ (Ann ρ 1) (Ann ρ 1) := by
      intro w hw
      have hw0 := hρ0.trans hw.1
      refine ⟨?_, ?_⟩
      · rw [hσn, lt_div_iff₀ hw0]
        exact mul_lt_of_lt_one_right hρ0 hw.2
      · rw [hσn, div_lt_one hw0]
        exact hw.1
    have hσσ : ∀ w : ℂ, w ≠ 0 → σ (σ w) = w := fun w hw => by
      simp only [hσ]
      field_simp
    have hσd : DifferentiableOn ℂ σ (Ann ρ 1) := (differentiableOn_const _).div differentiableOn_id hn0
    refine main (σ ∘ h) (f ∘ σ) (hfd.comp hσd hσm) ?_ ?_ ?_ (hσm.comp hb.mapsTo) ?_
    · refine hfbij.comp ⟨hσm, fun x hx y hy hxy => ?_, fun w hw => ⟨σ w, hσm hw, hσσ w (hn0 w hw)⟩⟩
      rw [← hσσ x (hn0 x hx), ← hσσ y (hn0 y hy), hxy]
    · intro z hz
      show f (σ (σ (h z))) = z
      rw [hσσ _ (hn0 _ (hb.mapsTo hz)), hfh z hz]
    · intro w hw
      show σ (h (f (σ w))) = w
      rw [hhf _ (hσm hw), hσσ w (hn0 w hw)]
    · intro t ht
      set t' := max t ρ with ht'
      have ht'1 : t' < 1 := max_lt ht hρ1
      have ht'0 : 0 < t' := hρ0.trans_le (le_max_right _ _)
      set c := (ρ / t' + ρ) / 2 with hc
      have h1 : ρ < ρ / t' := by
        rw [lt_div_iff₀ ht'0]
        exact mul_lt_of_lt_one_right hρ0 ht'1
      obtain ⟨r, hr1, hr⟩ := hB c (by rw [hc]; linarith)
      refine ⟨r, hr1, fun z hz hzr => (le_max_left t ρ).trans_lt ?_⟩
      show t' < ‖σ (h z)‖
      have h2 := hr z hz hzr
      have h3 : 0 < ‖h z‖ := hρ0.trans (hb.mapsTo hz).1
      rw [hσn, lt_div_iff₀ h3]
      have h4 : ‖h z‖ < ρ / t' := h2.trans (by rw [hc]; linarith)
      rw [lt_div_iff₀ ht'0] at h4
      linarith

theorem goalMap : GoalMap := by
  intro K hK
  set U : Set ℂ := ball 0 1 \ K with hU
  have hUo : IsOpen U := isOpen_ball.sdiff hK.compact.isClosed
  obtain ⟨p, hp⟩ := hK.compl.nonempty
  have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.1 hp.1
  set T : ℂ → ℂ := fun z => (z - p)⁻¹ with hT
  have hTinj : Function.Injective T := fun x y h => sub_left_injective (inv_injective h)
  have hTK : ∀ z ∈ K, z - p ≠ 0 := fun z hz h => hp.2 (sub_eq_zero.1 h ▸ hz)
  set k : ℝ := 1 - ‖p‖ ^ 2 with hk
  have hk0 : 0 < k := by
    have := pow_lt_one₀ (norm_nonneg p) hp1 two_ne_zero
    linarith
  set c0 : ℂ := conj p / (k : ℂ) with hc0
  set K1 : Set ℂ := T '' K with hK1
  set K2 : Set ℂ := closedBall c0 (1 / k) with hK2
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
  -- the second hole is the image of the outside of the disc
  have hmem2 : ∀ w : ℂ, w ∈ K2 ↔ ‖w‖ ≤ ‖1 + p * w‖ := by
    intro w
    have key : Complex.normSq (w - c0) - (1 / k) ^ 2 = (Complex.normSq w - Complex.normSq (1 + p * w)) / k := by
      have e : c0 = ((k⁻¹ : ℝ) : ℂ) * conj p := by
        rw [hc0, Complex.ofReal_inv, div_eq_inv_mul]
      have hk' : k = 1 - (p.re * p.re + p.im * p.im) := by
        rw [hk, Complex.sq_norm, Complex.normSq_apply]
      rw [e, eq_div_iff hk0.ne']
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      field_simp
      rw [hk']
      ring
    rw [hK2, mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      ← sq_le_sq₀ (norm_nonneg w) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      ← sub_nonpos, key, div_le_iff₀ hk0, zero_mul, sub_nonpos]
  have hTmem : ∀ w : ℂ, w ≠ 0 → ‖w‖ * ‖p + w⁻¹‖ = ‖1 + p * w‖ := by
    intro w hw
    rw [← norm_mul]
    congr 1
    field_simp
    ring
  have hTT : ∀ w : ℂ, w ≠ 0 → T (p + w⁻¹) = w := fun w hw => by
    simp only [hT, add_sub_cancel_left, inv_inv]
  have hdom : (K1 ∪ K2)ᶜ = T '' (U \ {p}) := by
    ext w
    constructor
    · intro hw
      rw [mem_compl_iff, mem_union, not_or, hmem2, not_le] at hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        simp at hw
        linarith [hw.2]
      have h1 : ‖p + w⁻¹‖ < 1 := by
        have := hw.2
        rw [← hTmem w hw0] at this
        exact (mul_lt_iff_lt_one_right (norm_pos_iff.2 hw0)).1 this
      refine ⟨p + w⁻¹, ⟨⟨mem_ball_zero_iff.2 h1, fun h => hw.1 ⟨_, h, hTT w hw0⟩⟩, fun h => ?_⟩, hTT w hw0⟩
      rw [mem_singleton_iff] at h
      exact inv_ne_zero hw0 (by simpa using h)
    · rintro ⟨z, ⟨hz, hzp⟩, rfl⟩
      have hzp' : z - p ≠ 0 := sub_ne_zero.2 hzp
      have hw0 : T z ≠ 0 := inv_ne_zero hzp'
      have hzz : p + (T z)⁻¹ = z := by
        simp only [hT, inv_inv, add_sub_cancel]
      rw [mem_compl_iff, mem_union, not_or, hmem2, not_le]
      refine ⟨fun ⟨y, hy, h⟩ => hz.2 (hTinj h ▸ hy), ?_⟩
      rw [← hTmem _ hw0, hzz]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 hw0) (mem_ball_zero_iff.1 hz.1)
  have hTc : ContinuousOn T {p}ᶜ := (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 hz
  have hTcK : ContinuousOn T K := hTc.mono fun z hz h => hp.2 (mem_singleton_iff.1 h ▸ hz)
  -- punctured domain
  have hUp : IsConnected (U \ {p}) := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo p hp
    refine ⟨?_, InteractingSLE.isPreconnected_diff_singleton_of_ball_subset hK.compl.isPreconnected hr hball⟩
    refine ⟨p + (r / 2 : ℝ), hball ?_, fun h => ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero] at h
      linarith
  set KK : Fin 2 → Set ℂ := ![K1, K2] with hKK
  have hUn : (⋃ j, KK j) = K1 ∪ K2 := by
    ext w
    simp [hKK, Fin.exists_fin_two]
  have hDom : dom KK = T '' (U \ {p}) := by rw [dom, hUn, hdom]
  have hd12 : Disjoint K1 K2 := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ h2
    have hw0 : T z ≠ 0 := inv_ne_zero (hTK z hz)
    have hzz : p + (T z)⁻¹ = z := by simp only [hT, inv_inv, add_sub_cancel]
    rw [hmem2, ← hTmem _ hw0, hzz] at h2
    exact absurd h2 (not_le.2 (mul_lt_of_lt_one_right (norm_pos_iff.2 hw0) (mem_ball_zero_iff.1 (hK.sub hz))))
  have hcfg : Config KK := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact hK.compact.image_of_continuousOn hTcK
      · exact isCompact_closedBall _ _
    · intro j
      fin_cases j
      · exact hK.conn.image _ hTcK
      · exact (convex_closedBall _ _).isConnected (nonempty_closedBall.2 (by positivity))
    · intro j
      fin_cases j
      · exact hK.nt.image hTinj
      · have h1 : (0 : ℝ) < 1 / k := by positivity
        refine ⟨c0, mem_closedBall_self h1.le, c0 + (1 / k : ℝ), ?_, ?_⟩
        · show c0 + (1 / k : ℝ) ∈ closedBall c0 (1 / k)
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg h1.le]
        · rw [Ne, left_eq_add, Complex.ofReal_eq_zero]
          exact h1.ne'
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd12
      · exact hd12.symm
      · exact absurd rfl hij
    · rw [hDom]
      exact hUp.image _ (hTc.mono fun z hz => hz.2)
  obtain ⟨c, r, F, hr, hdisj, hFd, hFb, hFi⟩ := IGBlueprint.Lib.N30_1Proof.koebe 2 KK hcfg
  -- normalize the two discs
  set d : ℂ := c 1 - c 0 with hd
  have hdd : r 0 + r 1 < ‖d‖ := by
    have h := hdisj 0 1 (by decide)
    have h' := (disjoint_closedBall_closedBall_iff (hr 0).le (hr 1).le).1 h
    rwa [dist_eq_norm, norm_sub_rev] at h'
  have hr0 := hr 0
  have hr1 := hr 1
  have hdn : 0 < ‖d‖ := by linarith
  have hd0 : d ≠ 0 := norm_pos_iff.1 hdn
  set x1 : ℝ := r 1 / (‖d‖ + r 0) with hx1
  set x2 : ℝ := r 1 / (‖d‖ - r 0) with hx2
  have hm1 : (0 : ℝ) < ‖d‖ - r 0 := by linarith
  have hp1' : (0 : ℝ) < ‖d‖ + r 0 := by linarith
  have h01 : 0 < x1 := div_pos hr1 hp1'
  have h12 : x1 < x2 := div_lt_div_of_pos_left hr1 hm1 (by linarith)
  have h21 : x2 < 1 := (div_lt_one hm1).2 (by linarith)
  obtain ⟨a, ρ, ha1, ha2, hρ0, hρ1, hid⟩ := exists_auto h01 h12 h21
  set e : ℂ := -(d / (‖d‖ : ℂ)) * (r 1 : ℂ) with he
  have hdnc : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdn.ne'
  have hr1c : (r 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr1.ne'
  have he0 : e ≠ 0 := mul_ne_zero (neg_ne_zero.2 (div_ne_zero hd0 hdnc)) hr1c
  have hen : ‖e‖ = r 1 := by
    rw [he, norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr1.le,
      Real.norm_of_nonneg hdn.le, div_self hdn.ne', one_mul]
  set q : ℂ → ℂ := fun w => e / (w - c 1) with hq
  -- the two discs in the new coordinate
  have hin1 : ∀ w, w ≠ c 1 → (‖q w‖ < 1 ↔ w ∉ closedBall (c 1) (r 1)) := by
    intro w hw
    have h : 0 < ‖w - c 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
    rw [hq, norm_div, hen, div_lt_one h, mem_closedBall, dist_eq_norm, not_le]
  set Q : ℂ → ℝ := fun u => Complex.normSq u - (x1 + x2) * u.re + x1 * x2 with hQ
  have hin0 : ∀ w, w ≠ c 1 → (0 < Q (q w) ↔ w ∉ closedBall (c 0) (r 0)) := by
    intro w hw
    set u := q w with hu
    have hu0 : u ≠ 0 := div_ne_zero he0 (sub_ne_zero.2 hw)
    have h1 : w - c 0 = d / (‖d‖ : ℂ) * (((‖d‖ : ℂ) * u - r 1) / u) := by
      have h2 : w - c 1 = e / u := by
        rw [hu, hq]
        field_simp
      have h3 : w - c 0 = (w - c 1) + d := by rw [hd]; ring
      rw [h3, h2, he]
      field_simp
      ring
    have h4 : ‖w - c 0‖ = ‖(‖d‖ : ℂ) * u - r 1‖ / ‖u‖ := by
      rw [h1, norm_mul, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hdn.le, div_self hdn.ne', one_mul]
    have h5 : Complex.normSq ((‖d‖ : ℂ) * u - r 1) - (r 0) ^ 2 * Complex.normSq u =
        (‖d‖ ^ 2 - r 0 ^ 2) * Q u := by
      have e1 : (‖d‖ ^ 2 - r 0 ^ 2) * (x1 + x2) = 2 * ‖d‖ * r 1 := by
        rw [hx1, hx2]
        field_simp
        ring
      have e2 : (‖d‖ ^ 2 - r 0 ^ 2) * (x1 * x2) = r 1 ^ 2 := by
        rw [hx1, hx2]
        field_simp
        ring
      have e3 : Complex.normSq ((‖d‖ : ℂ) * u - r 1) =
          ‖d‖ ^ 2 * Complex.normSq u - 2 * ‖d‖ * r 1 * u.re + r 1 ^ 2 := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [e3, hQ]
      linear_combination u.re * e1 - e2
    have hk' : 0 < ‖d‖ ^ 2 - r 0 ^ 2 := by
      have := mul_pos hm1 hp1'
      nlinarith
    rw [mem_closedBall, dist_eq_norm, not_le, h4, lt_div_iff₀ (norm_pos_iff.2 hu0),
      ← sq_lt_sq₀ (by positivity) (norm_nonneg _), mul_pow, Complex.sq_norm, Complex.sq_norm, ← sub_pos (b := _ * _),
      h5, mul_pos_iff_of_pos_left hk']
  -- the automorphism
  set φ : ℂ → ℂ := fun u => (u - a) / (1 - a * u) with hφ
  have han : ‖(a : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨ha1, ha2⟩
  have hden : ∀ u : ℂ, ‖u‖ < 1 → 1 - (a : ℂ) * u ≠ 0 := by
    intro u hu h
    have h1 : ‖(a : ℂ) * u‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul] at h1
    exact absurd h1 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) han hu.le).ne
  have ha2' : 0 < 1 - a ^ 2 := by nlinarith
  have hcirc : ∀ u : ℂ, Complex.normSq (u - a) - Complex.normSq (1 - a * u) =
      (1 - a ^ 2) * (Complex.normSq u - 1) := by
    intro u
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hk2 : 0 < 1 - ρ ^ 2 * a ^ 2 := by
    have h3 : ρ ^ 2 * a ^ 2 ≤ 1 * a ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0.le hρ1.le) (sq_nonneg _)
    linarith
  have hφ1 : ∀ u : ℂ, 1 - (a : ℂ) * u ≠ 0 → (‖φ u‖ < 1 ↔ ‖u‖ < 1) := by
    intro u hu
    have hp : 0 < ‖1 - (a : ℂ) * u‖ := norm_pos_iff.2 hu
    have h1 : ‖φ u‖ < 1 ↔ Complex.normSq (u - a) < Complex.normSq (1 - a * u) := by
      rw [hφ, norm_div, div_lt_one hp, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
        Complex.sq_norm]
    have h2 : ‖u‖ < 1 ↔ Complex.normSq u < 1 := by
      rw [← sq_lt_sq₀ (norm_nonneg u) zero_le_one, Complex.sq_norm, one_pow]
    rw [h1, h2, ← sub_neg, hcirc, ← sub_neg (a := Complex.normSq u)]
    exact ⟨fun h => neg_of_mul_neg_right h ha2'.le, fun h => mul_neg_of_pos_of_neg ha2' h⟩
  have hφ0 : ∀ u : ℂ, 1 - (a : ℂ) * u ≠ 0 → (ρ < ‖φ u‖ ↔ 0 < Q u) := by
    intro u hu
    have hp : 0 < ‖1 - (a : ℂ) * u‖ := norm_pos_iff.2 hu
    rw [hφ, norm_div, lt_div_iff₀ hp, ← sq_lt_sq₀ (by positivity) (norm_nonneg _), mul_pow, Complex.sq_norm,
      Complex.sq_norm, ← sub_pos, hid u, mul_pos_iff_of_pos_left hk2]
  have hφinj : ∀ u v : ℂ, 1 - (a : ℂ) * u ≠ 0 → 1 - (a : ℂ) * v ≠ 0 → φ u = φ v → u = v := by
    intro u v hu hv h
    simp only [hφ] at h
    rw [div_eq_div_iff hu hv] at h
    have h1 : (u - v) * (1 - (a : ℂ) ^ 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact sub_eq_zero.1 h2
    · refine absurd h2 ?_
      have : (1 - (a : ℂ) ^ 2) = ((1 - a ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact Complex.ofReal_ne_zero.2 ha2'.ne'
  -- the composed map
  set g : ℂ → ℂ := fun z => F (T z) with hg
  have hgD : ∀ z ∈ U \ {p}, T z ∈ dom KK := fun z hz => hDom ▸ mem_image_of_mem T hz
  have hgim : ∀ z ∈ U \ {p}, g z ∉ closedBall (c 0) (r 0) ∧ g z ∉ closedBall (c 1) (r 1) := by
    intro z hz
    have h := hFb.mapsTo (hgD z hz)
    rw [dom, mem_compl_iff, mem_iUnion, not_exists] at h
    exact ⟨h 0, h 1⟩
  have hgc1 : ∀ z ∈ U \ {p}, g z ≠ c 1 := fun z hz h =>
    (hgim z hz).2 (by rw [h]; exact mem_closedBall_self hr1.le)
  have hqn : ∀ z ∈ U \ {p}, ‖q (g z)‖ < 1 := fun z hz => (hin1 _ (hgc1 z hz)).2 (hgim z hz).2
  set h : ℂ → ℂ := Function.update (fun z => φ (q (g z))) p (-a) with hh
  have hhne : ∀ z, z ≠ p → h z = φ (q (g z)) := fun z hz => by rw [hh, Function.update_of_ne hz]
  have hhp : h p = -a := by rw [hh, Function.update_self]
  have hφ00 : φ 0 = -a := by simp [hφ]
  have hUpo : IsOpen (U \ {p}) := hUo.sdiff isClosed_singleton
  have hhdp : DifferentiableOn ℂ h (U \ {p}) := by
    have h1 : DifferentiableOn ℂ g (U \ {p}) := by
      refine hFd.comp ?_ hgD
      exact (differentiableOn_id.sub_const p).inv fun z hz => sub_ne_zero.2 hz.2
    have h2 : DifferentiableOn ℂ (fun z => q (g z)) (U \ {p}) :=
      (differentiableOn_const e).div (h1.sub_const _) fun z hz => sub_ne_zero.2 (hgc1 z hz)
    have h3 : DifferentiableOn ℂ (fun z => φ (q (g z))) (U \ {p}) :=
      (h2.sub_const _).div ((differentiableOn_const _).sub (h2.const_mul _)) fun z hz => hden _ (hqn z hz)
    exact h3.congr fun z hz => hhne z hz.2
  have hhcp : ContinuousAt h p := by
    rw [hh, continuousAt_update_same]
    have hTt : Tendsto T (𝓝[≠] p) (Bornology.cobounded ℂ) := by
      have h1 : Tendsto (fun z => z - p) (𝓝[≠] p) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun z : ℂ => z - p) (𝓝 p) (𝓝 (p - p)) := (continuous_id.sub continuous_const).tendsto _
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.2 hz
      exact Filter.tendsto_inv₀_nhdsNE_zero.comp h1
    have h2 : Tendsto (fun z => g z - c 1) (𝓝[≠] p) (Bornology.cobounded ℂ) := by
      have := (hFi.comp hTt)
      rw [← tendsto_norm_atTop_iff_cobounded] at this ⊢
      refine tendsto_atTop_mono (fun z => ?_) (this.atTop_add (tendsto_const_nhds (x := -‖c 1‖)))
      have h3 := norm_sub_norm_le (g z) (c 1)
      simpa [hg, sub_eq_add_neg] using h3
    have h3 : Tendsto (fun z => q (g z)) (𝓝[≠] p) (𝓝 0) := by
      have h4 := (Filter.tendsto_inv₀_cobounded.comp h2).const_mul e
      rw [mul_zero] at h4
      exact h4.congr fun z => by simp [hq, div_eq_mul_inv]
    have h5 : ContinuousAt φ 0 := by
      refine (continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
      simp
    have h6 := h5.tendsto.comp h3
    rw [hφ00] at h6
    exact h6
  have hhd : DifferentiableOn ℂ h U :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hUo.mem_nhds hp)).1 ⟨hhdp, hhcp⟩
  have hhb : BijOn h U (Ann ρ 1) := by
    have hat : ρ < ‖-(a : ℂ)‖ ∧ ‖-(a : ℂ)‖ < 1 := by
      refine ⟨?_, by rwa [norm_neg]⟩
      have h1 := (hφ0 0 (by simp)).2 (by
        have : Q 0 = x1 * x2 := by simp [hQ]
        rw [this]
        exact mul_pos h01 (h01.trans h12))
      rwa [hφ00] at h1
    have hq0 : ∀ z ∈ U \ {p}, q (g z) ≠ 0 := fun z hz => div_ne_zero he0 (sub_ne_zero.2 (hgc1 z hz))
    have hne : ∀ z ∈ U \ {p}, h z ≠ -a := by
      intro z hz h'
      rw [hhne z hz.2, ← hφ00] at h'
      exact hq0 z hz (hφinj _ _ (hden _ (hqn z hz)) (by simp) h')
    refine ⟨fun z hz => ?_, fun z1 hz1 z2 hz2 h12' => ?_, fun v hv => ?_⟩
    · rcases eq_or_ne z p with rfl | hzp
      · rw [hhp]; exact hat
      · have hz' : z ∈ U \ {p} := ⟨hz, hzp⟩
        rw [hhne z hzp]
        exact ⟨(hφ0 _ (hden _ (hqn z hz'))).2 ((hin0 _ (hgc1 z hz')).2 (hgim z hz').1),
          (hφ1 _ (hden _ (hqn z hz'))).2 (hqn z hz')⟩
    · rcases eq_or_ne z1 p with h1 | h1 <;> rcases eq_or_ne z2 p with h2 | h2
      · rw [h1, h2]
      · rw [h1, hhp] at h12'
        exact absurd h12'.symm (hne z2 ⟨hz2, h2⟩)
      · rw [h2, hhp] at h12'
        exact absurd h12' (hne z1 ⟨hz1, h1⟩)
      · have hz1' : z1 ∈ U \ {p} := ⟨hz1, h1⟩
        have hz2' : z2 ∈ U \ {p} := ⟨hz2, h2⟩
        rw [hhne z1 h1, hhne z2 h2] at h12'
        have h3 := hφinj _ _ (hden _ (hqn z1 hz1')) (hden _ (hqn z2 hz2')) h12'
        simp only [hq] at h3
        have h4 : g z1 = g z2 := by
          rw [div_eq_div_iff (sub_ne_zero.2 (hgc1 z1 hz1')) (sub_ne_zero.2 (hgc1 z2 hz2'))] at h3
          exact (sub_left_inj.1 (mul_left_cancel₀ he0 h3)).symm
        exact hTinj (hFb.injOn (hgD z1 hz1') (hgD z2 hz2') h4)
    · rcases eq_or_ne v (-a) with rfl | hva
      · exact ⟨p, hp, hhp⟩
      set u : ℂ := (v + a) / (1 + a * v) with hu
      have hv1 : 1 + (a : ℂ) * v ≠ 0 := by
        intro h'
        have h1 : ‖(a : ℂ) * v‖ = 1 := by
          rw [← norm_one (α := ℂ), ← norm_neg (1 : ℂ)]
          congr 1
          linear_combination h'
        rw [norm_mul] at h1
        exact absurd h1 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) han hv.2.le).ne
      have hv1' : 1 + v * (a : ℂ) ≠ 0 := by rwa [mul_comm]
      have h1a : (1 - (a : ℂ) ^ 2) ≠ 0 := by
        have : (1 - (a : ℂ) ^ 2) = ((1 - a ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this]
        exact Complex.ofReal_ne_zero.2 ha2'.ne'
      have hau : 1 - (a : ℂ) * u = (1 - (a : ℂ) ^ 2) / (1 + a * v) := by
        rw [hu]
        field_simp
        ring
      have hau0 : 1 - (a : ℂ) * u ≠ 0 := by
        rw [hau]
        exact div_ne_zero h1a hv1
      have hφu : φ u = v := by
        have h2 : u - a = v * (1 - (a : ℂ) ^ 2) / (1 + a * v) := by
          rw [hu]
          field_simp
          ring
        simp only [hφ]
        rw [h2, hau]
        field_simp
      have hun : ‖u‖ < 1 := (hφ1 u hau0).1 (hφu.symm ▸ hv.2)
      have hQu : 0 < Q u := (hφ0 u hau0).1 (hφu.symm ▸ hv.1)
      have hu0 : u ≠ 0 := by
        intro h'
        exact hva (by rw [← hφu, h', hφ00])
      set w : ℂ := c 1 + e / u with hw
      have hw1 : w ≠ c 1 := by
        rw [hw, Ne, add_eq_left]
        exact div_ne_zero he0 hu0
      have hqw : q w = u := by
        simp only [hq, hw, add_sub_cancel_left]
        field_simp
      have hwD : w ∈ dom fun j => closedBall (c j) (r j) := by
        rw [dom, mem_compl_iff, mem_iUnion, not_exists]
        refine Fin.forall_fin_two.2 ⟨(hin0 w hw1).1 (hqw.symm ▸ hQu), (hin1 w hw1).1 (hqw.symm ▸ hun)⟩
      obtain ⟨x, hx, hxw⟩ := hFb.surjOn hwD
      rw [hDom] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      refine ⟨z, hz.1, ?_⟩
      rw [hhne z hz.2]
      change φ (q (F (T z))) = v
      rw [hxw, hqw, hφu]
  exact ringMap_of hK hρ0 hρ1 hhd hhb

end IGBlueprint.Lib.RingGrowth
