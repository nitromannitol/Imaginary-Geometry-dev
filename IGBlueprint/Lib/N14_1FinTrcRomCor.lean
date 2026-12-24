import IGBlueprint.Lib.N14_1FinTrcRomScn
import IGBlueprint.Lib.N14_1FinTrcRomHar
import IGBlueprint.Lib.N14_1FinTrcRomTrl

/-!
# Node 14.1, room at a tip: the room in a scene

**`core`**: for every scene there are numbers `δ, ρ, M` such that behind every slit which fits there is a trail with the buffer `δ` in the three patches; the
points of the real line whose images are off the box part are not nearer than `ρ b`, and on both sides of the chart there is a point with an image in the slab
which is not farther than `M b`. Here `b` is the scale of the trail.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N10_7Fin (Zp)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- A stretch on which a function is strictly between its values at the two ends. -/
theorem between {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (h : f a < f b) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ f s = f a ∧ f t = f b ∧ ∀ x ∈ Ioo s t, f x ∈ Ioo (f a) (f b) := by
  set T : Set ℝ := Icc a b ∩ f ⁻¹' Ici (f b)
  have hT : IsClosed T := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hTb : BddBelow T := ⟨a, fun x hx => hx.1.1⟩
  have ht := hT.csInf_mem ⟨b, ⟨hab, le_rfl⟩, le_refl (f b)⟩ hTb
  set t := sInf T
  have hat : a < t := lt_of_le_of_ne ht.1.1 fun e => absurd (show f b ≤ f t from ht.2) (by rw [← e]; exact not_le.2 h)
  have hlt : ∀ x, a ≤ x → x < t → f x < f b := fun x h1 h2 => by
    by_contra hn
    exact absurd (csInf_le hTb ⟨⟨h1, h2.le.trans ht.1.2⟩, not_lt.1 hn⟩) (not_le.2 h2)
  have hs1 : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.1.2
  have et : f t = f b := by
    refine le_antisymm ?_ ht.2
    have hc : ContinuousWithinAt f (Ico a t) t := (hf t ⟨hat.le, ht.1.2⟩).mono fun x hx => hs1 ⟨hx.1, hx.2.le⟩
    have hcl : t ∈ closure (Ico a t) := by rw [closure_Ico hat.ne]; exact ⟨hat.le, le_rfl⟩
    exact isClosed_Iic.closure_subset (hc.mem_closure (t := Iic (f b)) hcl fun x hx => (hlt x hx.1 hx.2).le)
  set S : Set ℝ := Icc a t ∩ f ⁻¹' Iic (f a)
  have hS : IsClosed S := (hf.mono hs1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSb : BddAbove S := ⟨t, fun x hx => hx.1.2⟩
  have hs := hS.csSup_mem ⟨a, ⟨le_rfl, hat.le⟩, le_refl (f a)⟩ hSb
  set s := sSup S
  have hst : s < t := lt_of_le_of_ne hs.1.2 fun e => absurd (show f s ≤ f a from hs.2) (by rw [e, et]; exact not_le.2 h)
  have hgt : ∀ x, s < x → x ≤ t → f a < f x := fun x h1 h2 => by
    by_contra hn
    exact absurd (le_csSup hSb ⟨⟨hs.1.1.trans h1.le, h2⟩, not_lt.1 hn⟩) (not_le.2 h1)
  have es : f s = f a := by
    refine le_antisymm hs.2 ?_
    have hc : ContinuousWithinAt f (Ioc s t) s := (hf s (hs1 hs.1)).mono fun x hx => hs1 ⟨hs.1.1.trans hx.1.le, hx.2⟩
    have hcl : s ∈ closure (Ioc s t) := by rw [closure_Ioc hst.ne]; exact ⟨le_rfl, hst.le⟩
    exact isClosed_Ici.closure_subset (hc.mem_closure (t := Ici (f a)) hcl fun x hx => (hgt x hx.1 hx.2).le)
  exact ⟨s, t, hs.1.1, hst, ht.1.2, es, et, fun x hx => ⟨hgt x hx.1 hx.2.le, hlt x (hs.1.1.trans hx.1.le) hx.2⟩⟩

theorem zc_of {Φ : SphereMap} (hΦ : Zp Φ) {v : ℂ} (hv : 0 < v.im) : pt (localCoord Φ v) = Φ (pt v) ∧ pt (localCoord Φ v) ∈ Φ '' half ∧
    zc Φ (localCoord Φ v) = v := by
  have hh : pt v ∈ half := N17_2Chart.mem_half.2 hv
  have e : pt (localCoord Φ v) = Φ (pt v) := (hΦ.pt_eq hv).symm
  have h1 : pt (localCoord Φ v) ∈ Φ '' half := ⟨_, hh, e.symm⟩
  refine ⟨e, h1, OnePoint.coe_injective ?_⟩
  rw [show ((zc Φ (localCoord Φ v) : ℂ) : Sph) = _ from (zc_spec h1).1, e]
  exact iv_of hΦ (subset_closure hh) ⟨_, hh, rfl⟩

theorem dil_pt (b : ℝ) (w : ℂ) : dilation b (pt w) = pt (b * w) := rfl
theorem dil_pole (b : ℝ) : dilation b pole = pole := rfl

variable {F : ℂ → ℂ} {σ : Side} {α β h₂ h₃ φ₁ φ₃ s₀ : ℝ} {O N : Set ℂ} {A : Set Sph}

/-- What the room gives for one slit. -/
def Got (F : ℂ → ℂ) (σ : Side) (β h₃ φ₃ : ℝ) (O : Set ℂ) (A : Set Sph) (δ ρ M : ℝ) (Φ : SphereMap) (j : Side) (X : Set Sph) : Prop := ∃ b : ℝ, 0 < b ∧
  (∀ P : ℕ → Region, pt '' bxB F β ⊆ P 0 → pt '' O ⊆ P 1 → Aᶜ ⊆ P 2 → ∃ (e : Curve) (a : ℕ → ℝ), Middle e ∧ (⟨3, P⟩ : Tube).division a ∧
    ∀ i, i < 3 → ∀ z ∈ (e.part (a i) (a (i + 1))).trace, MapsTo (Φ ∘ dilation b) (sBall z δ ∩ closure half) (P i)) ∧
  (∀ x : ℝ, (∀ w ∈ bxB F β, Φ (realPt x) ≠ pt w) → ρ * b ≤ |x|) ∧
  (∃ x ∈ j.ray, Φ (realPt x) = pt (hz σ h₃ 0) ∧ |x| ≤ M * b) ∧
  ∃ x ∈ j.opp.ray, Φ (realPt x) ∈ X ∧ (∃ φ' ∈ Icc φ₃ π, Φ (realPt x) = pt (hz σ h₃ φ')) ∧ |x| ≤ M * b

/-- **The room in a scene.** -/
theorem core (hFc : ContinuousOn F fr) (hFi : InjOn F fr) (hα : 0 < α ∧ α ≤ 1 / 4 ∧ α ≤ β ∧ β ≤ 1 / 2) (hs₀ : 0 < s₀) :
    ∃ s₁, 0 < s₁ ∧ s₁ < s₀ ∧ s₁ ≤ 1 / 8 ∧ ∀ σ h₂ h₃ φ₁ φ₃ O N A, Scn F σ α β h₂ h₃ φ₁ φ₃ s₀ s₁ O N A →
    ∃ δ ρ M : ℝ, 0 < δ ∧ 0 < ρ ∧ 0 < M ∧ ∀ Φ j X S y₀ S₀ K₁,
      Fit F σ α β h₂ h₃ φ₁ O N Φ j X S y₀ S₀ K₁ → Got F σ β h₃ φ₃ O A δ ρ M Φ j X := by
  obtain ⟨s, hs, hs1, hs0, hpk⟩ := pock_unif hFc hFi hα hs₀
  refine ⟨s / 2, by positivity, by linarith, by linarith, fun σ h₂ h₃ φ₁ φ₃ O N A K => ?_⟩
  obtain ⟨r₁, hr₁, hb₁⟩ := rad_unif K.cont K.inj (x := -(s / 2)) (s := s / 2) (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity) (by linarith)
  obtain ⟨l, l1, l2, l3, l4, l5⟩ := K.path
  set L : Set ℂ := l '' Icc 0 1
  have hL : IsCompact L := isCompact_Icc.image_of_continuousOn l1
  have hLO : L ⊆ O := by rintro _ ⟨t, ht, rfl⟩; exact l3 ht
  obtain ⟨C₁, hC₁, har₁⟩ := har K.oO K.cO hL hLO
  obtain ⟨r₂, hr₂, hb₂⟩ := hL.exists_cthickening_subset_open K.oO hLO
  have hp3 : hz σ h₃ φ₃ ∈ Uw σ h₃ φ₁ ∩ H := ⟨hz_Uw K.ang.1.le K.ang.2.1 K.ang.2.2 (by simp),
    H_iff.2 (hz_half K.ang.1 (K.ang.2.1.trans K.ang.2.2))⟩
  obtain ⟨r₃, hr₃, hb₃⟩ := Metric.isOpen_iff.1 ((Uw_open (σ := σ) h₃ φ₁).inter N1_1.isOpen_H) _ hp3
  obtain ⟨C₂, hC₂, hfar⟩ := far_unif σ h₃ K.ang.1 K.ang.2.1 K.ang.2.2
  obtain ⟨B₀, hB₀⟩ := hL.isBounded.exists_norm_le
  -- the constants
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := by positivity
  set B := |B₀| + 1
  have hB : 0 < B := by positivity
  set q := min (1 / 2) (r / (8 * B))
  have hq : 0 < q := by positivity
  have hq2 : q ≤ 1 / 2 := min_le_left _ _
  have hqB : 4 * q * B < r := by
    have : q ≤ r / (8 * B) := min_le_right _ _
    have h2 : q * (8 * B) ≤ r := (le_div_iff₀ (by positivity)).1 this
    linarith
  set c := 1 / (C₁ * C₂)
  have hc : 0 < c := by positivity
  set G := (1 + C₁) * (C₁ * C₂)
  have hG : 1 ≤ G := by
    have h1 : 1 ≤ C₁ * C₂ := one_le_mul_of_one_le_of_one_le hC₁ hC₂
    nlinarith
  set κ := q / G
  have hκ : 0 < κ := by positivity
  have hκ1 : κ < 1 := by rw [div_lt_one (by positivity)]; linarith
  set η := min (κ * c) (q * c)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, htr⟩ := trail (c := c) (C := 1 + C₁) (η := η) (r₂ := 1 - κ) (R₂ := 1) hc hη (by linarith) (by linarith)
  refine ⟨δ, c, C₂, hδ, hc, by linarith, fun Φ j X S y₀ S₀ K₁ Hf => ?_⟩
  have hO := Hf.inO K
  have hN := Hf.inN K
  have hZ := Hf.slt.zp
  obtain ⟨f1, f2, f3⟩ := hfar Φ j X S _ h₂ (Hf.slb K)
  set p₃ := hz σ h₃ φ₃
  have hp3L : p₃ ∈ L := ⟨1, ⟨zero_le_one, le_rfl⟩, l4⟩
  have himO : ∀ p ∈ O, 0 < (zc Φ p).im := fun p hp => (zc_spec (hO ⟨p, hp, rfl⟩)).2.1
  have hi3 := himO p₃ (hLO hp3L)
  set b := ‖zc Φ p₃‖
  have hb : 0 < b := norm_pos_iff.2 fun e => by rw [e, Complex.zero_im] at hi3; exact lt_irrefl _ hi3
  -- the values on the path
  have hval : ∀ p ∈ L, c * b ≤ (zc Φ p).im ∧ ‖zc Φ p‖ ≤ (1 + C₁) * b ∧ ‖zc Φ p‖ ≤ G * (zc Φ p).im := fun p hp => by
    obtain ⟨e1, e2, e3⟩ := har₁ p hp p₃ hp3L (zc Φ) ((zc_diff hZ).mono fun z hz => hO ⟨z, hz, rfl⟩) himO
    have h1 : b ≤ C₁ * C₂ * (zc Φ p).im := by
      calc b ≤ C₂ * (zc Φ p₃).im := f1
        _ ≤ C₂ * (C₁ * (zc Φ p).im) := mul_le_mul_of_nonneg_left e3 (by linarith)
        _ = _ := by ring
    have h2 : ‖zc Φ p‖ ≤ (1 + C₁) * b := by
      have h3 : (zc Φ p₃).im ≤ b := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have h4 : ‖zc Φ p‖ ≤ b + ‖zc Φ p - zc Φ p₃‖ := by
        calc _ = ‖zc Φ p₃ + (zc Φ p - zc Φ p₃)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C₁ by linarith)
      linarith
    refine ⟨?_, h2, h2.trans ?_⟩
    · show 1 / (C₁ * C₂) * b ≤ _
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
    · show _ ≤ (1 + C₁) * (C₁ * C₂) * _
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have mv : ∀ p ∈ L, ∀ w : ℂ, ‖w - zc Φ p‖ ≤ q * (zc Φ p).im → 0 < w.im ∧ ‖localCoord Φ w - p‖ < r := fun p hp w hw => by
    have h0 := himO p (hLO hp)
    obtain ⟨a1, a2⟩ := con hZ.diff (fun z hz => by
      have := hZ.up (H_iff.1 hz); rw [hZ.pt_eq hz] at this; exact H_iff.2 this) hq2 h0 hw
    have e : localCoord Φ (zc Φ p) = p := OnePoint.coe_injective ((zc_of hZ h0).1.trans (zc_spec (hO ⟨p, hLO hp, rfl⟩)).2.2)
    rw [e] at a2
    refine ⟨a1, a2.trans_lt (lt_of_le_of_lt ?_ hqB)⟩
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := (le_abs_self _).trans ((Complex.abs_im_le_norm p).trans (hB₀ p hp))
    linarith [le_abs_self B₀]
  have mvs : ∀ p ∈ L, ∀ ε : ℝ, |ε| ≤ κ → 0 < (((1 + ε : ℝ) : ℂ) * zc Φ p).im ∧ ‖localCoord Φ (((1 + ε : ℝ) : ℂ) * zc Φ p) - p‖ < r := fun p hp ε hε => by
    refine mv p hp _ ?_
    have e : ((1 + ε : ℝ) : ℂ) * zc Φ p - zc Φ p = (ε : ℂ) * zc Φ p := by push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |ε| * ‖zc Φ p‖ ≤ κ * (G * (zc Φ p).im) := mul_le_mul hε (hval p hp).2.2 (norm_nonneg _) hκ.le
      _ = q * (zc Φ p).im := by show q / G * _ = _; field_simp
  -- the point in front of the tip
  obtain ⟨t₀, ht₀, et₀⟩ := l5 y₀ Hf.hy
  have hj1L : l t₀ ∈ L := ⟨t₀, ht₀, rfl⟩
  have hsub : ∀ w ∈ closedBall (l t₀) r₁, ∃ z ∈ sq ⟨0, y₀⟩ s, z.re < 0 ∧ F z = w := fun w hw => by
    rw [et₀] at hw
    obtain ⟨z, hz, e⟩ := hb₁ y₀ Hf.hy hw
    have a1 := abs_lt.1 hz.1
    have a2 := abs_lt.1 hz.2
    simp only at a1 a2
    exact ⟨z, ⟨abs_lt.2 ⟨by show -s < z.re - 0; linarith [a1.1], by show z.re - 0 < s; linarith [a1.2]⟩, abs_lt.2 ⟨by show -s < z.im - y₀; linarith [a2.1],
      by show z.im - y₀ < s; linarith [a2.2]⟩⟩, by linarith [a1.2], e⟩
  have pk : ∀ w : ℂ, 0 ≤ w.im → (∀ v ∈ bxB F β, Φ (pt w) ≠ pt v) → (1 + κ) * ‖zc Φ (l t₀)‖ ≤ ‖w‖ := fun w hw hwB => by
    obtain ⟨a1, a2⟩ := mvs _ hj1L κ (by rw [abs_of_pos hκ])
    obtain ⟨z, z1, z2, z3⟩ := hsub (localCoord Φ (((1 + κ : ℝ) : ℂ) * zc Φ (l t₀))) (by
      rw [mem_closedBall, dist_eq_norm]; exact a2.le.trans (min_le_left _ _))
    have h1 := hpk σ h₂ h₃ φ₁ φ₃ (s / 2) O N A K Φ j X S y₀ S₀ K₁ Hf z z1 z2 w hw hwB
    rw [z3, (zc_of hZ a1).2.2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
    exact h1
  have hj1N : l t₀ ∈ N := by
    rw [et₀]
    have := abs_le.2 ⟨by linarith [Hf.hy.1], Hf.hy.2⟩
    exact K.front _ (by show -s₀ < -(s / 2); linarith) (by show -(s / 2) < 0; linarith) (by show |y₀| < _; linarith)
  have hj1b : ‖zc Φ (l t₀)‖ < b := Hf.outer K (by simp) K.ang.1 K.ang.2.1 hj1N
  have out : ∀ n ∈ N, ‖zc Φ n‖ < (1 - κ) * b := fun n hn => by
    obtain ⟨a1, a2⟩ := mvs _ hp3L (-κ) (by rw [abs_neg, abs_of_pos hκ])
    have h1 := hb₃ (show localCoord Φ (((1 + -κ : ℝ) : ℂ) * zc Φ p₃) ∈ ball p₃ r₃ by
      rw [mem_ball, dist_eq_norm]; exact a2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨h, φ, b1, b2, b3, b4, b5⟩ := Uw_spec h1.1 (le_of_lt h1.2)
    have h2 := Hf.outer K b1 (b4 h1.2) b3 hn
    rw [← b5, (zc_of hZ a1).2.2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
    simpa [sub_eq_add_neg] using h2
  -- the trail
  refine ⟨b, hb, fun P P0 P1 P2 => ?_, fun x hx => ?_, f2, f3⟩
  swap
  · have h1 := pk (x : ℂ) (by simp) hx
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := (hval _ hj1L).1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have h3 := mul_nonneg hκ.le (norm_nonneg (zc Φ (l t₀)))
    linarith
  have hzc : ContinuousOn (fun t => zc Φ (l t)) (Icc 0 1) :=
    ((zc_diff hZ).continuousOn.mono fun z hz => hO ⟨z, hz, rfl⟩).comp l1 l3
  obtain ⟨t₁, t₂, u1, u2, u3, u4, u5, u6⟩ := between ht₀.2 (f := fun t => ‖zc Φ (l t)‖) (hzc.norm.mono (Icc_subset_Icc_left ht₀.1)) (by
    show ‖zc Φ (l t₀)‖ < ‖zc Φ (l 1)‖; rw [l4]; exact hj1b)
  simp only [l4] at u5 u6
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, t₁ + (t₂ - t₁) * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by nlinarith [ht₀.1, ht.1], by nlinarith [ht.2]⟩
  set g : ℝ → ℂ := fun t => zc Φ (l (t₁ + (t₂ - t₁) * t)) / b
  have gn : ∀ t, ‖g t‖ = ‖zc Φ (l (t₁ + (t₂ - t₁) * t))‖ / b := fun t => by
    show ‖_ / _‖ = _; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have gb : ∀ t, (b : ℂ) * g t = zc Φ (l (t₁ + (t₂ - t₁) * t)) := fun t => mul_div_cancel₀ _ hbc
  have g0 : ‖g 0‖ = ‖zc Φ (l t₀)‖ / b := by rw [gn]; simp only [mul_zero, add_zero]; rw [u4]
  have g1 : ‖g 1‖ = 1 := by rw [gn]; simp only [mul_one, add_sub_cancel]; rw [u5]; exact div_self hb.ne'
  have gv : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ (g t).im ∧ ‖g t‖ ≤ 1 + C₁ := fun t ht => by
    obtain ⟨a1, a2, -⟩ := hval _ ⟨_, hm t ht, rfl⟩
    refine ⟨?_, by rw [gn, div_le_iff₀ hb]; exact a2⟩
    show c ≤ (_ / (b : ℂ)).im
    rw [Complex.div_ofReal_im, le_div_iff₀ hb]; exact a1
  refine htr (Φ ∘ dilation b) P g ((hzc.comp (by fun_prop) hm).div_const _) ?_ gv g1 ?_ ?_ ?_ ⟨?_, ?_⟩
  · intro t ht t' ht' e
    have e1 : zc Φ (l (t₁ + (t₂ - t₁) * t)) = zc Φ (l (t₁ + (t₂ - t₁) * t')) := by rw [← gb, ← gb, e]
    have e2 := l2 (hm t ht) (hm t' ht') (zc_inj (hO ⟨_, l3 (hm t ht), rfl⟩) (hO ⟨_, l3 (hm t' ht'), rfl⟩) e1)
    have : (t₂ - t₁) * t = (t₂ - t₁) * t' := by linarith
    exact mul_left_cancel₀ (by linarith) this
  · intro t ht
    have h1 := u6 (t₁ + (t₂ - t₁) * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    rw [g0, gn]
    exact ⟨div_lt_div_of_pos_right h1.1 hb, by rw [div_lt_one hb]; exact h1.2⟩
  · intro w hw hwn
    have h1 : ‖(b : ℂ) * w‖ < (1 + κ) * ‖zc Φ (l t₀)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
      have h2 : c * b ≤ ‖zc Φ (l t₀)‖ := (hval _ hj1L).1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      have h3 : η * b ≤ κ * ‖zc Φ (l t₀)‖ :=
        calc η * b ≤ κ * c * b := mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le
          _ = κ * (c * b) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hκ.le
      have h4 : b * ‖w‖ < b * (‖g 0‖ + η) := mul_lt_mul_of_pos_left hwn hb
      rw [g0, mul_add, mul_div_cancel₀ _ hb.ne'] at h4
      linarith
    by_contra hn
    refine absurd (pk ((b : ℂ) * w) (by rw [Complex.im_ofReal_mul]; exact mul_nonneg hb.le hw) fun v hv e => hn (P0 ⟨v, hv, ?_⟩)) (not_le.2 h1)
    exact e.symm
  · intro t ht w hw hwn
    have hp : l (t₁ + (t₂ - t₁) * t) ∈ L := ⟨_, hm t ht, rfl⟩
    obtain ⟨a1, a2⟩ := mv _ hp ((b : ℂ) * w) (by
      rw [← gb t, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
      calc b * ‖w - g t‖ ≤ b * η := mul_le_mul_of_nonneg_left hwn.le hb.le
        _ ≤ b * (q * c) := mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
        _ = q * (c * b) := by ring
        _ ≤ _ := by rw [gb t]; exact mul_le_mul_of_nonneg_left (hval _ hp).1 hq.le)
    refine P1 ⟨localCoord Φ ((b : ℂ) * w), hb₂ ?_, (zc_of hZ a1).1⟩
    refine mem_cthickening_of_dist_le _ _ _ _ hp ?_
    rw [dist_eq_norm]; exact a2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  · refine P2 fun h => ?_
    have h1 : Φ pole ∈ pt '' N := K.sA h
    rw [Hf.slt.top] at h1
    obtain ⟨n, hn, e⟩ := h1
    have := K.uN hn
    rw [OnePoint.coe_injective e] at this
    exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from this))
  · intro w hw hwn
    refine P2 fun h => ?_
    obtain ⟨n, hn, e⟩ := K.sA h
    have e : pt n = Φ (pt ((b : ℂ) * w)) := e
    have hc' : pt ((b : ℂ) * w) ∈ closure half := closed_pt (by rw [Complex.im_ofReal_mul]; exact mul_nonneg hb.le hw)
    have h2 : zc Φ n = (b : ℂ) * w := OnePoint.coe_injective (by
      rw [show ((zc Φ n : ℂ) : Sph) = _ from (zc_spec (hN ⟨n, hn, rfl⟩)).1, e]
      exact iv_of hZ hc' (e ▸ hN ⟨n, hn, rfl⟩))
    have h3 := out n hn
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le] at h3
    have := mul_lt_mul_of_pos_left hwn hb
    linarith

end IGBlueprint.Lib.N14_1FinTrcRom
