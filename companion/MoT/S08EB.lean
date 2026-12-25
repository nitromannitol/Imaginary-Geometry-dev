import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N29_6FinTip
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# Piece 8e, part B: reflection at a point of the circle

`Refl K p b g ε`: a map `K` of the half-plane into the disk with limits `b x` on the circle at the real points `x` near `p` extends to a
conformal map `g` of a disk around `p`; points of the circle come from real points and points of the disk from the half-plane.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint
open QuantumZipper (Hbar)
open scoped Real

namespace MoT.S08E

/-- The conformal extension `g` of `K` to the disk of radius `ε` around the real point `p`. -/
structure Refl (K : ℂ → ℂ) (p : ℝ) (b : ℝ → ℂ) (g : ℂ → ℂ) (ε : ℝ) : Prop where
  pos : 0 < ε
  diff : DifferentiableOn ℂ g (ball (p : ℂ) ε)
  inj : InjOn g (ball (p : ℂ) ε)
  upper : ∀ w ∈ ball (p : ℂ) ε, 0 < w.im → g w = K w
  real : ∀ x : ℝ, (x : ℂ) ∈ ball (p : ℂ) ε → g x = b x
  circle : ∀ w ∈ ball (p : ℂ) ε, ‖g w‖ = 1 → w.im = 0
  disk : ∀ w ∈ ball (p : ℂ) ε, ‖g w‖ < 1 → 0 < w.im

/-- The map of the disk onto the half-plane with `β ↦ 0`, and its inverse. -/
def cay (β ζ : ℂ) : ℂ := Complex.I * (β - ζ) / (β + ζ)
def cayInv (β w : ℂ) : ℂ := β * (Complex.I - w) / (Complex.I + w)

theorem cayInv_cay {β ζ : ℂ} (hβ : β ≠ 0) (h : β + ζ ≠ 0) : cayInv β (cay β ζ) = ζ := by
  unfold cayInv cay
  have hI := Complex.I_ne_zero
  have h2 : Complex.I + Complex.I * (β - ζ) / (β + ζ) = Complex.I * (2 * β) / (β + ζ) := by field_simp; ring
  have h3 : Complex.I - Complex.I * (β - ζ) / (β + ζ) = Complex.I * (2 * ζ) / (β + ζ) := by field_simp; ring
  rw [h2, h3]; field_simp

theorem cay_im {β ζ : ℂ} (hβ : ‖β‖ = 1) : (cay β ζ).im = (1 - ‖ζ‖ ^ 2) / ‖β + ζ‖ ^ 2 := by
  have h1 : β.re * β.re + β.im * β.im = 1 := by
    have := Complex.sq_norm β; rw [hβ, Complex.normSq_apply] at this; linarith
  rw [cay, Complex.div_im, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply ζ]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  rw [← sub_div]
  congr 1
  linear_combination h1

theorem norm_cayInv {β w : ℂ} (hβ : ‖β‖ = 1) (hw : Complex.I + w ≠ 0) : 1 - ‖cayInv β w‖ ^ 2 = 4 * w.im / ‖Complex.I + w‖ ^ 2 := by
  have h0 : ‖Complex.I + w‖ ^ 2 ≠ 0 := by positivity
  rw [cayInv, norm_div, norm_mul, hβ, one_mul, div_pow, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, one_mul,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

variable {K : ℂ → ℂ} {p r : ℝ} {b : ℝ → ℂ}

/-- **Reflection.** -/
theorem exists_refl (hr : 0 < r) (hd : DifferentiableOn ℂ K QuantumZipper.H) (hK : MapsTo K QuantumZipper.H D)
    (hb : ∀ x : ℝ, |x - p| < r → b x ∈ IGBlueprint.circle ∧ Tendsto K (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (b x))) :
    ∃ g ε, ε ≤ r ∧ Refl K p b g ε := by
  set H := QuantumZipper.H with hH
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have hcl : closure H = Hbar := QuantumZipper.CA.Car.closure_H_eq_Hbar
  have hreal : ∀ {z : ℂ}, z ∈ ball (p : ℂ) r → z.im = 0 → z = (z.re : ℂ) ∧ |z.re - p| < r := by
    intro z hz h0
    refine ⟨Complex.ext (by simp) (by simp [h0]), ?_⟩
    have h1 := (Complex.abs_re_le_norm (z - p)).trans_lt (by rwa [← dist_eq_norm])
    simpa using h1
  set K' := extendFrom H K with hK'
  have hKH : ∀ z ∈ H, K' z = K z := fun z hz =>
    extendFrom_eq (subset_closure hz) ((hd.continuousOn z hz).tendsto)
  have hKx : ∀ x : ℝ, |x - p| < r → K' x = b x := fun x hx =>
    extendFrom_eq (by rw [hcl]; show 0 ≤ (x : ℂ).im; simp) (hb x hx).2
  have hcont : ContinuousOn K' (Hbar ∩ ball (p : ℂ) r) := by
    refine continuousOn_extendFrom (by rw [hcl]; exact inter_subset_left) fun z hz => ?_
    rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h0 | h0
    · obtain ⟨h1, h2⟩ := hreal hz.2 h0.symm
      rw [h1]; exact ⟨_, (hb _ h2).2⟩
    · exact ⟨_, (hd.continuousOn z h0).tendsto⟩
  set β := b p with hβ
  have hp0 : |p - p| < r := by simpa using hr
  have hβ1 : ‖β‖ = 1 := mem_sphere_zero_iff_norm.1 (hb p hp0).1
  have hβ0 : β ≠ 0 := by rintro h; rw [h] at hβ1; simp at hβ1
  have hpB : (p : ℂ) ∈ Hbar ∩ ball (p : ℂ) r := ⟨by show 0 ≤ (p : ℂ).im; simp, mem_ball_self hr⟩
  -- a smaller radius, where the chart is close to `β`
  obtain ⟨r₁, hr₁, hr₁r, hclose⟩ : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ z ∈ Hbar ∩ ball (p : ℂ) r₁, ‖K' z - β‖ < 1 := by
    have h1 := hcont _ hpB
    rw [Metric.continuousWithinAt_iff] at h1
    obtain ⟨δ, hδ, h2⟩ := h1 1 one_pos
    refine ⟨min δ r, lt_min hδ hr, min_le_right _ _, fun z hz => ?_⟩
    have h3 := h2 ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩ ((mem_ball.1 hz.2).trans_le (min_le_left _ _))
    rwa [hKx p hp0, dist_eq_norm] at h3
  have hsum : ∀ z ∈ Hbar ∩ ball (p : ℂ) r₁, β + K' z ≠ 0 := by
    intro z hz h0
    have h1 := hclose z hz
    rw [show K' z = -β from by linear_combination h0, show -β - β = -(2 * β) by ring, norm_neg, norm_mul, hβ1] at h1
    norm_num at h1
  have hsub : ball (p : ℂ) r₁ ⊆ ball (p : ℂ) r := ball_subset_ball hr₁r
  -- the map into the half-plane
  set L : ℂ → ℂ := fun z => cay β (K' z) with hL
  have hLd : DifferentiableOn ℂ L (H ∩ ball (p : ℂ) r₁) := by
    have h1 : DifferentiableOn ℂ K' (H ∩ ball (p : ℂ) r₁) := (hd.mono inter_subset_left).congr fun z hz => hKH z hz.1
    unfold L cay
    exact ((differentiableOn_const _).mul ((differentiableOn_const _).sub h1)).div ((differentiableOn_const _).add h1)
      fun z hz => hsum z ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
  have hLc : ContinuousOn L (Hbar ∩ ball (p : ℂ) r₁) := by
    have h1 := hcont.mono (inter_subset_inter_right Hbar hsub)
    unfold L cay
    exact (continuousOn_const.mul (continuousOn_const.sub h1)).div (continuousOn_const.add h1) hsum
  have hLr : ∀ z ∈ ball (p : ℂ) r₁, z.im = 0 → (L z).im = 0 := by
    intro z hz h0
    obtain ⟨h1, h2⟩ := hreal (hsub hz) h0
    show (cay β (K' z)).im = 0
    rw [cay_im hβ1, h1, hKx _ h2, mem_sphere_zero_iff_norm.1 (hb _ h2).1]; simp
  have hLp : ∀ z ∈ H ∩ ball (p : ℂ) r₁, 0 < (L z).im := by
    intro z hz
    show 0 < (cay β (K' z)).im
    have h1 : ‖K' z‖ < 1 := by rw [hKH z hz.1]; exact mem_ball_zero_iff.1 (hK hz.1)
    have h2 := hsum z ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
    rw [cay_im hβ1]
    have : ‖K' z‖ ^ 2 < 1 := by nlinarith [norm_nonneg (K' z)]
    have h3 : 0 < ‖β + K' z‖ := norm_pos_iff.2 h2
    exact div_pos (by linarith) (by positivity)
  obtain ⟨G, hG, hGL, hsym, -, hder⟩ := QuantumZipper.FieldLawler.fl3Refl_real_pos hr₁ hLd hLc hLr hLp
  have hpB₁ : (p : ℂ) ∈ ball (p : ℂ) r₁ := mem_ball_self hr₁
  have hG0 : G p = 0 := by
    rw [hGL ⟨hpB.1, hpB₁⟩]; show cay β (K' p) = 0; rw [hKx p hp0, ← hβ]; simp [cay]
  have hGan : AnalyticAt ℂ G p := hG.analyticAt (isOpen_ball.mem_nhds hpB₁)
  -- injective near `p`, with values close to zero
  obtain ⟨A, hA, hAi⟩ : ∃ A ∈ 𝓝 (p : ℂ), InjOn G A := by
    have h1 := hGan.hasStrictDerivAt.hasStrictFDerivAt_equiv hder
    exact ⟨_, (h1.toOpenPartialHomeomorph G).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source,
      (h1.toOpenPartialHomeomorph G).injOn⟩
  have hsm : ∀ᶠ z in 𝓝 (p : ℂ), ‖G z‖ < 1 := by
    have h1 := hGan.continuousAt.norm
    refine h1.eventually_lt_const ?_
    show ‖G p‖ < 1
    rw [hG0]; simp
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hA hsm) (ball_mem_nhds _ hr₁))
  have e1 : ∀ z ∈ ball (p : ℂ) ε, Complex.I + G z ≠ 0 := by
    intro z hz h0
    have h1 : ‖G z‖ < 1 := (hεA hz).1.2
    rw [show G z = -Complex.I by linear_combination h0] at h1
    simp at h1
  have e2 : ∀ z ∈ ball (p : ℂ) ε, z ∈ ball (p : ℂ) r₁ := fun z hz => (hεA hz).2
  have hGpos : ∀ z ∈ ball (p : ℂ) ε, 0 < z.im → 0 < (G z).im := fun z hz h0 => by
    rw [hGL ⟨h0.le, e2 z hz⟩]; exact hLp z ⟨h0, e2 z hz⟩
  have hGneg : ∀ z ∈ ball (p : ℂ) ε, z.im < 0 → (G z).im < 0 := fun z hz h0 => by
    have h1 : (starRingEnd ℂ) z ∈ ball (p : ℂ) ε := QuantumZipper.CA.conj_mem_ball_ofReal hz
    have h2 := hGpos _ h1 (by simpa using h0)
    rw [hsym z (e2 z hz)] at h2
    simpa using h2
  have hGr : ∀ z ∈ ball (p : ℂ) ε, z.im = 0 → (G z).im = 0 := fun z hz h0 => by
    rw [hGL ⟨h0.ge, e2 z hz⟩]; exact hLr z (e2 z hz) h0
  have hnorm : ∀ z ∈ ball (p : ℂ) ε, 1 - ‖cayInv β (G z)‖ ^ 2 = 4 * (G z).im / ‖Complex.I + G z‖ ^ 2 := fun z hz =>
    norm_cayInv hβ1 (e1 z hz)
  have hden : ∀ z ∈ ball (p : ℂ) ε, 0 < ‖Complex.I + G z‖ ^ 2 := fun z hz => by
    have := norm_pos_iff.2 (e1 z hz); positivity
  have hval : ∀ z ∈ Hbar ∩ ball (p : ℂ) ε, cayInv β (G z) = K' z := fun z hz => by
    rw [hGL ⟨hz.1, e2 z hz.2⟩]; exact cayInv_cay hβ0 (hsum z ⟨hz.1, e2 z hz.2⟩)
  have hxr : ∀ x : ℝ, (x : ℂ) ∈ ball (p : ℂ) ε → |x - p| < r := fun x hx => by
    simpa using (hreal (hsub (e2 _ hx)) (Complex.ofReal_im x)).2
  refine ⟨fun z => cayInv β (G z), ε, ?_, hε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! hlt
    have h1 : ((p + r : ℝ) : ℂ) ∈ ball (p : ℂ) ε := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; simpa [abs_of_pos hr] using hlt
    have h2 := hxr _ h1
    rw [add_sub_cancel_left, abs_of_pos hr] at h2
    exact lt_irrefl _ h2
  · have h1 : DifferentiableOn ℂ G (ball (p : ℂ) ε) := hG.mono e2
    unfold cayInv
    exact ((differentiableOn_const _).mul ((differentiableOn_const _).sub h1)).div ((differentiableOn_const _).add h1) e1
  · intro z hz z' hz' he
    refine hAi (hεA hz).1.1 (hεA hz').1.1 ?_
    have h1 := e1 z hz
    have h2 := e1 z' hz'
    have he : β * (Complex.I - G z) / (Complex.I + G z) = β * (Complex.I - G z') / (Complex.I + G z') := he
    rw [div_eq_div_iff h1 h2] at he
    have h3 : (2 * β * Complex.I) * (G z - G z') = 0 := by linear_combination -he
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by simp [hβ0]))
  · intro w hw h0
    exact (hval w ⟨h0.le, hw⟩).trans (hKH w h0)
  · intro x hx
    exact (hval x ⟨by show 0 ≤ (x : ℂ).im; simp, hx⟩).trans (hKx x (hxr x hx))
  · intro w hw h1
    have h2 := hnorm w hw
    have h1 : ‖cayInv β (G w)‖ = 1 := h1
    rw [h1] at h2
    have h3 : (G w).im = 0 := by
      have h4 := hden w hw
      have h5 : 4 * (G w).im / ‖Complex.I + G w‖ ^ 2 = 0 := by rw [← h2]; norm_num
      rcases div_eq_zero_iff.1 h5 with h6 | h6
      · linarith
      · exact absurd h6 h4.ne'
    rcases lt_trichotomy w.im 0 with h4 | h4 | h4
    · exact absurd h3 (hGneg w hw h4).ne
    · exact h4
    · exact absurd h3 (hGpos w hw h4).ne'
  · intro w hw h1
    have h2 := hnorm w hw
    have h1 : ‖cayInv β (G w)‖ < 1 := h1
    have h3 : 0 < (G w).im := by
      have h4 := hden w hw
      have h5 : 0 < 4 * (G w).im / ‖Complex.I + G w‖ ^ 2 := by
        rw [← h2]; nlinarith [norm_nonneg (cayInv β (G w))]
      rcases (div_pos_iff.1 h5) with h6 | h6
      · linarith [h6.1]
      · linarith [h6.2]
    by_contra! h4
    rcases h4.eq_or_lt with h5 | h5
    · exact h3.ne' (hGr w hw h5)
    · exact absurd h3 (hGneg w hw h5).not_gt

namespace Refl
variable {g : ℂ → ℂ} {ε : ℝ} (R : Refl K p b g ε)
include R

theorem center : g p = b p := R.real p (mem_ball_self R.pos)

/-- Small disks around the image are covered by small disks. -/
theorem cover {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) : ∃ ρ > 0, ball (b p) ρ ⊆ g '' ball (p : ℂ) δ := by
  have hs : ball (p : ℂ) δ ⊆ ball (p : ℂ) ε := ball_subset_ball hδε
  have h1 : IsOpen (g '' ball (p : ℂ) δ) := by
    have h2 := (R.diff.mono hs).analyticOnNhd isOpen_ball
    rcases h2.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | h3
    · exfalso
      have a1 : ((p + δ / 2 : ℝ) : ℂ) ∈ ball (p : ℂ) δ := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, add_sub_cancel_left, Real.norm_of_nonneg (by linarith)]
        linarith
      have a2 := R.inj (hs a1) (hs (mem_ball_self hδ)) ((hc _ a1).trans (hc _ (mem_ball_self hδ)).symm)
      have a3 : p + δ / 2 = p := by exact_mod_cast a2
      linarith
    · exact h3 _ Subset.rfl isOpen_ball
  exact Metric.isOpen_iff.1 h1 _ ⟨p, mem_ball_self hδ, R.center⟩

/-- Points of the disk near `b p` are values at points of the half-plane near `p`. -/
theorem cover_disk {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    ∃ ρ > 0, ∀ ζ ∈ ball (b p) ρ, ζ ∈ D → ∃ w ∈ ball (p : ℂ) δ, 0 < w.im ∧ K w = ζ := by
  obtain ⟨ρ, hρ, h⟩ := R.cover hδ hδε
  refine ⟨ρ, hρ, fun ζ hζ hD => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h hζ
  have h1 := R.disk w (ball_subset_ball hδε hw) (mem_ball_zero_iff.1 hD)
  exact ⟨w, hw, h1, (R.upper w (ball_subset_ball hδε hw) h1).symm⟩

/-- Points of the circle near `b p` are boundary values near `p`. -/
theorem cover_circle {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    ∃ ρ > 0, ∀ ζ ∈ ball (b p) ρ, ζ ∈ IGBlueprint.circle → ∃ x : ℝ, |x - p| < δ ∧ b x = ζ := by
  obtain ⟨ρ, hρ, h⟩ := R.cover hδ hδε
  refine ⟨ρ, hρ, fun ζ hζ hD => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h hζ
  have h1 := R.circle w (ball_subset_ball hδε hw) (mem_sphere_zero_iff_norm.1 hD)
  have h2 : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h1])
  refine ⟨w.re, ?_, ?_⟩
  · have h3 := (Complex.abs_re_le_norm (w - p)).trans_lt (by rwa [← dist_eq_norm])
    simpa using h3
  · rw [← R.real _ (h2 ▸ ball_subset_ball hδε hw), ← h2]

end Refl

/-- **Different boundary points have different limits** on the circle, when the map is injective. -/
theorem limits_ne {p' : ℝ} {g g' : ℂ → ℂ} {ε ε' : ℝ} (hK : InjOn K QuantumZipper.H) (R : Refl K p b g ε) (R' : Refl K p' b g' ε')
    (hb : b p ∈ IGBlueprint.circle) (hne : p ≠ p') : b p ≠ b p' := by
  intro he
  set δ := |p - p'| / 2 with hδ
  have hδ0 : 0 < δ := by have := abs_pos.2 (sub_ne_zero.2 hne); positivity
  obtain ⟨ρ, hρ, h1⟩ := R.cover_disk (lt_min hδ0 R.pos) (min_le_right _ _)
  obtain ⟨ρ', hρ', h2⟩ := R'.cover_disk (lt_min hδ0 R'.pos) (min_le_right _ _)
  have h3 : b p ∈ closure D := by
    rw [D, closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hb
  obtain ⟨ζ, hζD, hζ⟩ := Metric.mem_closure_iff.1 h3 (min ρ ρ') (lt_min hρ hρ')
  rw [dist_comm] at hζ
  obtain ⟨w, hw, hw0, e1⟩ := h1 ζ (hζ.trans_le (min_le_left _ _)) hζD
  obtain ⟨w', hw', hw0', e2⟩ := h2 ζ (by rw [← he]; exact hζ.trans_le (min_le_right _ _)) hζD
  have h4 := hK hw0 hw0' (e1.trans e2.symm)
  subst h4
  have h5 := (mem_ball.1 hw).trans_le (min_le_left _ _)
  have h6 := (mem_ball.1 hw').trans_le (min_le_left _ _)
  have h7 : dist (p : ℂ) p' = |p - p'| := by rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h8 := dist_triangle_left (p : ℂ) p' w
  rw [h7] at h8
  linarith

end MoT.S08E
