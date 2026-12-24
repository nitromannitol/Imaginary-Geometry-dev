import IGBlueprint.Lib.N78_MccCht
import IGBlueprint.Lib.N27_1FinDsA
import IGBlueprint.Lib.N79_1FedRwlFlt

/-!
# Node 78.1, `CatchContStep`: the coordinate on the window

`exists_crd`: for a compact set `K` of the closed half-plane which misses the closed ray of the other side, a window `V` with a flat side `J` which contains `g '' K`, and on
which each field `h` is the field `h` pulled by `g`, in the coordinate `g⁻¹`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (argMul argInv)
open IGBlueprint.Lib.N72_4Fin IGBlueprint.Lib.N72_4Fin.Mg
open IGBlueprint.Lib.N79_1Fed.Cha (Good real_mem bk bk_left exists_ext exists_turn)

variable {σ : Side} {g : ℂ → ℂ} {a : ℂ → ℝ} {Υ : ℂ → ℂ} {x r : ℝ}

theorem sgn_sq' (σ : Side) : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]

theorem of_im {z : ℂ} (h : z.im = 0) : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h])

/-- Only real points go to real points. -/
theorem real_back (h : Good Υ x r) {z : ℂ} (hz : z ∈ ball (x : ℂ) r) (h0 : (Υ z).im = 0) : z.im = 0 := by
  rcases lt_trichotomy z.im 0 with h3 | h3 | h3
  · exfalso
    have ho := SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const))
      (h.cht.diff.mono (inter_subset_left (t := {z : ℂ | z.im < 0}))) (h.cht.inj.mono inter_subset_left)
    obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 ho (Υ z) ⟨z, ⟨hz, h3⟩, rfl⟩
    obtain ⟨u, ⟨hu, hu0⟩, e⟩ := hb (show Υ z + (η / 2 : ℝ) * Complex.I ∈ ball (Υ z) η by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith)
    have h4 := h.low u hu (by rw [e]; simp [h0]; exact hη)
    have h5 : u.im < 0 := hu0
    linarith
  · exact h3
  · have := h.cht.up z hz h3
    linarith

theorem up_back (h : Good Υ x r) {z : ℂ} (hz : z ∈ ball (x : ℂ) r) (h0 : 0 ≤ (Υ z).im) : 0 ≤ z.im := by
  rcases h0.lt_or_eq with h1 | h1
  · exact (h.low z hz h1).le
  · exact (real_back h hz h1.symm).ge

theorem open_image (h : Good Υ x r) {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ ball (x : ℂ) r) : IsOpen (Υ '' O) :=
  SmallGammaGeodesics.CC.isOpen_image_conf hO (h.cht.diff.mono hs) (h.cht.inj.mono hs)

/-- The window of the half disc of radius `R₁`. -/
def vw (Υ : ℂ → ℂ) (x R₁ : ℝ) : Window := win (Υ '' (H ∩ ball (x : ℂ) R₁))
def jw (Υ : ℂ → ℂ) (x R₁ : ℝ) : Set ℝ := {t | (t : ℂ) ∈ Υ '' ball (x : ℂ) R₁}

section
variable {R₁ : ℝ} (h : Good Υ x r) (h1 : 0 < R₁) (h2 : R₁ < r)
include h h2

omit h in
theorem sub_ball : ball (x : ℂ) R₁ ⊆ ball (x : ℂ) r := ball_subset_ball h2.le

theorem vw_pts : points (vw Υ x R₁) = Υ '' (H ∩ ball (x : ℂ) R₁) :=
  N48_3Fin.points_win (open_image h (N1_1.isOpen_H.inter isOpen_ball) (inter_subset_right.trans (sub_ball h2)))

/-- The points of the window with its flat side. -/
theorem mem_dj {w : ℂ} : w ∈ dJ (vw Υ x R₁) (jw Υ x R₁) ↔ ∃ ζ ∈ ball (x : ℂ) R₁, 0 ≤ ζ.im ∧ Υ ζ = w := by
  unfold dJ; rw [vw_pts h h2]
  constructor
  · rintro (⟨ζ, ⟨a1, a2⟩, rfl⟩ | ⟨t, ⟨ζ, a1, a2⟩, rfl⟩)
    · exact ⟨ζ, a2, le_of_lt a1, rfl⟩
    · exact ⟨ζ, a1, (real_back h (sub_ball h2 a1) (by rw [a2]; simp)).ge, a2⟩
  · rintro ⟨ζ, a1, a2, rfl⟩
    rcases a2.lt_or_eq with a3 | a3
    · exact .inl ⟨ζ, ⟨a3, a1⟩, rfl⟩
    · have e := of_im a3.symm
      have a4 : (Υ ζ).im = 0 := by rw [e] at a1 ⊢; exact h.cht.real _ (real_mem.1 (sub_ball h2 a1))
      exact .inr ⟨(Υ ζ).re, ⟨ζ, a1, of_im a4⟩, (of_im a4).symm⟩

theorem g_mono : StrictMonoOn (fun t : ℝ => (Υ t).re) (Ioo (x - R₁) (x + R₁)) := by
  have hm : ∀ t ∈ Ioo (x - R₁) (x + R₁), |t - x| < r := fun t ht => (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - x| < R₁).trans h2
  have hd : ∀ t ∈ Ioo (x - R₁) (x + R₁), HasDerivAt (fun t : ℝ => (Υ t).re) (deriv Υ t).re t := fun t ht => by
    have a1 := (h.cht.diff.differentiableAt (isOpen_ball.mem_nhds (real_mem.2 (hm t ht)))).hasDerivAt
    exact a1.real_of_complex
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioo] at ht
  rw [(hd t ht).deriv]; exact (h.der t (hm t ht)).1

theorem jw_eq : jw Υ x R₁ = (fun t : ℝ => (Υ t).re) '' Ioo (x - R₁) (x + R₁) := by
  have hm : ∀ t : ℝ, t ∈ Ioo (x - R₁) (x + R₁) ↔ |t - x| < R₁ := fun t => by
    rw [abs_lt]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  ext t
  constructor
  · rintro ⟨ζ, a1, a2⟩
    have a3 := of_im (real_back h (sub_ball h2 a1) (by rw [a2]; simp))
    rw [a3] at a1 a2
    exact ⟨ζ.re, (hm _).2 (real_mem.1 a1), by show (Υ _).re = t; rw [a2]; simp⟩
  · rintro ⟨s, hs, rfl⟩
    have a1 := (hm s).1 hs
    exact ⟨s, real_mem.2 a1, of_im (h.cht.real s (a1.trans h2))⟩

include h1

theorem flt_vw : Flt (vw Υ x R₁) (jw Υ x R₁) where
  op := (open_image h isOpen_ball (sub_ball h2)).preimage Complex.continuous_ofReal
  conn := by
    rw [jw_eq h h2]
    refine (isPreconnected_Ioo.image _ fun t ht => ?_).ordConnected
    have a1 : |t - x| < r := (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - x| < R₁).trans h2
    have a2 := h.cht.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (real_mem.2 a1))
    exact (Complex.continuous_re.continuousAt.comp (a2.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  up := by
    rw [vw_pts h h2]
    rintro _ ⟨ζ, a, rfl⟩
    exact h.cht.up ζ (sub_ball h2 a.2) a.1
  nbd := fun y hy => by
    have a1 := (open_image h isOpen_ball (sub_ball h2)).mem_nhds (show (y : ℂ) ∈ Υ '' ball (x : ℂ) R₁ from hy)
    filter_upwards [nhdsWithin_le_nhds a1, self_mem_nhdsWithin] with w a2 a3
    obtain ⟨ζ, a4, rfl⟩ := a2
    exact (mem_dj h h2).2 ⟨ζ, a4, up_back h (sub_ball h2 a4) a3, rfl⟩
  chart := by
    have m1 : ∀ u : ℂ, ‖u‖ < 1 → (x : ℂ) + R₁ * u ∈ ball (x : ℂ) R₁ := fun u hu => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
      nlinarith
    have m2 : ∀ ζ ∈ ball (x : ℂ) R₁, ∃ u : ℂ, ‖u‖ < 1 ∧ (x : ℂ) + R₁ * u = ζ := fun ζ hζ => by
      have h0 : (R₁ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
      refine ⟨(ζ - x) / R₁, ?_, by field_simp; ring⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1, div_lt_one h1]
      exact mem_ball_iff_norm.1 hζ
    have m3 : ∀ u : ℂ, ((x : ℂ) + R₁ * u).im = R₁ * u.im := fun u => by simp
    have m4 : ∀ {u : ℂ}, u ∈ hbc 0 1 → ‖u‖ < 1 := fun {u} hu => by have := hu.2; simpa using this
    have m5 : ∀ {u : ℂ}, u ∈ points (hb 0 1) ↔ 0 < u.im ∧ ‖u‖ < 1 := fun {u} => by rw [mem_hb]; simp
    refine ⟨fun u => Υ ((x : ℂ) + R₁ * u), ?_, ?_, ?_, ?_, ?_⟩
    · exact h.cht.diff.continuousOn.comp (by fun_prop) fun u hu => sub_ball h2 (m1 u (m4 hu))
    · intro u hu v hv e
      have e1 := h.cht.inj (sub_ball h2 (m1 u (m4 hu))) (sub_ball h2 (m1 v (m4 hv))) e
      exact mul_left_cancel₀ (by exact_mod_cast h1.ne' : (R₁ : ℂ) ≠ 0) (add_left_cancel e1)
    · exact h.cht.diff.comp (by fun_prop) fun u hu => sub_ball h2 (m1 u (m5.1 hu).2)
    · rw [vw_pts h h2]
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨b1, b2⟩ := m5.1 hu
        exact ⟨_, ⟨show 0 < ((x : ℂ) + R₁ * u).im by rw [m3]; positivity, m1 u b2⟩, rfl⟩
      · rintro ⟨ζ, ⟨b1, b2⟩, rfl⟩
        obtain ⟨u, b3, rfl⟩ := m2 ζ b2
        have b4 : 0 < ((x : ℂ) + R₁ * u).im := b1
        rw [m3] at b4
        exact ⟨u, m5.2 ⟨pos_of_mul_pos_right b4 h1.le, b3⟩, rfl⟩
    · ext w
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        have b1 : ‖((t : ℝ) : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht
        have b2 := m1 _ b1
        have b3 : (x : ℂ) + R₁ * (t : ℂ) = ((x + R₁ * t : ℝ) : ℂ) := by push_cast; ring
        have b4 : (Υ ((x : ℂ) + R₁ * (t : ℂ))).im = 0 := by
          rw [b3] at b2 ⊢; exact h.cht.real _ (real_mem.1 (sub_ball h2 b2))
        exact ⟨(Υ ((x : ℂ) + R₁ * (t : ℂ))).re, ⟨_, b2, of_im b4⟩, (of_im b4).symm⟩
      · rintro ⟨t, ⟨ζ, b1, b2⟩, rfl⟩
        obtain ⟨u, b3, rfl⟩ := m2 ζ b1
        have b4 := real_back h (sub_ball h2 b1) (by rw [b2]; simp)
        rw [m3] at b4
        have b5 := of_im ((mul_eq_zero.1 b4).resolve_left h1.ne')
        refine ⟨u, ⟨u.re, abs_lt.1 ?_, b5.symm⟩, b2⟩
        rw [b5, Complex.norm_real, Real.norm_eq_abs] at b3; exact b3

end

end IGBlueprint.Lib.N78_Mcc
