import InteractingSLE.Spec.Sec5.Aux61TwoSReflect
import InteractingSLE.Spec.Supplement.Aux10FullReflect
import InteractingSLE.Spec.Supplement.Aux10FullAux

/-!
# Reflected maps on a thin rectangle around a real segment

For the image chain (`N4_1Chain`). `Refl G a b ρ M`: `G` is holomorphic, injective and bounded by `M` on the rectangle
`rect a b ρ` around `[a, b]`, symmetric under conjugation, sends the upper part up, is real on the real line, and has a
positive derivative there. `refl_of_upper` produces it from a bounded injective holomorphic function on the upper part
whose imaginary part tends to zero at the real line. The Cauchy estimates for the first three derivatives follow.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE InteractingSLE.ConformalImage
open InteractingSLE.Aux10 (rect isOpen_rect convex_rect conj_mem_rect re_mem_rect rect_mono exists_near_of_mem_rect)
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N4_1Chain

/-- A reflected conformal map on the rectangle around `[a, b]`. -/
structure Refl (G : ℂ → ℂ) (a b ρ M : ℝ) : Prop where
  ab : a < b
  pos : 0 < ρ
  diff : DifferentiableOn ℂ G (rect a b ρ)
  symm : ∀ w ∈ rect a b ρ, G (conj w) = conj (G w)
  upper : ∀ w ∈ rect a b ρ, 0 < w.im → 0 < (G w).im
  real : ∀ x : ℝ, (x : ℂ) ∈ rect a b ρ → (G x).im = 0
  dpos : ∀ x : ℝ, (x : ℂ) ∈ rect a b ρ → (deriv G x).im = 0 ∧ 0 < (deriv G x).re
  inj : InjOn G (rect a b ρ)
  bound : ∀ w ∈ rect a b ρ, ‖G w‖ ≤ M

theorem ofReal_mem_rect {a b ρ x : ℝ} : (x : ℂ) ∈ rect a b ρ ↔ a - ρ < x ∧ x < b + ρ ∧ 0 < ρ := by
  simp [rect]

theorem ball_subset_rect {a b ρ x : ℝ} (hx : x ∈ Icc a b) : ball (x : ℂ) ρ ⊆ rect a b ρ := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h1 := (Complex.abs_re_le_norm (w - x)).trans_lt hw
  have h2 := (Complex.abs_im_le_norm (w - x)).trans_lt hw
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at h1 h2
  rw [abs_lt] at h1
  exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2], h2⟩

theorem refl_of_upper {Ξ : ℂ → ℂ} {a b ρ M : ℝ} (hab : a < b) (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ Ξ (H ∩ rect a b ρ)) (hm : MapsTo Ξ (H ∩ rect a b ρ) H)
    (hi : InjOn Ξ (H ∩ rect a b ρ))
    (him : ∀ x : ℝ, (x : ℂ) ∈ rect a b ρ → Tendsto (fun w => (Ξ w).im) (𝓝[H] (x : ℂ)) (𝓝 0))
    (hM : ∀ w ∈ H ∩ rect a b ρ, ‖Ξ w‖ ≤ M) : Refl (reflectMapOut Ξ) a b ρ M := by
  set P := rect a b ρ with hP
  have hPo : IsOpen P := isOpen_rect a b ρ
  set G := reflectMapOut Ξ with hG
  have hup : ∀ w, 0 < w.im → G w = Ξ w := fun w hw => reflectMapOut_of_pos Ξ hw
  have hlow : ∀ w, w.im < 0 → G w = conj (Ξ (conj w)) := fun w hw => reflectMapOut_of_neg Ξ hw
  -- the local reflections
  have hloc : ∀ x : ℝ, (x : ℂ) ∈ P → ∃ F, ∃ ε > 0, ball (x : ℂ) ε ⊆ P ∧
      Sec5.Aux61TwoS.IsPosReflect Ξ F x ε ∧ EqOn G F (ball (x : ℂ) ε) := by
    intro x hx
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 hPo _ hx
    have hsub : H ∩ ball (x : ℂ) ε ⊆ H ∩ P := inter_subset_inter_right _ hs
    obtain ⟨F, hF⟩ := Sec5.Aux61TwoS.exists_isPosReflect hε (hd.mono hsub) (hm.mono_left hsub) (hi.mono hsub)
      fun y hy => him y (hs hy)
    refine ⟨F, ε, hε, hs, hF, fun w hw => ?_⟩
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hcw : conj w ∈ ball (x : ℂ) ε := QuantumZipper.CA.conj_mem_ball_ofReal hw
      rw [hlow w h, ← hF.eqOn ⟨show 0 < (conj w).im by simpa using h, hcw⟩, hF.conj_eq w hw, Complex.conj_conj]
    · have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [h])
      have ht := hF.tendsto (y := w.re) (by rwa [hwre])
      rw [hwre] at ht
      have hne : (𝓝[H] w).NeBot := by
        rw [← hwre]
        exact FiniteEndpoint.neBot_nhdsWithin_H (by simp)
      rw [hG, reflectMapOut_of_eq Ξ h]
      exact ht.limUnder_eq
    · rw [hup w h, hF.eqOn ⟨h, hw⟩]
  have hat : ∀ w ∈ P, DifferentiableAt ℂ G w := by
    intro w hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hcw : conj w ∈ H ∩ P := ⟨show 0 < (conj w).im by simpa using h, conj_mem_rect hw⟩
      have h1 : DifferentiableAt ℂ Ξ (conj w) :=
        hd.differentiableAt ((QuantumZipper.isOpen_H.inter hPo).mem_nhds hcw)
      have h2 : DifferentiableAt ℂ (conj ∘ Ξ ∘ conj) w := by
        have := h1.conj_conj
        rwa [Complex.conj_conj] at this
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with u hu
      exact hlow u hu
    · have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [h])
      obtain ⟨F, ε, hε, -, hF, hEq⟩ := hloc w.re (by rwa [hwre])
      have hFd := hF.diff
      rw [hwre] at hFd hEq
      have h1 : DifferentiableAt ℂ F w := hFd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))
      exact h1.congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)))
    · have h1 : DifferentiableAt ℂ Ξ w := hd.differentiableAt ((QuantumZipper.isOpen_H.inter hPo).mem_nhds ⟨h, hw⟩)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with u hu
      exact hup u hu
  have hdiff : DifferentiableOn ℂ G P := fun w hw => (hat w hw).differentiableWithinAt
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ P → (G x).im = 0 := by
    intro x hx
    obtain ⟨F, ε, hε, -, hF, hEq⟩ := hloc x hx
    rw [hEq (mem_ball_self hε)]
    exact hF.im_eq_zero (mem_ball_self hε)
  have hsymm : ∀ w ∈ P, G (conj w) = conj (G w) := by
    intro w hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · rw [hlow w h, hup _ (by simpa using h), Complex.conj_conj]
    · have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [h])
      rw [Complex.conj_eq_iff_im.2 h, eq_comm]
      have := hreal w.re (by rwa [hwre])
      rw [hwre] at this
      exact Complex.conj_eq_iff_im.2 this
    · rw [hup w h, hlow _ (by simpa using h), Complex.conj_conj]
  have hupper : ∀ w ∈ P, 0 < w.im → 0 < (G w).im := fun w hw h => by
    rw [hup w h]
    exact hm ⟨h, hw⟩
  have hdpos : ∀ x : ℝ, (x : ℂ) ∈ P → (deriv G x).im = 0 ∧ 0 < (deriv G x).re := by
    intro x hx
    obtain ⟨F, ε, hε, -, hF, hEq⟩ := hloc x hx
    rw [(hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε))).deriv_eq]
    exact hF.deriv_pos (mem_ball_self hε)
  have hlower : ∀ w ∈ P, w.im < 0 → (G w).im < 0 := fun w hw h => by
    have h1 := hupper _ (conj_mem_rect hw) (by simpa using h)
    rw [hsymm w hw, Complex.conj_im] at h1
    linarith
  have hz : ∀ w ∈ P, w.im = 0 → (G w).im = 0 := fun w hw h => by
    have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [h])
    have := hreal w.re (by rwa [hwre])
    rwa [hwre] at this
  have hmono := Aux10.strictMonoOn_re_of_deriv_pos hPo hdiff (x₁ := a - ρ) (x₂ := b + ρ)
    (fun x hx => ofReal_mem_rect.2 ⟨hx.1, hx.2, hρ⟩)
    fun x hx => (hdpos x (ofReal_mem_rect.2 ⟨hx.1, hx.2, hρ⟩)).2
  have hinj : InjOn G P := by
    intro u hu v hv huv
    have hs : ∀ w ∈ P, (0 < w.im ↔ 0 < (G w).im) ∧ (w.im < 0 ↔ (G w).im < 0) := by
      intro w hw
      rcases lt_trichotomy w.im 0 with h | h | h
      · have := hlower w hw h
        constructor <;> constructor <;> intro <;> linarith
      · have := hz w hw h
        constructor <;> constructor <;> intro <;> linarith
      · have := hupper w hw h
        constructor <;> constructor <;> intro <;> linarith
    rcases lt_trichotomy u.im 0 with h | h | h
    · have hv0 : v.im < 0 := (hs v hv).2.2 (huv ▸ (hs u hu).2.1 h)
      rw [hlow u h, hlow v hv0] at huv
      have h1 := hi ⟨show 0 < (conj u).im by simpa using h, conj_mem_rect hu⟩
        ⟨show 0 < (conj v).im by simpa using hv0, conj_mem_rect hv⟩ ((starRingEnd ℂ).injective huv)
      exact (starRingEnd ℂ).injective h1
    · have hv0 : v.im = 0 := by
        have h1 := hz u hu h
        rw [huv] at h1
        rcases lt_trichotomy v.im 0 with h' | h' | h'
        · exact absurd h1 (ne_of_lt (hlower v hv h'))
        · exact h'
        · exact absurd h1 (ne_of_gt (hupper v hv h'))
      have hure : ((u.re : ℝ) : ℂ) = u := Complex.ext (by simp) (by simp [h])
      have hvre : ((v.re : ℝ) : ℂ) = v := Complex.ext (by simp) (by simp [hv0])
      have h1 : u.re = v.re := hmono.injOn ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩ (by
        show (G ((u.re : ℝ) : ℂ)).re = (G ((v.re : ℝ) : ℂ)).re
        rw [hure, hvre, huv])
      rw [← hure, ← hvre, h1]
    · have hv0 : 0 < v.im := (hs v hv).1.2 (huv ▸ (hs u hu).1.1 h)
      rw [hup u h, hup v hv0] at huv
      exact hi ⟨h, hu⟩ ⟨hv0, hv⟩ huv
  refine ⟨hab, hρ, hdiff, hsymm, hupper, hreal, hdpos, hinj, fun w hw => ?_⟩
  rcases lt_trichotomy w.im 0 with h | h | h
  · rw [hlow w h, Complex.norm_conj]
    exact hM _ ⟨show 0 < (conj w).im by simpa using h, conj_mem_rect hw⟩
  · have hc : ContinuousAt G w := (hat w hw).continuousAt
    have hwre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [h])
    have hne : (𝓝[H] w).NeBot := by
      rw [← hwre]
      exact FiniteEndpoint.neBot_nhdsWithin_H (by simp)
    refine le_of_tendsto ((hc.tendsto.mono_left nhdsWithin_le_nhds).norm : Tendsto _ (𝓝[H] w) _) ?_
    filter_upwards [inter_mem_nhdsWithin H (hPo.mem_nhds hw)] with u hu
    rw [hup u hu.1]
    exact hM u hu
  · rw [hup w h]
    exact hM w ⟨h, hw⟩

namespace Refl

variable {G : ℂ → ℂ} {a b ρ M : ℝ}

theorem mem (h : Refl G a b ρ M) {x : ℝ} (hx : x ∈ Icc a b) : (x : ℂ) ∈ rect a b ρ :=
  ball_subset_rect hx (mem_ball_self h.pos)

theorem lower (h : Refl G a b ρ M) {w : ℂ} (hw : w ∈ rect a b ρ) (h0 : w.im < 0) : (G w).im < 0 := by
  have h1 := h.upper _ (conj_mem_rect hw) (by simpa using h0)
  rw [h.symm w hw, Complex.conj_im] at h1
  linarith

theorem strictMono (h : Refl G a b ρ M) : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (a - ρ) (b + ρ)) :=
  Aux10.strictMonoOn_re_of_deriv_pos (isOpen_rect a b ρ) h.diff
    (fun _ hx => ofReal_mem_rect.2 ⟨hx.1, hx.2, h.pos⟩)
    fun x hx => (h.dpos x (ofReal_mem_rect.2 ⟨hx.1, hx.2, h.pos⟩)).2

/-- Cauchy's estimate for all derivatives, on the half-size rectangle. -/
theorem norm_iteratedDeriv_le (h : Refl G a b ρ M) (n : ℕ) {w : ℂ} (hw : w ∈ rect a b (ρ / 2)) :
    ‖iteratedDeriv n G w‖ ≤ n.factorial * M / (ρ / 4) ^ n := by
  have hρ := h.pos
  have hsub : closedBall w (ρ / 4) ⊆ rect a b ρ := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    have h1 := (Complex.abs_re_le_norm (u - w)).trans hu
    have h2 := (Complex.abs_im_le_norm (u - w)).trans hu
    rw [Complex.sub_re, abs_le] at h1
    rw [Complex.sub_im] at h2
    obtain ⟨hw1, hw2, hw3⟩ := hw
    refine ⟨by linarith [h1.1], by linarith [h1.2], ?_⟩
    have := abs_sub_abs_le_abs_sub u.im w.im
    linarith
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) ?_
    fun z hz => h.bound z (hsub (sphere_subset_closedBall hz))
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball w (by positivity)]
  exact h.diff.mono hsub

end Refl

end IGBlueprint.Lib.N4_1Chain
