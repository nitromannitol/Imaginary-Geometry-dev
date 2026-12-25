import QuantumZipper.Proofs.Complex.KernelChordR

/-!
# 13.K, part A: a chart which carries the negative ray onto itself

A domain `S ⊆ ℍ` whose boundary contains the negative ray, seen in a chart `ψ : ℍ → S` which carries the negative ray onto itself. By Schwarz
reflection `ψ` becomes a chart of the doubled domain `dbl S` on `ℂ ∖ [0, ∞)` (used in part B with the kernel theorem).
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex Function
open QuantumZipper QuantumZipper.CA QuantumZipper.CA.Kernel
open scoped ComplexOrder

namespace MoT.S13K

/-- The open negative ray in the plane. -/
def negRay : Set ℂ := {z : ℂ | z.im = 0 ∧ z.re < 0}

/-- The domain, its mirror image, and the negative ray between them. -/
def dbl (S : Set ℂ) : Set ℂ := S ∪ (starRingEnd ℂ) '' S ∪ negRay

/-- `ψ` is a chart of `S` from `ℍ` which is continuous up to the negative ray and carries it onto itself. -/
structure RayChart (S : Set ℂ) (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ H
  bij : BijOn ψ H S
  sub : S ⊆ H
  cont : ContinuousOn ψ (H ∪ negRay)
  ray : BijOn ψ negRay negRay
  mono : ∀ x y : ℝ, x < y → y < 0 → (ψ x).re < (ψ y).re

theorem mem_slitNeg {z : ℂ} : z ∈ slitNeg ↔ z.im ≠ 0 ∨ z.re < 0 := by
  show -z ∈ slitPlane ↔ _
  rw [mem_slitPlane_iff, neg_re, neg_im, neg_ne_zero, or_comm, neg_pos]

theorem negRay_eq {z : ℂ} (hz : z ∈ negRay) : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz.1])

theorem ofReal_mem_negRay {x : ℝ} (hx : x < 0) : (x : ℂ) ∈ negRay := ⟨by simp, by simpa using hx⟩

section Double

variable {S : Set ℂ} {ψ : ℂ → ℂ}

theorem refl_upper {z : ℂ} (hz : 0 ≤ z.im) : schwarzReflect ψ z = ψ z := by simp [schwarzReflect, hz]

theorem refl_lower {z : ℂ} (hz : z.im < 0) : schwarzReflect ψ z = (starRingEnd ℂ) (ψ ((starRingEnd ℂ) z)) := by
  simp [schwarzReflect, not_le.2 hz]

theorem conj_mem_H {z : ℂ} (hz : z.im < 0) : (starRingEnd ℂ) z ∈ H := by show 0 < ((starRingEnd ℂ) z).im; rw [conj_im]; linarith

theorem RayChart.diff_refl (h : RayChart S ψ) : DifferentiableOn ℂ (schwarzReflect ψ) slitNeg := by
  have hup : ∀ z ∈ H, DifferentiableAt ℂ (schwarzReflect ψ) z := fun z hz =>
    ((h.diff z hz).differentiableAt (isOpen_H.mem_nhds hz)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_H.mem_nhds hz) fun w (hw : 0 < w.im) => refl_upper hw.le)
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy z.im 0 with h0 | h0 | h0
  · have h1 := (h.diff _ (conj_mem_H h0)).differentiableAt (isOpen_H.mem_nhds (conj_mem_H h0))
    have h2 : DifferentiableAt ℂ ((starRingEnd ℂ) ∘ ψ ∘ (starRingEnd ℂ)) z := by
      have := h1.conj_conj
      rwa [conj_conj] at this
    exact h2.congr_of_eventuallyEq (eventually_of_mem ((isOpen_lt continuous_im continuous_const).mem_nhds h0) fun w (hw : w.im < 0) => refl_lower hw)
  · have hx : z.re < 0 := (mem_slitNeg.1 hz).resolve_left (not_not.2 h0)
    have ez : z = (z.re : ℂ) := negRay_eq ⟨h0, hx⟩
    set x := z.re
    have hb : ∀ w ∈ ball (x : ℂ) (-x), w.re < 0 := fun w hw => by
      have h1 : |(w - x).re| < -x := (abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hw)
      rw [sub_re, ofReal_re] at h1
      linarith [(abs_lt.1 h1).2]
    obtain ⟨G, hG, hGe, hGc⟩ := exists_reflection_extension (g := ψ) (x := x) (r := -x) (h.diff.mono inter_subset_left)
      (h.cont.mono fun w hw => by
        rcases (show (0:ℝ) ≤ w.im from hw.1).lt_or_eq with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1.symm, hb w hw.2⟩)
      fun w hw hw0 => (h.ray.mapsTo ⟨hw0, hb w hw⟩).1
    have hm : (x : ℂ) ∈ ball (x : ℂ) (-x) := mem_ball_self (by linarith)
    rw [ez]
    refine ((hG _ hm).differentiableAt (isOpen_ball.mem_nhds hm)).congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hm) fun w hw => ?_)
    rcases le_or_gt 0 w.im with h1 | h1
    · rw [refl_upper h1, hGe ⟨h1, hw⟩]
    · have h2 := hGc _ (conj_mem_ball_ofReal hw)
      rw [conj_conj] at h2
      rw [refl_lower h1, h2, hGe ⟨H_subset_Hbar (conj_mem_H h1), conj_mem_ball_ofReal hw⟩]
  · exact hup z h0

theorem RayChart.bij_refl (h : RayChart S ψ) : BijOn (schwarzReflect ψ) slitNeg (dbl S) := by
  have hS : ∀ z ∈ S, 0 < z.im := fun z hz => h.sub hz
  have cases : ∀ z ∈ slitNeg, z ∈ H ∨ z ∈ negRay ∨ z.im < 0 := fun z hz => by
    rcases lt_trichotomy z.im 0 with h0 | h0 | h0
    · exact Or.inr (Or.inr h0)
    · exact Or.inr (Or.inl ⟨h0, (mem_slitNeg.1 hz).resolve_left (not_not.2 h0)⟩)
    · exact Or.inl h0
  have e1 : ∀ z ∈ H, schwarzReflect ψ z = ψ z := fun z hz => refl_upper (le_of_lt hz)
  have e2 : ∀ z ∈ negRay, schwarzReflect ψ z = ψ z := fun z hz => refl_upper hz.1.ge
  have i1 : ∀ z ∈ H, 0 < (schwarzReflect ψ z).im := fun z hz => by rw [e1 z hz]; exact hS _ (h.bij.mapsTo hz)
  have i2 : ∀ z ∈ negRay, (schwarzReflect ψ z).im = 0 := fun z hz => by rw [e2 z hz]; exact (h.ray.mapsTo hz).1
  have i3 : ∀ z : ℂ, z.im < 0 → (schwarzReflect ψ z).im < 0 := fun z hz => by
    rw [refl_lower hz, conj_im]; linarith [hS _ (h.bij.mapsTo (conj_mem_H hz))]
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, ?_⟩
  · rcases cases z hz with h1 | h1 | h1
    · rw [e1 z h1]; exact Or.inl (Or.inl (h.bij.mapsTo h1))
    · rw [e2 z h1]; exact Or.inr (h.ray.mapsTo h1)
    · rw [refl_lower h1]; exact Or.inl (Or.inr (mem_image_of_mem _ (h.bij.mapsTo (conj_mem_H h1))))
  · have eim := congrArg im e
    rcases cases z hz with h1 | h1 | h1 <;> rcases cases w hw with h2 | h2 | h2
    · rw [e1 z h1, e1 w h2] at e; exact h.bij.injOn h1 h2 e
    · linarith [i1 z h1, i2 w h2]
    · linarith [i1 z h1, i3 w h2]
    · linarith [i2 z h1, i1 w h2]
    · rw [e2 z h1, e2 w h2] at e; exact h.ray.injOn h1 h2 e
    · linarith [i2 z h1, i3 w h2]
    · linarith [i3 z h1, i1 w h2]
    · linarith [i3 z h1, i2 w h2]
    · rw [refl_lower h1, refl_lower h2] at e
      exact (starRingEnd ℂ).injective (h.bij.injOn (conj_mem_H h1) (conj_mem_H h2) ((starRingEnd ℂ).injective e))
  · rintro z ((hz | ⟨w, hw, rfl⟩) | hz)
    · obtain ⟨u, hu, rfl⟩ := h.bij.surjOn hz
      exact ⟨u, mem_slitNeg.2 (Or.inl (ne_of_gt hu)), e1 u hu⟩
    · obtain ⟨u, hu, rfl⟩ := h.bij.surjOn hw
      have hu' : 0 < u.im := hu
      have h1 : ((starRingEnd ℂ) u).im < 0 := by rw [conj_im]; linarith
      exact ⟨(starRingEnd ℂ) u, mem_slitNeg.2 (Or.inl h1.ne), by rw [refl_lower h1, conj_conj]⟩
    · obtain ⟨u, hu, rfl⟩ := h.ray.surjOn hz
      exact ⟨u, mem_slitNeg.2 (Or.inr hu.2), e2 u hu⟩

theorem neg_one_mem_slitNeg : (-1 : ℂ) ∈ slitNeg := mem_slitNeg.2 (Or.inr (by simp))

/-- The derivative of the reflected chart at `-1` is positive. -/
theorem RayChart.deriv_pos (h : RayChart S ψ) : 0 < deriv (schwarzReflect ψ) (-1) := by
  have hd := (h.diff_refl _ neg_one_mem_slitNeg).differentiableAt (isOpen_slitNeg.mem_nhds neg_one_mem_slitNeg)
  have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_slitNeg h.diff_refl h.bij_refl.injOn neg_one_mem_slitNeg
  have hv : ∀ x : ℝ, x < 0 → schwarzReflect ψ (x : ℂ) = (((ψ x).re : ℝ) : ℂ) := fun x hx => by
    rw [refl_upper (by simp)]; exact negRay_eq (h.ray.mapsTo (ofReal_mem_negRay hx))
  have hd' : HasDerivAt (schwarzReflect ψ) (deriv (schwarzReflect ψ) (-1)) (((-1 : ℝ) : ℝ) : ℂ) := by simpa using hd.hasDerivAt
  have h1 := hd'.comp_ofReal
  have hN : Iio (0:ℝ) ∈ 𝓝 (-1 : ℝ) := Iio_mem_nhds (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ => (((ψ x).re : ℝ) : ℂ)) (deriv (schwarzReflect ψ) (-1)) (-1) :=
    h1.congr_of_eventuallyEq (eventually_of_mem hN fun x hx => (hv x hx).symm)
  have h3 : HasDerivAt (fun x : ℝ => (ψ x).re) (deriv (schwarzReflect ψ) (-1)).re (-1) := by
    have := reCLM.hasFDerivAt.comp_hasDerivAt (-1 : ℝ) h2
    exact this
  have h4 : HasDerivAt (fun _ : ℝ => (0:ℝ)) (deriv (schwarzReflect ψ) (-1)).im (-1) := by
    have := imCLM.hasFDerivAt.comp_hasDerivAt (-1 : ℝ) h2
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => (ofReal_im (ψ x).re).symm)
  have h5 : (deriv (schwarzReflect ψ) (-1)).im = 0 := h4.unique (hasDerivAt_const _ _)
  have h6 : 0 ≤ (deriv (schwarzReflect ψ) (-1)).re := by
    have hm : MonotoneOn (fun x : ℝ => (ψ x).re) (Iio 0) := fun x hx y hy hxy => by
      rcases hxy.lt_or_eq with h1 | rfl
      · exact (h.mono x y h1 hy).le
      · exact le_rfl
    rw [← h3.deriv, ← derivWithin_of_mem_nhds hN]
    exact hm.derivWithin_nonneg
  refine Complex.lt_def.2 ⟨lt_of_le_of_ne h6 fun h0 => hne (Complex.ext h0.symm h5), h5.symm⟩

end Double

end MoT.S13K
