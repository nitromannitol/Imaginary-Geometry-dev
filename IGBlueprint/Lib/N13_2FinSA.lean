import IGBlueprint.Lib.N5_4FinScale
import QuantumZipper.Proofs.Thm18.A1RPick

/-!
# Node 13.2: the driver of a simple arc

`exists_drive`: a simple arc from `0` into the half-plane is a Loewner chain with a continuous driver, its end
included. `harnack`: a holomorphic map of a disk into the half-plane keeps a part of the height of the center.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N13_2Fin

open QuantumZipper (H Hbar IsForwardSol fwdHull fwdMap fwdMapInv)
open InteractingSLE (fillH IsLoewnerTraceLT)

/-- A simple arc from `0` into the half-plane. -/
structure SArc (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  inj : InjOn γ (Icc 0 1)
  zero : γ 0 = 0
  mem : MapsTo γ (Ioc 0 1) H

/-- The arc in capacity time, with its driver. -/
structure Drv (U : ℝ → ℝ) (τ : ℝ) (η : ℝ → ℂ) : Prop where
  hU : Continuous U
  hU0 : U 0 = 0
  hτ : 0 < τ
  cont : ContinuousOn η (Icc 0 τ)
  zero : η 0 = 0
  hull : ∀ T ∈ Icc 0 τ, fwdHull U T = fillH (η '' Icc 0 T)
  hull_end : fwdHull U τ ⊆ η '' Icc 0 τ

theorem SArc.fill {γ : ℝ → ℂ} (h : SArc γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fillH (γ '' Icc 0 t) = γ '' Ioc 0 t :=
  InteractingSLE.YuanCharacterisation.fillH_image_eq ht.1 (h.cont.mono (Icc_subset_Icc_right ht.2))
    (h.inj.mono (Icc_subset_Icc_right ht.2)) (by rw [h.zero]; simp) fun _ hu => h.mem ⟨hu.1, hu.2.trans ht.2⟩

/-- **A simple arc has a driver.** -/
theorem SArc.exists_drive {γ : ℝ → ℂ} (h : SArc γ) :
    ∃ U τ η, Drv U τ η ∧ η '' Icc 0 τ = γ '' Icc 0 1 ∧ η τ = γ 1 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmono : StrictMonoOn (fun t => fillH (γ '' Icc 0 t)) (Icc 0 1) := by
    intro s hs t ht hst
    refine lt_of_le_of_ne (InteractingSLE.fillH_mono (image_mono (Icc_subset_Icc_right hst.le)))
      fun e => ?_
    have e' : fillH (γ '' Icc 0 s) = fillH (γ '' Icc 0 t) := e
    have h1 : γ t ∈ γ '' Ioc 0 t := ⟨t, ⟨hs.1.trans_lt hst, le_rfl⟩, rfl⟩
    rw [← h.fill ht, ← e', h.fill hs] at h1
    obtain ⟨u, hu, hue⟩ := h1
    have := h.inj ⟨hu.1.le, hu.2.trans hs.2⟩ ht hue
    linarith [hu.2]
  obtain ⟨U, hU, hU0, σ, hσ0, hσm, hσc, hσh⟩ :=
    InteractingSLE.YuanCharacterisation.exists_loewner_of_simpleApprox (η := γ) (S := 1)
      zero_lt_one h.cont h.zero hmono (γ := fun _ => γ) (fun _ => ⟨h.cont, h.inj, h.zero, h.mem⟩)
      (fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu)
  obtain ⟨ι, hιc, hιm, hισ, hσι, hιmono⟩ :=
    InteractingSLE.Aux10.exists_clock_inv zero_le_one hσm hσc hσ0
  have hτ : 0 < σ 1 := by rw [← hσ0]; exact hσm h01 h11 zero_lt_one
  have hτ' : σ 1 ∈ Icc 0 (σ 1) := ⟨hτ.le, le_rfl⟩
  have hι0 : ι 0 = 0 := by have := hισ 0 h01; rwa [hσ0] at this
  have hι1 : ι (σ 1) = 1 := hισ 1 h11
  have himg : ∀ T ∈ Icc 0 (σ 1), ι '' Icc 0 T = Icc 0 (ι T) := fun T hT => by
    rw [(hιc.mono (Icc_subset_Icc_right hT.2)).image_Icc_of_monotoneOn hT.1
      (hιmono.mono (Icc_subset_Icc_right hT.2)), hι0]
  have hh : ∀ T ∈ Icc 0 (σ 1), fwdHull U T = fillH ((γ ∘ ι) '' Icc 0 T) := fun T hT => by
    have h2 := hσh (ι T) (hιm hT)
    rw [hσι T hT] at h2
    rw [h2, image_comp, himg T hT]
  refine ⟨U, σ 1, γ ∘ ι, ⟨hU, hU0, hτ, h.cont.comp hιc hιm, by simp [hι0, h.zero], hh, ?_⟩, ?_, by simp [hι1]⟩
  · rw [hh _ hτ', image_comp, himg _ hτ', hι1, h.fill h11]
    exact image_mono Ioc_subset_Icc_self
  · rw [image_comp, himg _ hτ', hι1]

/-- **A lower bound for the height.** -/
theorem harnack {φ : ℂ → ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ φ (ball c R))
    (hm : MapsTo φ (ball c R) H) (hz : ‖z - c‖ ≤ 2 / 3 * R) : (φ c).im * (5 / 36) ≤ (φ z).im := by
  set ζ : ℂ := (z - c) / R with hζ
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hζn : ‖ζ‖ ≤ 2 / 3 := by
    rw [hζ, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR]; exact hz
  have hζb : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hne : (1 : ℂ) - ζ ≠ 0 := fun h => by
    have : ζ = 1 := by linear_combination -h
    rw [this] at hζn; norm_num at hζn
  set A : ℂ → ℂ := fun u => c + R * ((u - I) / (u + I)) with hA
  have hI : ∀ u ∈ H, u + I ≠ 0 := fun u hu h => by
    have h1 := congrArg Complex.im h
    simp only [add_im, I_im, zero_im] at h1
    have h2 : 0 < u.im := hu
    linarith
  have hAm : MapsTo A H (ball c R) := fun u hu => by
    have h1 := QuantumZipper.R18.A1R.norm_sub_lt_norm_sub_conj (w := u) (p := I) hu (by simp)
    rw [conj_I, sub_neg_eq_add] at h1
    rw [mem_ball_iff_norm, hA]
    simp only [add_sub_cancel_left]
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_div]
    exact mul_lt_of_lt_one_right hR ((div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1)
  have hAd : DifferentiableOn ℂ A H := fun u hu => by
    refine (DifferentiableAt.const_add _ (DifferentiableAt.const_mul ?_ _)).differentiableWithinAt
    exact (differentiableAt_id.sub_const _).div (differentiableAt_id.add_const _) (hI u hu)
  have hu := QuantumZipper.R18.A1R.cay_mem_H hζb
  have h := QuantumZipper.R18.A1R.im_ge_of_mapsTo_H (hd.comp hAd hAm) (hm.comp hAm) hu
  have e1 : A I = c := by simp [hA]
  have e0 : QuantumZipper.R18.A1R.cay ζ + I = 2 * I / (1 - ζ) := by
    unfold QuantumZipper.R18.A1R.cay
    field_simp
    ring
  have e2 : A (QuantumZipper.R18.A1R.cay ζ) = z := by
    have e3 : QuantumZipper.R18.A1R.cay ζ - I = 2 * I * ζ / (1 - ζ) := by
      unfold QuantumZipper.R18.A1R.cay
      field_simp
      ring
    show c + R * ((QuantumZipper.R18.A1R.cay ζ - I) / (QuantumZipper.R18.A1R.cay ζ + I)) = z
    rw [e0, e3, div_div_div_cancel_right₀ hne, mul_div_cancel_left₀ _ (by simp), hζ]
    field_simp
    ring
  simp only [Function.comp_apply, e1, e2] at h
  refine le_trans ?_ h
  have hc : 0 < (φ c).im := hm (mem_ball_self hR)
  rw [e0, QuantumZipper.R18.A1R.cay_im, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have hn : 0 < ‖1 - ζ‖ := norm_pos_iff.2 hne
  rw [norm_div, norm_mul, norm_I, normSq_eq_norm_sq, normSq_eq_norm_sq]
  simp only [Complex.norm_ofNat, mul_one, div_pow]
  rw [div_div_div_cancel_right₀ (by positivity)]
  nlinarith [norm_nonneg ζ]

end IGBlueprint.Lib.N13_2Fin
