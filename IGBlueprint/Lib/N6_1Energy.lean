import IGBlueprint.Lib.N6_1Ball
import IGBlueprint.Lib.N6_1

/-!
# Node 6.1: the energy of a pair of real points in an alive disc

Step 4 of the printed proof (IG.tex 2280–2295). `Distortion K` is item 2 of the node (a distortion
bound for univalent maps of the unit disc, `F z = g(z)²/(z² g'(z)) = 1 + O(z²)`), taken here as a
hypothesis. If every point of the disc of radius `ρ` around the real point `c` is alive at time
`t`, the Loewner map is univalent on that disc, and for a real `x` with `|x − c| ≤ ρ/2`

  `∫₀ᵗ (1/(g_s(x) − w_s) − 1/(g_s(c) − w_s))² ds ≤ (K/2) ((x − c)/ρ)²`

(`energy_pair_le`): the left side is `½ log F((x − c)/ρ)` for the normalized map (Loewner energy
identity `loewner_energy`), and `log F ≤ F − 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE MartChar MartChar.RealFlow
open QuantumZipper (IsForwardSol fwdMap logDerivFwd)

/-- **Item 2 of node 6.1** (distortion of univalent maps of the unit disc), as a hypothesis. -/
def Distortion (K : ℝ) : Prop :=
  ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) → InjOn h (ball 0 1) → h 0 = 0 → deriv h 0 = 1 →
    ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 2 → ‖h z ^ 2 / (z ^ 2 * deriv h z) - 1‖ ≤ K * ‖z‖ ^ 2

section Real

variable {w : ℝ → ℝ}

/-- The forward solution of an alive real point, in complex form. -/
theorem isForwardSol_cflow (hw : Continuous w) {x t : ℝ} (h : Alive w x t) :
    IsForwardSol w (x : ℂ) t (fun s => (cflow w x s : ℂ)) := by
  have hX := h.isPosSol hw
  refine ⟨Complex.continuous_ofReal.comp_continuousOn hX.1, fun s hs => ?_⟩
  refine ⟨Complex.ofReal_ne_zero.2 (hX.2 s hs).1.ne', ?_⟩
  have hI : ∫ r in (0 : ℝ)..s, 2 / (cflow w x r : ℂ) = ((∫ r in (0 : ℝ)..s, 2 / cflow w x r : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun r _ => ?_
    show 2 / (cflow w x r : ℂ) = ((2 / cflow w x r : ℝ) : ℂ)
    simp
  show (cflow w x s : ℂ) = _
  rw [hI, (hX.2 s hs).2]
  push_cast
  ring

theorem fwdMap_real (hw : Continuous w) {x t : ℝ} (h : Alive w x t) (ht : 0 ≤ t) :
    fwdMap w t (x : ℂ) = (cflow w x t : ℂ) :=
  fwdMap_eq_of_isForwardSol hw (isForwardSol_cflow hw h) ⟨ht, le_rfl⟩

/-- The spatial derivative of the flow at an alive real point. -/
def dflow (w : ℝ → ℝ) (x t : ℝ) : ℝ := Real.exp (-∫ r in (0 : ℝ)..t, 2 / cflow w x r ^ 2)

theorem deriv_fwdMap_real (hw : Continuous w) {x t : ℝ} (h : Alive w x t) (ht : 0 ≤ t) :
    deriv (fwdMap w t) (x : ℂ) = (dflow w x t : ℂ) := by
  have hu := isForwardSol_cflow hw h
  obtain ⟨δ, hδ, hlow, hmem⟩ := ZhanGT4.exists_aliveDisc_self hu ht
  rw [ZhanGT4.deriv_fwdMap_aliveDisc hw hu hδ hlow hmem ⟨ht, le_rfl⟩, logDerivFwd, dflow]
  have e : ∫ s in (0 : ℝ)..t, (2 : ℂ) / fwdMap w s (x : ℂ) ^ 2 =
      ((∫ s in (0 : ℝ)..t, 2 / cflow w x s ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    rw [fwdMap_eq_of_isForwardSol hw hu hs]
    push_cast
    ring
  rw [e, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

theorem dflow_pos (x t : ℝ) : 0 < dflow w x t := Real.exp_pos _

theorem hasDerivAt_dflow (hw : Continuous w) {x T u : ℝ} (h : Alive w x T) (hu : u ∈ Ioo 0 T) :
    HasDerivAt (dflow w x) (-2 * dflow w x u / (gImg w x u - w u) ^ 2) u := by
  have hc : ContinuousOn (fun r => 2 / cflow w x r ^ 2) (Icc 0 T) :=
    continuousOn_const.div ((h.isPosSol hw).1.pow 2) fun r hr => pow_ne_zero 2 (h.cflow_pos hw hr).ne'
  have hmem : Icc 0 T ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  have hint : IntervalIntegrable (fun r => 2 / cflow w x r ^ 2) volume 0 u :=
    (hc.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le
  have hmeas : StronglyMeasurableAtFilter (fun r => 2 / cflow w x r ^ 2) (𝓝 u) volume :=
    hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u |>.filter_mono
      (by rw [nhdsWithin_eq_nhds.2 hmem])
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas (hc.continuousAt hmem)
  have h2 := (hd.neg).exp
  have e : (fun r => Real.exp ((-fun u => ∫ (y : ℝ) in 0..u, 2 / cflow w x y ^ 2) r)) = dflow w x :=
    funext fun r => rfl
  rw [e] at h2
  refine h2.congr_deriv ?_
  rw [gImg, add_sub_cancel_left]
  show dflow w x u * -(2 / cflow w x u ^ 2) = _
  ring

theorem continuousOn_dflow (hw : Continuous w) {x t : ℝ} (h : Alive w x t) (ht : 0 ≤ t) :
    ContinuousOn (dflow w x) (Icc 0 t) := by
  have hc : ContinuousOn (fun r => 2 / cflow w x r ^ 2) (Icc 0 t) :=
    continuousOn_const.div ((h.isPosSol hw).1.pow 2) fun r hr => pow_ne_zero 2 (h.cflow_pos hw hr).ne'
  have hp : ContinuousOn (fun u => ∫ r in (0 : ℝ)..u, 2 / cflow w x r ^ 2) (uIcc 0 t) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le ht]; exact hc.integrableOn_Icc)
  rw [uIcc_of_le ht] at hp
  exact (hp.neg).rexp

theorem gImg_zero (hw : Continuous w) {x t : ℝ} (h : Alive w x t) (ht : 0 ≤ t) : gImg w x 0 = x := by
  rw [h.gImg_eq hw ⟨le_rfl, ht⟩, intervalIntegral.integral_same, add_zero]

theorem dflow_zero (x : ℝ) : dflow w x 0 = 1 := by
  rw [dflow, intervalIntegral.integral_same, neg_zero, Real.exp_zero]

/-- **The energy of two alive real points** as half the logarithm of the distortion ratio. -/
theorem energy_eq_half_log (hw : Continuous w) {x y t : ℝ} (ht : 0 ≤ t) (hxy : x < y)
    (hx : Alive w x t) :
    ∫ s in (0 : ℝ)..t, (1 / (gImg w y s - w s) - 1 / (gImg w x s - w s)) ^ 2 =
      Real.log (((gImg w y t - gImg w x t) / (y - x)) ^ 2 / (dflow w x t * dflow w y t)) / 2 := by
  have hy : Alive w y t := hx.of_le hw hxy.le ht
  have hgc : ∀ {z : ℝ}, Alive w z t → ContinuousOn (gImg w z) (Icc 0 t) := fun hz =>
    hw.continuousOn.add (hz.isPosSol hw).1
  have hlt : ∀ s ∈ Icc 0 t, gImg w x s < gImg w y s := fun s hs => by
    have := (cflow_lt_and_sub_le hw hx hxy ht hs).1
    simp only [gImg]; linarith
  have hE := loewner_energy (W := w) (gx := gImg w x) (gy := gImg w y) (dx := dflow w x)
    (dy := dflow w y) ht hw.continuousOn (hgc hx) (hgc hy) (continuousOn_dflow hw hx ht)
    (continuousOn_dflow hw hy ht)
    (fun s hs => by
      have := hx.hasDerivAt_gImg hw hs
      rwa [show cflow w x s = gImg w x s - w s by simp [gImg]] at this)
    (fun s hs => by
      have := hy.hasDerivAt_gImg hw hs
      rwa [show cflow w y s = gImg w y s - w s by simp [gImg]] at this)
    (fun s hs => hasDerivAt_dflow hw hx hs) (fun s hs => hasDerivAt_dflow hw hy hs)
    (fun s hs => by simp only [gImg, add_sub_cancel_left]; exact (hx.cflow_pos hw hs).ne')
    (fun s hs => by simp only [gImg, add_sub_cancel_left]; exact (hy.cflow_pos hw hs).ne')
    hlt (fun s _ => dflow_pos x s) (fun s _ => dflow_pos y s) (gImg_zero hw hx ht)
    (gImg_zero hw hy ht) (dflow_zero x) (dflow_zero y)
  rw [hE]
  have hΔ : 0 < (gImg w y t - gImg w x t) / (y - x) :=
    div_pos (sub_pos.2 (hlt t ⟨ht, le_rfl⟩)) (sub_pos.2 hxy)
  rw [Real.log_div (pow_pos hΔ 2).ne' (mul_pos (dflow_pos x t) (dflow_pos y t)).ne',
    Real.log_pow, Real.log_mul (dflow_pos x t).ne' (dflow_pos y t).ne']
  push_cast
  ring

end Real

section Disc

variable {w : ℝ → ℝ}

/-- **The distortion ratio is at most `1 + K s²`** for two real points of an alive disc. -/
theorem ratio_le {K : ℝ} (hK : Distortion K) (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t) {c ρ : ℝ}
    (hρ : 0 < ρ) (hdisc : ∀ z ∈ ball (c : ℂ) ρ, ∃ u, IsForwardSol w z t u)
    (hc : Alive w c t) {x : ℝ} (hx : Alive w x t) (hxc : x ≠ c) (hxρ : |x - c| ≤ ρ / 2) :
    ((gImg w x t - gImg w c t) / (x - c)) ^ 2 / (dflow w c t * dflow w x t) ≤
      1 + K * ((x - c) / ρ) ^ 2 := by
  set g := fwdMap w t with hg
  have hgd : DifferentiableOn ℂ g (ball (c : ℂ) ρ) := Supp8.GB8.differentiableOn_fwdMap_of_alive hw ht hdisc
  have hgi : InjOn g (ball (c : ℂ) ρ) := Supp8.GB8.injOn_fwdMap_of_alive hw ht hdisc
  set D := dflow w c t with hD
  have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (dflow_pos c t).ne'
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hgc' : deriv g (c : ℂ) = (D : ℂ) := deriv_fwdMap_real hw hc ht
  set h : ℂ → ℂ := fun z => (g ((c : ℂ) + ρ * z) - g c) / (ρ * D) with hh
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, (c : ℂ) + ρ * z ∈ ball (c : ℂ) ρ := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith
  have hderiv : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt h (deriv g ((c : ℂ) + ρ * z) * ρ / (ρ * D)) z := by
    intro z hz
    have h1 : HasDerivAt g (deriv g ((c : ℂ) + ρ * z)) ((c : ℂ) + ρ * z) :=
      (hgd.differentiableAt (isOpen_ball.mem_nhds (hmem z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (c : ℂ) + ρ * z) ρ z := by
      simpa using ((hasDerivAt_id z).const_mul (ρ : ℂ)).const_add (c : ℂ)
    exact ((h1.comp z h2).sub_const (g c)).div_const _
  have hdiff : DifferentiableOn ℂ h (ball 0 1) := fun z hz =>
    (hderiv z hz).differentiableAt.differentiableWithinAt
  have hinj : InjOn h (ball 0 1) := by
    intro z₁ h₁ z₂ h₂ he
    have e1 : g ((c : ℂ) + ρ * z₁) = g ((c : ℂ) + ρ * z₂) := by
      have := he
      simp only [hh] at this
      have hne : (ρ : ℂ) * D ≠ 0 := mul_ne_zero hρ0 hD0
      rw [div_left_inj' hne, sub_left_inj] at this
      exact this
    have e2 := hgi (hmem z₁ h₁) (hmem z₂ h₂) e1
    have : (ρ : ℂ) * z₁ = ρ * z₂ := add_left_cancel e2
    exact mul_left_cancel₀ hρ0 this
  have h0 : h 0 = 0 := by simp [hh]
  have hd0 : deriv h 0 = 1 := by
    rw [(hderiv 0 (mem_ball_self one_pos)).deriv, mul_zero, add_zero, hgc']
    field_simp
  set s : ℝ := (x - c) / ρ with hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero (sub_ne_zero.2 hxc) hρ.ne')
  have hsn : ‖(s : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hs, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    linarith
  have hsb : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; linarith
  have hxs : (c : ℂ) + ρ * s = (x : ℂ) := by
    rw [hs]; push_cast; field_simp; ring
  have hF := hK h hdiff hinj h0 hd0 s hs0 hsn
  rw [(hderiv s hsb).deriv, hxs, deriv_fwdMap_real hw hx ht] at hF
  have hhs : h s = (((gImg w x t - gImg w c t) / (ρ * D) : ℝ) : ℂ) := by
    simp only [hh]
    rw [hxs, hg, fwdMap_real hw hx ht, fwdMap_real hw hc ht]
    simp only [gImg]
    push_cast
    ring
  rw [hhs] at hF
  set F : ℝ := ((gImg w x t - gImg w c t) / (x - c)) ^ 2 / (D * dflow w x t) with hFdef
  have hDx := dflow_pos (w := w) x t
  have hD' := dflow_pos (w := w) c t
  have hxc' : x - c ≠ 0 := sub_ne_zero.2 hxc
  have hFe : (((gImg w x t - gImg w c t) / (ρ * D) : ℝ) : ℂ) ^ 2 /
      ((s : ℂ) ^ 2 * ((dflow w x t : ℂ) * ρ / (ρ * D))) = (F : ℂ) := by
    rw [hFdef, hs]
    push_cast
    field_simp
  rw [hFe, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at hF
  have := le_abs_self (F - 1)
  linarith

/-- **The energy of a real point against the center of an alive disc.** -/
theorem energy_pair_le {K : ℝ} (hK : Distortion K) (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t)
    {c ρ : ℝ} (hρ : 0 < ρ) (hdisc : ∀ z ∈ ball (c : ℂ) ρ, ∃ u, IsForwardSol w z t u)
    (hw0 : w 0 < c - ρ) {x : ℝ} (hxρ : |x - c| ≤ ρ / 2) :
    ∫ s in (0 : ℝ)..t, (1 / (gImg w x s - w s) - 1 / (gImg w c s - w s)) ^ 2 ≤
      K / 2 * ((x - c) / ρ) ^ 2 := by
  have hal : ∀ y : ℝ, |y - c| < ρ → Alive w y t := by
    intro y hy
    obtain ⟨u, hu⟩ := hdisc (y : ℂ) (by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hy)
    have hyw : w 0 < y := by
      have := neg_abs_le (y - c)
      linarith
    exact N2_6.alive_of_isForwardSol ht hyw hu
  have hc : Alive w c t := hal c (by simpa using hρ)
  have hx : Alive w x t := hal x (by linarith)
  rcases eq_or_ne x c with rfl | hxc
  · simp
  have hratio := ratio_le hK hw ht hρ hdisc hc hx hxc hxρ
  set F := ((gImg w x t - gImg w c t) / (x - c)) ^ 2 / (dflow w c t * dflow w x t) with hF
  have hF0 : 0 < F := by
    have h1 : gImg w x t - gImg w c t ≠ 0 := by
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · have := (cflow_lt_and_sub_le hw hx hlt ht ⟨ht, le_rfl⟩).1
        simp only [gImg]; linarith
      · have := (cflow_lt_and_sub_le hw hc hgt ht ⟨ht, le_rfl⟩).1
        simp only [gImg]; linarith
    exact div_pos (pow_pos (abs_pos.2 (div_ne_zero h1 (sub_ne_zero.2 hxc))) 2 |>.trans_eq
      (sq_abs _)) (mul_pos (dflow_pos c t) (dflow_pos x t))
  have hlog : Real.log F ≤ F - 1 := Real.log_le_sub_one_of_pos hF0
  have hE : ∫ s in (0 : ℝ)..t, (1 / (gImg w x s - w s) - 1 / (gImg w c s - w s)) ^ 2 =
      Real.log F / 2 := by
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · rw [show (fun s => (1 / (gImg w x s - w s) - 1 / (gImg w c s - w s)) ^ 2) =
          fun s => (1 / (gImg w c s - w s) - 1 / (gImg w x s - w s)) ^ 2 from
          funext fun s => by ring, energy_eq_half_log hw ht hlt hx, hF]
      congr 2
      rw [div_pow, div_pow, show (gImg w c t - gImg w x t) ^ 2 = (gImg w x t - gImg w c t) ^ 2 by
        ring, show (c - x) ^ 2 = (x - c) ^ 2 by ring]
      ring
    · rw [energy_eq_half_log hw ht hgt hc, hF]
  rw [hE]
  linarith

end Disc

end IGBlueprint.Lib.N6_1
