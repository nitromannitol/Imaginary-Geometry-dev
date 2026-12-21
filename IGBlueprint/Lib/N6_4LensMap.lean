import IGBlueprint.Lib.N6_4Pow
import IGBlueprint.Lib.N17_2Ends

/-! Node 6.4, the explicit auxiliary chart onto the complement of a fat disk
segment over a holder interval. With `0 < ρ < 1`, `0 < γ < 1`, `A = ρ^{1/γ}`
and `B = A⁻¹`, the chart is `t ↦ M₂((G t)^γ)` for the real Möbius maps
`G t = (B t + A)/(t + 1)` and `M₂ u = (u - ρ)/(1 - ρ u)`. It fixes `0` and the
pole, and on the real set off `[-1, -A²]` it is real, increasing, side
preserving, with values off `[-1/ρ, -ρ]`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex QuantumZipper.CA
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

/-- The lens parameters. -/
structure LensOK (ρ γ : ℝ) : Prop where
  ρpos : 0 < ρ
  ρlt : ρ < 1
  γpos : 0 < γ
  γlt : γ < 1

def lA (ρ γ : ℝ) : ℝ := ρ ^ (1 / γ)

def lB (ρ γ : ℝ) : ℝ := (lA ρ γ)⁻¹

variable {ρ γ : ℝ}

theorem lA_pos (hL : LensOK ρ γ) : 0 < lA ρ γ := Real.rpow_pos_of_pos hL.ρpos _

theorem lA_lt_one (hL : LensOK ρ γ) : lA ρ γ < 1 :=
  Real.rpow_lt_one hL.ρpos.le hL.ρlt (one_div_pos.2 hL.γpos)

theorem one_lt_lB (hL : LensOK ρ γ) : 1 < lB ρ γ := (one_lt_inv₀ (lA_pos hL)).2 (lA_lt_one hL)

theorem lA_lt_lB (hL : LensOK ρ γ) : lA ρ γ < lB ρ γ := (lA_lt_one hL).trans (one_lt_lB hL)

theorem lB_pos (hL : LensOK ρ γ) : 0 < lB ρ γ := zero_lt_one.trans (one_lt_lB hL)

theorem lA_rpow (hL : LensOK ρ γ) : lA ρ γ ^ γ = ρ := by
  unfold lA
  rw [← Real.rpow_mul hL.ρpos.le, one_div_mul_cancel hL.γpos.ne', Real.rpow_one]

theorem lB_rpow (hL : LensOK ρ γ) : lB ρ γ ^ γ = ρ⁻¹ := by
  unfold lB
  rw [Real.inv_rpow (lA_pos hL).le, lA_rpow hL]

theorem detG (hL : LensOK ρ γ) : 0 < lB ρ γ * 1 - lA ρ γ * 1 := by
  linarith [lA_lt_lB hL]

theorem detM (hL : LensOK ρ γ) : 0 < 1 * 1 - (-ρ) * (-ρ) := by
  nlinarith [hL.ρpos, hL.ρlt]

/-- The normalizing Möbius map. -/
def Gm (ρ γ : ℝ) : ℂ → ℂ := realMobius (lB ρ γ) (lA ρ γ) 1 1

/-- The Möbius map from the sector onto the chart coordinates. -/
def M2 (ρ : ℝ) : ℂ → ℂ := realMobius 1 (-ρ) (-ρ) 1

/-- **The auxiliary chart.** -/
def lensF (ρ γ : ℝ) (t : ℂ) : ℂ := M2 ρ (pw γ (Gm ρ γ t))

/-- The auxiliary chart on the sphere. -/
def lensSph (ρ γ : ℝ) : SphereMap :=
  N59_2.mobiusSphere 1 (-ρ) (-ρ) 1 ∘ powSph γ ∘ N59_2.mobiusSphere (lB ρ γ) (lA ρ γ) 1 1

/-! ### The chart on the open half-plane -/

theorem Gm_mem_H (hL : LensOK ρ γ) {t : ℂ} (ht : t ∈ QuantumZipper.H) :
    Gm ρ γ t ∈ QuantumZipper.H := realMobius_mem_H (detG hL) ht

theorem pwG_mem_H (hL : LensOK ρ γ) {t : ℂ} (ht : t ∈ QuantumZipper.H) :
    pw γ (Gm ρ γ t) ∈ QuantumZipper.H := pw_mem_H hL.γpos hL.γlt (Gm_mem_H hL ht)

theorem lensF_mem_H (hL : LensOK ρ γ) {t : ℂ} (ht : t ∈ QuantumZipper.H) :
    lensF ρ γ t ∈ QuantumZipper.H := realMobius_mem_H (detM hL) (pwG_mem_H hL ht)

theorem lensSph_pt (hL : LensOK ρ γ) {t : ℂ} (ht : ((1 : ℝ) : ℂ) * t + ((1 : ℝ) : ℂ) ≠ 0)
    (hu : ((-ρ : ℝ) : ℂ) * pw γ (Gm ρ γ t) + ((1 : ℝ) : ℂ) ≠ 0) :
    lensSph ρ γ (pt t) = pt (lensF ρ γ t) := by
  simp only [lensSph, Function.comp_apply]
  rw [N59_2.mobiusSphere_pt (detG hL) ht, powSph_pt]
  change N59_2.mobiusSphere 1 (-ρ) (-ρ) 1 (pt (pw γ (Gm ρ γ t))) = _
  rw [N59_2.mobiusSphere_pt (detM hL) hu]
  rfl

theorem lensSph_pt_H (hL : LensOK ρ γ) {t : ℂ} (ht : t ∈ QuantumZipper.H) :
    lensSph ρ γ (pt t) = pt (lensF ρ γ t) :=
  lensSph_pt hL (realMobius_denom_ne_zero (detG hL) ht)
    (realMobius_denom_ne_zero (detM hL) (pwG_mem_H hL ht))

theorem differentiableOn_lensF (hL : LensOK ρ γ) :
    DifferentiableOn ℂ (lensF ρ γ) QuantumZipper.H := by
  intro t ht
  have hG : DifferentiableAt ℂ (Gm ρ γ) t :=
    (N28_3.hasDerivAt_realMobius (realMobius_denom_ne_zero (detG hL) ht)).differentiableAt
  have hP : DifferentiableAt ℂ (pw γ) (Gm ρ γ t) :=
    (hasDerivAt_pw (Gm_mem_H hL ht)).differentiableAt
  have hM : DifferentiableAt ℂ (M2 ρ) (pw γ (Gm ρ γ t)) :=
    (N28_3.hasDerivAt_realMobius (realMobius_denom_ne_zero (detM hL) (pwG_mem_H hL ht))).differentiableAt
  exact (hM.comp t (hP.comp t hG)).differentiableWithinAt

/-! ### Sphere values -/

theorem mobiusSphere_pole' {a b c d : ℝ} (hc : c ≠ 0) :
    N59_2.mobiusSphere a b c d pole = pt ((a / c : ℝ) : ℂ) := by
  unfold N59_2.mobiusSphere
  rw [if_neg hc]
  show translate ((a / c : ℝ) : ℂ) (dilation ((a * d - b * c) / c ^ 2)
    (exchange (translate ((d / c : ℝ) : ℂ) pole))) = _
  rw [show translate ((d / c : ℝ) : ℂ) pole = pole from rfl, N17_2Ends.exchange_pole]
  show pt ((((a * d - b * c) / c ^ 2 : ℝ) : ℂ) * 0 + ((a / c : ℝ) : ℂ)) = _
  simp

theorem mobiusSphere_at_pole {a b c d : ℝ} (hc : c ≠ 0) :
    N59_2.mobiusSphere a b c d (pt ((-d / c : ℝ) : ℂ)) = pole := by
  unfold N59_2.mobiusSphere
  rw [if_neg hc]
  show translate ((a / c : ℝ) : ℂ) (dilation ((a * d - b * c) / c ^ 2)
    (exchange (pt (((-d / c : ℝ) : ℂ) + ((d / c : ℝ) : ℂ))))) = _
  rw [show ((-d / c : ℝ) : ℂ) + ((d / c : ℝ) : ℂ) = 0 by push_cast; ring, N17_2Ends.exchange_pt_zero]
  rfl

theorem lensSph_pole (hL : LensOK ρ γ) : lensSph ρ γ pole = pole := by
  simp only [lensSph, Function.comp_apply]
  rw [mobiusSphere_pole' one_ne_zero, div_one, powSph_pt, pw_ofReal (lB_pos hL).le, lB_rpow hL]
  have e : ρ⁻¹ = -1 / -ρ := by field_simp
  rw [e]
  exact mobiusSphere_at_pole (neg_ne_zero.2 hL.ρpos.ne')

theorem Gm_zero : Gm ρ γ 0 = ((lA ρ γ : ℝ) : ℂ) := by
  unfold Gm realMobius
  simp

theorem lensF_zero (hL : LensOK ρ γ) : lensF ρ γ 0 = 0 := by
  unfold lensF
  rw [Gm_zero, pw_ofReal (lA_pos hL).le, lA_rpow hL]
  unfold M2 realMobius
  simp

theorem lensSph_zero (hL : LensOK ρ γ) : lensSph ρ γ (pt 0) = pt 0 := by
  have hρ := hL.ρpos
  have hρ1 := hL.ρlt
  have h1 : ((1 : ℝ) : ℂ) * 0 + ((1 : ℝ) : ℂ) ≠ 0 := by simp
  have hG0 : Gm ρ γ 0 = ((lA ρ γ : ℝ) : ℂ) := Gm_zero
  have h2 : ((-ρ : ℝ) : ℂ) * pw γ (Gm ρ γ 0) + ((1 : ℝ) : ℂ) ≠ 0 := by
    rw [hG0, pw_ofReal (lA_pos hL).le, lA_rpow hL]
    intro h
    have := congrArg Complex.re h
    simp at this
    nlinarith
  rw [lensSph_pt hL h1 h2, lensF_zero hL]

theorem continuousOn_lensSph (hL : LensOK ρ γ) : ContinuousOn (lensSph ρ γ) (closure half) := by
  have hG := N59_2.mobiusSphere_bijOn_closure (detG hL)
  have hP := continuousOn_powSph hL.γpos
  exact (N59_2.mobiusSphere_continuous (detM hL)).comp_continuousOn
    (hP.comp (N59_2.mobiusSphere_continuous (detG hL)).continuousOn hG.mapsTo)

theorem injOn_lensSph (hL : LensOK ρ γ) : InjOn (lensSph ρ γ) (closure half) := by
  have hG := N59_2.mobiusSphere_bijOn_closure (detG hL)
  exact (N59_2.mobiusSphere_injective (detM hL)).injOn.comp
    ((injOn_powSph hL.γpos hL.γlt.le).comp hG.injOn hG.mapsTo)
    ((mapsTo_powSph hL.γpos hL.γlt.le).comp hG.mapsTo)

theorem mapsTo_lensSph (hL : LensOK ρ γ) : MapsTo (lensSph ρ γ) (closure half) (closure half) :=
  (N59_2.mobiusSphere_bijOn_closure (detM hL)).mapsTo.comp
    ((mapsTo_powSph hL.γpos hL.γlt.le).comp (N59_2.mobiusSphere_bijOn_closure (detG hL)).mapsTo)

theorem injOn_lensF (hL : LensOK ρ γ) : InjOn (lensF ρ γ) QuantumZipper.H := by
  intro t ht s hs he
  have h := injOn_lensSph hL (N14_1.mem_closure_half_of_im (le_of_lt (show (0 : ℝ) < t.im from ht)))
    (N14_1.mem_closure_half_of_im (le_of_lt (show (0 : ℝ) < s.im from hs)))
    (by rw [lensSph_pt_H hL ht, lensSph_pt_H hL hs, he])
  exact OnePoint.coe_injective h

/-! ### The real line -/

/-- The real normalizing map. -/
def Gr (ρ γ t : ℝ) : ℝ := (lB ρ γ * t + lA ρ γ) / (t + 1)

/-- The real outer Möbius map. -/
def M2r (ρ v : ℝ) : ℝ := (v - ρ) / (1 - ρ * v)

/-- **The chart on the real line.** -/
def lensR (ρ γ t : ℝ) : ℝ := M2r ρ (Gr ρ γ t ^ γ)

/-- The matched real set. -/
def lensI (ρ γ : ℝ) : Set ℝ := {t | t ∉ Icc (-1) (-(lA ρ γ ^ 2))}

theorem lA_sq_lt_one (hL : LensOK ρ γ) : lA ρ γ ^ 2 < 1 := by
  have := lA_pos hL
  have := lA_lt_one hL
  nlinarith

theorem lB_mul_lA (hL : LensOK ρ γ) : lB ρ γ * lA ρ γ = 1 := inv_mul_cancel₀ (lA_pos hL).ne'

theorem Gr_pos (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) : 0 < Gr ρ γ t := by
  have hB := lB_pos hL
  have hBA := lB_mul_lA hL
  have hAB := lA_lt_lB hL
  have hsq := lA_sq_lt_one hL
  have ht' : t < -1 ∨ -(lA ρ γ ^ 2) < t := by
    by_contra hc
    push Not at hc
    exact ht hc
  unfold Gr
  rcases ht' with h | h
  · apply div_pos_of_neg_of_neg
    · have := mul_lt_mul_of_pos_left h hB
      linarith
    · linarith
  · apply div_pos
    · have e : lB ρ γ * t + lA ρ γ = lB ρ γ * (t + lA ρ γ ^ 2) := by
        rw [mul_add, sq, ← mul_assoc, hBA, one_mul]
      rw [e]
      exact mul_pos hB (by linarith)
    · linarith

theorem mem_lensI_iff {t : ℝ} : t ∈ lensI ρ γ ↔ t < -1 ∨ -(lA ρ γ ^ 2) < t := by
  constructor
  · intro ht
    by_contra hc
    push Not at hc
    exact ht hc
  · rintro (h | h) hm
    · linarith [hm.1]
    · linarith [hm.2]

theorem Gm_ofReal (t : ℝ) : Gm ρ γ (t : ℂ) = ((Gr ρ γ t : ℝ) : ℂ) := by
  unfold Gm Gr
  rw [N6_6.realMobius_ofReal]
  simp

theorem M2_ofReal (v : ℝ) : M2 ρ (v : ℂ) = ((M2r ρ v : ℝ) : ℂ) := by
  unfold M2 M2r
  rw [N6_6.realMobius_ofReal]
  congr 1
  ring

theorem lensF_ofReal (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) :
    lensF ρ γ (t : ℂ) = ((lensR ρ γ t : ℝ) : ℂ) := by
  unfold lensF lensR
  rw [Gm_ofReal, pw_ofReal (Gr_pos hL ht).le, M2_ofReal]

theorem Gr_sub (hL : LensOK ρ γ) {t₁ t₂ : ℝ} (h₁ : t₁ + 1 ≠ 0) (h₂ : t₂ + 1 ≠ 0) :
    Gr ρ γ t₂ - Gr ρ γ t₁ = (lB ρ γ - lA ρ γ) * (t₂ - t₁) / ((t₂ + 1) * (t₁ + 1)) := by
  unfold Gr
  rw [div_sub_div _ _ h₂ h₁]
  congr 1
  ring

theorem Gr_strict (hL : LensOK ρ γ) {t₁ t₂ : ℝ} (h : t₁ < t₂) (hs : 0 < (t₂ + 1) * (t₁ + 1)) :
    Gr ρ γ t₁ < Gr ρ γ t₂ := by
  have h₁ : t₁ + 1 ≠ 0 := fun e => by rw [e, mul_zero] at hs; exact lt_irrefl _ hs
  have h₂ : t₂ + 1 ≠ 0 := fun e => by rw [e, zero_mul] at hs; exact lt_irrefl _ hs
  have := Gr_sub hL h₁ h₂
  have hp : 0 < (lB ρ γ - lA ρ γ) * (t₂ - t₁) / ((t₂ + 1) * (t₁ + 1)) :=
    div_pos (mul_pos (by linarith [lA_lt_lB hL]) (by linarith)) hs
  linarith

theorem Gr_sub_lB {t : ℝ} (ht : t + 1 ≠ 0) : Gr ρ γ t - lB ρ γ = (lA ρ γ - lB ρ γ) / (t + 1) := by
  unfold Gr
  field_simp
  ring

theorem Gr_lt_lB (hL : LensOK ρ γ) {t : ℝ} (ht : -1 < t) : Gr ρ γ t < lB ρ γ := by
  have e := Gr_sub_lB (ρ := ρ) (γ := γ) (show t + 1 ≠ 0 by linarith)
  have : (lA ρ γ - lB ρ γ) / (t + 1) < 0 := div_neg_of_neg_of_pos (by linarith [lA_lt_lB hL]) (by linarith)
  linarith

theorem lB_lt_Gr (hL : LensOK ρ γ) {t : ℝ} (ht : t < -1) : lB ρ γ < Gr ρ γ t := by
  have e := Gr_sub_lB (ρ := ρ) (γ := γ) (show t + 1 ≠ 0 by linarith)
  have : 0 < (lA ρ γ - lB ρ γ) / (t + 1) := div_pos_of_neg_of_neg (by linarith [lA_lt_lB hL]) (by linarith)
  linarith

theorem Gr_zero : Gr ρ γ 0 = lA ρ γ := by
  unfold Gr
  simp

theorem M2r_sub (hρ : 0 < ρ) {v₁ v₂ : ℝ} (h₁ : 1 - ρ * v₁ ≠ 0) (h₂ : 1 - ρ * v₂ ≠ 0) :
    M2r ρ v₂ - M2r ρ v₁ = (1 - ρ ^ 2) * (v₂ - v₁) / ((1 - ρ * v₂) * (1 - ρ * v₁)) := by
  unfold M2r
  rw [div_sub_div _ _ h₂ h₁]
  congr 1
  ring

theorem M2r_strict (hL : LensOK ρ γ) {v₁ v₂ : ℝ} (h : v₁ < v₂)
    (hs : 0 < (1 - ρ * v₂) * (1 - ρ * v₁)) : M2r ρ v₁ < M2r ρ v₂ := by
  have h₁ : 1 - ρ * v₁ ≠ 0 := fun e => by rw [e, mul_zero] at hs; exact lt_irrefl _ hs
  have h₂ : 1 - ρ * v₂ ≠ 0 := fun e => by rw [e, zero_mul] at hs; exact lt_irrefl _ hs
  have := M2r_sub hL.ρpos h₁ h₂
  have hp : 0 < (1 - ρ ^ 2) * (v₂ - v₁) / ((1 - ρ * v₂) * (1 - ρ * v₁)) :=
    div_pos (mul_pos (by nlinarith [hL.ρpos, hL.ρlt]) (by linarith)) hs
  linarith

theorem M2r_add_inv (hρ : 0 < ρ) {v : ℝ} (h : 1 - ρ * v ≠ 0) :
    M2r ρ v + ρ⁻¹ = (1 - ρ ^ 2) / (ρ * (1 - ρ * v)) := by
  unfold M2r
  rw [inv_eq_one_div, div_add_div _ _ h hρ.ne']
  congr 1 <;> ring

theorem M2r_add_ρ {v : ℝ} (h : 1 - ρ * v ≠ 0) : M2r ρ v + ρ = v * (1 - ρ ^ 2) / (1 - ρ * v) := by
  unfold M2r
  rw [div_add' _ _ _ h]
  congr 1
  ring

/-- Powers of the real normalizing map compared with `1/ρ`. -/
theorem rpow_Gr_lt (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) (ht1 : -1 < t) :
    1 - ρ * Gr ρ γ t ^ γ > 0 := by
  have h := Real.rpow_lt_rpow (Gr_pos hL ht).le (Gr_lt_lB hL ht1) hL.γpos
  rw [lB_rpow hL] at h
  have := mul_lt_mul_of_pos_left h hL.ρpos
  rw [mul_inv_cancel₀ hL.ρpos.ne'] at this
  linarith

theorem rpow_Gr_gt (hL : LensOK ρ γ) {t : ℝ} (ht1 : t < -1) : 1 - ρ * Gr ρ γ t ^ γ < 0 := by
  have h := Real.rpow_lt_rpow (lB_pos hL).le (lB_lt_Gr hL ht1) hL.γpos
  rw [lB_rpow hL] at h
  have := mul_lt_mul_of_pos_left h hL.ρpos
  rw [mul_inv_cancel₀ hL.ρpos.ne'] at this
  linarith

theorem lensR_lt_neg_inv (hL : LensOK ρ γ) {t : ℝ} (ht1 : t < -1) : lensR ρ γ t < -ρ⁻¹ := by
  have hd := rpow_Gr_gt hL ht1
  have e := M2r_add_inv hL.ρpos hd.ne
  have : (1 - ρ ^ 2) / (ρ * (1 - ρ * Gr ρ γ t ^ γ)) < 0 :=
    div_neg_of_pos_of_neg (by nlinarith [hL.ρpos, hL.ρlt]) (mul_neg_of_pos_of_neg hL.ρpos hd)
  unfold lensR
  linarith

theorem neg_ρ_lt_lensR (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) (ht1 : -1 < t) :
    -ρ < lensR ρ γ t := by
  have hd := rpow_Gr_lt hL ht ht1
  have e := M2r_add_ρ (ρ := ρ) hd.ne'
  have hv : 0 < Gr ρ γ t ^ γ := Real.rpow_pos_of_pos (Gr_pos hL ht) _
  have : 0 < Gr ρ γ t ^ γ * (1 - ρ ^ 2) / (1 - ρ * Gr ρ γ t ^ γ) :=
    div_pos (mul_pos hv (by nlinarith [hL.ρpos, hL.ρlt])) hd
  unfold lensR
  linarith

theorem neg_inv_lt_neg (hL : LensOK ρ γ) : -ρ⁻¹ < -ρ := by
  have := (one_lt_inv₀ hL.ρpos).2 hL.ρlt
  linarith [hL.ρlt]

/-- **The real chart is strictly increasing on the matched set.** -/
theorem lensR_strictMonoOn (hL : LensOK ρ γ) : StrictMonoOn (lensR ρ γ) (lensI ρ γ) := by
  intro t₁ h₁ t₂ h₂ h
  have hγ := hL.γpos
  rcases mem_lensI_iff.1 h₁ with a₁ | a₁ <;> rcases mem_lensI_iff.1 h₂ with a₂ | a₂
  · have hG := Gr_strict hL h (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    have hv := Real.rpow_lt_rpow (Gr_pos hL h₁).le hG hγ
    exact M2r_strict hL hv (mul_pos_of_neg_of_neg (rpow_Gr_gt hL a₂) (rpow_Gr_gt hL a₁))
  · have := lensR_lt_neg_inv hL a₁
    have := neg_ρ_lt_lensR hL h₂ (by linarith [lA_sq_lt_one hL])
    linarith [neg_inv_lt_neg hL]
  · exfalso
    linarith [lA_sq_lt_one hL]
  · have b₁ : -1 < t₁ := by linarith [lA_sq_lt_one hL]
    have b₂ : -1 < t₂ := by linarith
    have hG := Gr_strict hL h (mul_pos (by linarith) (by linarith))
    have hv := Real.rpow_lt_rpow (Gr_pos hL h₁).le hG hγ
    exact M2r_strict hL hv (mul_pos (rpow_Gr_lt hL h₂ b₂) (rpow_Gr_lt hL h₁ b₁))

theorem lensR_pos (hL : LensOK ρ γ) {t : ℝ} (ht : 0 < t) : 0 < lensR ρ γ t := by
  have htI : t ∈ lensI ρ γ := mem_lensI_iff.2 (Or.inr (by nlinarith [lA_pos hL]))
  have hG : lA ρ γ < Gr ρ γ t := by
    rw [← Gr_zero (ρ := ρ) (γ := γ)]
    exact Gr_strict hL ht (by nlinarith)
  have hv := Real.rpow_lt_rpow (lA_pos hL).le hG hL.γpos
  rw [lA_rpow hL] at hv
  unfold lensR M2r
  exact div_pos (by linarith) (rpow_Gr_lt hL htI (by linarith))

theorem lensR_neg (hL : LensOK ρ γ) {t : ℝ} (ht : t ∈ lensI ρ γ) (ht0 : t < 0) : lensR ρ γ t < 0 := by
  rcases mem_lensI_iff.1 ht with h | h
  · have := lensR_lt_neg_inv hL h
    have := inv_pos.2 hL.ρpos
    linarith
  · have b : -1 < t := by linarith [lA_sq_lt_one hL]
    have hG : Gr ρ γ t < lA ρ γ := by
      rw [← Gr_zero (ρ := ρ) (γ := γ)]
      exact Gr_strict hL ht0 (by nlinarith)
    have hv := Real.rpow_lt_rpow (Gr_pos hL ht).le hG hL.γpos
    rw [lA_rpow hL] at hv
    unfold lensR M2r
    exact div_neg_of_neg_of_pos (by linarith) (rpow_Gr_lt hL ht b)

theorem lensR_zero (hL : LensOK ρ γ) : lensR ρ γ 0 = 0 := by
  unfold lensR M2r
  rw [Gr_zero, lA_rpow hL]
  simp

end IGBlueprint.Lib.N6_4
