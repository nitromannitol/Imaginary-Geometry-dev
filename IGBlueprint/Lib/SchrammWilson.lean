import IGBlueprint.Lib.ArcFlow
import IGBlueprint.Lib.ArcSurvive
import QuantumZipper.Proofs.Loewner.ForwardODE
import QuantumZipper.Proofs.Loewner.ForwardHolo

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.SW

open IGBlueprint IGBlueprint.Lib

/-! Schramm–Wilson coordinate change ([SW, Thm 3], as used in the printed proof of 20.0):
the deterministic Loewner part.

For a radial driver `w` and a boundary pole `p` that moves by the radial flow, the moving
Möbius chart `m_t(ξ) = A_t · i(p_t+ξ)/(p_t-ξ) + C_t` from the disk onto the upper half-plane
conjugates the radial flow to the chordal flow in the clock `u`:
`d/dt m_t(ξ_t) = u̇ · 2/(m_t(ξ_t) - m_t(e^{iw_t}))`, provided
`Ȧ = -A(Z²+1)/2`, `Ċ = -A(Z²+1)Z/2`, `u̇ = A²(Z²+1)²/4`, `Z = i(p+e^{iw})/(p-e^{iw})`.
With `p = e^{iθ}` one has `Z = cot((θ-w)/2)`, `Z²+1 = 4/|e^{iw}-p|²`, `Im m_t(0) = A`, which are
the printed clock `du/dt = 4(Im Z)²/|w-p|⁴` and `d log Im Z/dt = -2/|w-p|²`. The same identity
moves interior points (`ξ ∈ D`) and boundary force points (`ξ = e^{iv}`). -/

/-- The moving Möbius chart from the disk to the upper half-plane. -/
def mob (A C : ℝ) (p ξ : ℂ) : ℂ := (A : ℂ) * (I * (p + ξ) / (p - ξ)) + C

/-- The Cayley coordinate of `ξ` seen from the pole `p`. -/
def cay (p ξ : ℂ) : ℂ := I * (p + ξ) / (p - ξ)

theorem mob_eq (A C : ℝ) (p ξ : ℂ) : mob A C p ξ = A * cay p ξ + C := rfl

theorem mob_sub (A C : ℝ) (p ξ ζ : ℂ) (hpξ : p - ξ ≠ 0) (hpζ : p - ζ ≠ 0) :
    mob A C p ξ - mob A C p ζ = A * I * 2 * p * (ξ - ζ) / ((p - ξ) * (p - ζ)) := by
  unfold mob
  field_simp
  ring

/-- The algebraic heart of the coordinate change. -/
theorem flow_identity (A : ℝ) (C : ℝ) (p w ξ : ℂ) (hpξ : p - ξ ≠ 0) (hwξ : w - ξ ≠ 0)
    (hpw : p - w ≠ 0) (hA : A ≠ 0) (hp : p ≠ 0) :
    let Z := cay p w
    (-(A : ℂ) * (Z ^ 2 + 1) / 2) * cay p ξ + (-(A : ℂ) * (Z ^ 2 + 1) * Z / 2) +
      (A : ℂ) * (I * (2 * p * (ξ * (w + ξ) / (w - ξ)) - 2 * ξ * (p * (w + p) / (w - p))) /
        (p - ξ) ^ 2)
    = ((A : ℂ) ^ 2 * (Z ^ 2 + 1) ^ 2 / 4) * 2 / (mob A C p ξ - mob A C p w) := by
  intro Z
  have hwp : w - p ≠ 0 := by intro h; apply hpw; linear_combination -h
  have hA' : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA
  rw [mob_sub A C p ξ w hpξ hpw]
  have hξw : ξ - w ≠ 0 := by intro h; apply hwξ; linear_combination -h
  simp only [Z, cay]
  field_simp
  ring_nf
  simp only [I_sq, I_pow_four]
  ring_nf

/-- The time derivative of the moving chart along the radial flow. -/
theorem hasDerivWithinAt_mob {S : Set ℝ} {s : ℝ} {A C : ℝ → ℝ} {p w ξ : ℝ → ℂ} {Zr : ℝ}
    (hZ : cay (p s) (w s) = Zr) (hpξ : p s - ξ s ≠ 0) (hwξ : w s - ξ s ≠ 0)
    (hpw : p s - w s ≠ 0) (hA0 : A s ≠ 0) (hp0 : p s ≠ 0)
    (hA : HasDerivWithinAt A (-(A s) * (Zr ^ 2 + 1) / 2) S s)
    (hC : HasDerivWithinAt C (-(A s) * (Zr ^ 2 + 1) * Zr / 2) S s)
    (hp : HasDerivWithinAt p (p s * ((w s + p s) / (w s - p s))) S s)
    (hξ : HasDerivWithinAt ξ (ξ s * ((w s + ξ s) / (w s - ξ s))) S s) :
    HasDerivWithinAt (fun r => mob (A r) (C r) (p r) (ξ r))
      ((((A s) ^ 2 * (Zr ^ 2 + 1) ^ 2 / 4 : ℝ) : ℂ) * 2 /
        (mob (A s) (C s) (p s) (ξ s) - mob (A s) (C s) (p s) (w s))) S s := by
  have hq : HasDerivWithinAt (fun r => I * (p r + ξ r) / (p r - ξ r))
      (((I * (p s * ((w s + p s) / (w s - p s)) + ξ s * ((w s + ξ s) / (w s - ξ s)))) *
          (p s - ξ s) - I * (p s + ξ s) *
          (p s * ((w s + p s) / (w s - p s)) - ξ s * ((w s + ξ s) / (w s - ξ s)))) /
        (p s - ξ s) ^ 2) S s := by
    have h1 := ((hp.add hξ).const_mul I)
    have h2 := hp.sub hξ
    exact h1.div h2 hpξ
  have hm := ((hA.ofReal_comp).mul hq).add (hC.ofReal_comp)
  refine hm.congr_deriv ?_
  have key := flow_identity (A s) (C s) (p s) (w s) (ξ s) hpξ hwξ hpw hA0 hp0
  simp only at key
  rw [hZ] at key
  push_cast
  rw [← key]
  unfold cay
  have hwp : w s - p s ≠ 0 := by intro h; apply hpw; linear_combination -h
  field_simp
  ring

/-! ### The radial field in Möbius form -/

theorem cis_ne_zero (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _

theorem cis_neg (a : ℝ) : cis (-a) = (cis a)⁻¹ := by
  unfold cis
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem norm_cis' (a : ℝ) : ‖cis a‖ = 1 := norm_cis a

/-- `radField` is `ζ (w+ζ)/(w-ζ)` with `w = e^{iW}`. -/
theorem radField_eq (W : Angle) (r : ℝ) (ζ : ℂ) (h : cis (W r.toNNReal) - ζ ≠ 0) :
    radField W r ζ = ζ * ((cis (W r.toNNReal) + ζ) / (cis (W r.toNNReal) - ζ)) := by
  unfold radField radQ
  rw [cis_neg]
  have hc := cis_ne_zero (W r.toNNReal)
  congr 1
  field_simp

/-- The Cayley coordinate of a boundary point seen from a boundary pole. -/
theorem cay_cis {θ a : ℝ} (hs : Real.sin ((θ - a) / 2) ≠ 0) :
    cay (cis θ) (cis a) = Real.cot ((θ - a) / 2) := by
  have hne := one_sub_cis_ne hs
  have hq := radQ_cis hs
  have ha := cis_ne_zero a
  have e : cis θ = cis (θ - a) * cis a := by rw [cis_mul_cis]; ring_nf
  unfold cay
  rw [e]
  unfold radQ at hq
  have hne' : cis (θ - a) - 1 ≠ 0 := by intro h; apply hne; linear_combination -h
  have : I * (cis (θ - a) * cis a + cis a) / (cis (θ - a) * cis a - cis a) =
      -I * ((1 + cis (θ - a)) / (1 - cis (θ - a))) := by
    field_simp
    ring
  rw [this, hq]
  ring_nf
  rw [I_sq]
  ring

theorem cis_sub_ne {θ a : ℝ} (hs : Real.sin ((θ - a) / 2) ≠ 0) : cis θ - cis a ≠ 0 := by
  have hne := one_sub_cis_ne hs
  have e : cis θ = cis (θ - a) * cis a := by rw [cis_mul_cis]; ring_nf
  rw [e]
  intro h
  apply hne
  have ha := cis_ne_zero a
  have : (cis (θ - a) - 1) * cis a = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · linear_combination -h1
  · exact absurd h1 ha


theorem im_mob_pos {A C : ℝ} (hA : 0 < A) {p ξ : ℂ} (hp : ‖p‖ = 1) (hξ : ‖ξ‖ < 1) :
    0 < (mob A C p ξ).im := by
  have hpξ : p - ξ ≠ 0 := by
    intro h
    have : p = ξ := by linear_combination h
    rw [this] at hp
    linarith
  have hn : 0 < Complex.normSq (p - ξ) := Complex.normSq_pos.2 hpξ
  unfold mob
  rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul, Complex.div_im]
  have key : (I * (p + ξ)).im * (p - ξ).re - (I * (p + ξ)).re * (p - ξ).im =
      Complex.normSq p - Complex.normSq ξ := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
    ring
  have hp2 : Complex.normSq p = 1 := by rw [Complex.normSq_eq_norm_sq, hp]; norm_num
  have hξ2 : Complex.normSq ξ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ξ]
  have : (I * (p + ξ)).im * (p - ξ).re / Complex.normSq (p - ξ) -
      (I * (p + ξ)).re * (p - ξ).im / Complex.normSq (p - ξ) =
      (Complex.normSq p - Complex.normSq ξ) / Complex.normSq (p - ξ) := by
    rw [← key]; ring
  rw [this]
  apply mul_pos hA
  apply div_pos _ hn
  linarith

/-! ### The inverse chart -/

/-- The inverse chart `w ↦ p (q - i)/(q + i)`, `q = (w - C)/A`. -/
def mobInv (A C : ℝ) (p w : ℂ) : ℂ := p * (((w - C) / A - I) / ((w - C) / A + I))

theorem im_q {A C : ℝ} (w : ℂ) : ((w - C) / A).im = w.im / A := by
  rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]

theorem q_add_I_ne {A C : ℝ} (hA : 0 < A) {w : ℂ} (hw : 0 < w.im) : (w - C) / A + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.add_im, im_q, Complex.I_im, Complex.zero_im] at this
  have : 0 < w.im / A := div_pos hw hA
  linarith

theorem norm_mobInv_lt {A C : ℝ} (hA : 0 < A) {p w : ℂ} (hp : ‖p‖ = 1) (hw : 0 < w.im) :
    ‖mobInv A C p w‖ < 1 := by
  set q := (w - C) / A
  have hq : 0 < q.im := by rw [im_q]; exact div_pos hw hA
  have hqI := q_add_I_ne (C := C) hA hw
  unfold mobInv
  rw [norm_mul, hp, one_mul, norm_div, div_lt_one (norm_pos_iff.2 hqI)]
  have h1 : ‖q - I‖ ^ 2 < ‖q + I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

theorem mob_mobInv {A C : ℝ} (hA : A ≠ 0) {p w : ℂ} (hp : p ≠ 0) (hq : (w - C) / A + I ≠ 0) :
    mob A C p (mobInv A C p w) = w := by
  have hA' : (A : ℂ) ≠ 0 := ofReal_ne_zero.2 hA
  set q := (w - C) / A with hq_def
  have hw : w = A * q + C := by rw [hq_def]; field_simp; ring
  have hI : I ≠ 0 := I_ne_zero
  have hsub : p - mobInv A C p w = p * (2 * I) / (q + I) := by
    unfold mobInv; rw [← hq_def]; field_simp; ring
  have hadd : p + mobInv A C p w = p * (2 * q) / (q + I) := by
    unfold mobInv; rw [← hq_def]; field_simp; ring
  unfold mob
  rw [hadd, hsub, hw]
  field_simp

theorem mobInv_mob {A C : ℝ} (hA : A ≠ 0) {p ξ : ℂ} (hp : p ≠ 0) (hpξ : p - ξ ≠ 0) :
    mobInv A C p (mob A C p ξ) = ξ := by
  have hA' : (A : ℂ) ≠ 0 := ofReal_ne_zero.2 hA
  have hI : I ≠ 0 := I_ne_zero
  have hq : (mob A C p ξ - C) / A = I * (p + ξ) / (p - ξ) := by
    unfold mob; field_simp; ring
  unfold mobInv
  rw [hq]
  have h1 : I * (p + ξ) / (p - ξ) - I = 2 * I * ξ / (p - ξ) := by field_simp; ring
  have h2 : I * (p + ξ) / (p - ξ) + I = 2 * I * p / (p - ξ) := by field_simp; ring
  rw [h1, h2]
  field_simp

/-! ### The inverse clock -/

section Clock

/-- The inverse of a clock `u` that increases strictly on `[0,T]` from `u 0 = 0`, continued with
slope one outside `[0, u T]`. -/
def invClock (u : ℝ → ℝ) (T : ℝ) (v : ℝ) : ℝ :=
  if v < 0 then v else if v ≤ u T then Function.invFunOn u (Icc 0 T) v else T + (v - u T)

variable {u : ℝ → ℝ} {T : ℝ}

theorem surjOn_clock (hT : 0 ≤ T) (hc : ContinuousOn u (Icc 0 T)) (h0 : u 0 = 0) :
    SurjOn u (Icc 0 T) (Icc 0 (u T)) := by
  have := hc.surjOn_Icc (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
  rwa [h0] at this

theorem invClock_spec (hT : 0 ≤ T) (hc : ContinuousOn u (Icc 0 T)) (h0 : u 0 = 0) {v : ℝ}
    (hv : v ∈ Icc 0 (u T)) : invClock u T v ∈ Icc 0 T ∧ u (invClock u T v) = v := by
  have hs := surjOn_clock hT hc h0 hv
  have e : invClock u T v = Function.invFunOn u (Icc 0 T) v := by
    unfold invClock; rw [if_neg (not_lt.2 hv.1), if_pos hv.2]
  rw [e]
  exact ⟨Function.invFunOn_mem hs, Function.invFunOn_eq hs⟩

theorem clock_mem (hT : 0 ≤ T) (hm : StrictMonoOn u (Icc 0 T)) (h0 : u 0 = 0) {s : ℝ}
    (hs : s ∈ Icc 0 T) : u s ∈ Icc 0 (u T) :=
  ⟨h0 ▸ hm.monotoneOn (left_mem_Icc.2 hT) hs hs.1, hm.monotoneOn hs (right_mem_Icc.2 hT) hs.2⟩

theorem invClock_clock (hT : 0 ≤ T) (hc : ContinuousOn u (Icc 0 T))
    (hm : StrictMonoOn u (Icc 0 T)) (h0 : u 0 = 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
    invClock u T (u s) = s := by
  obtain ⟨h1, h2⟩ := invClock_spec hT hc h0 (clock_mem hT hm h0 hs)
  exact hm.injOn h1 hs h2

theorem strictMono_invClock (hT : 0 ≤ T) (hc : ContinuousOn u (Icc 0 T))
    (hm : StrictMonoOn u (Icc 0 T)) (h0 : u 0 = 0) : StrictMono (invClock u T) := by
  have huT : 0 ≤ u T := (clock_mem hT hm h0 (right_mem_Icc.2 hT)).1
  intro v v' hvv'
  by_cases hv : v < 0
  · have e1 : invClock u T v = v := by unfold invClock; rw [if_pos hv]
    rw [e1]
    by_cases hv' : v' < 0
    · have e2 : invClock u T v' = v' := by unfold invClock; rw [if_pos hv']
      rw [e2]; exact hvv'
    · by_cases hv'' : v' ≤ u T
      · exact hv.trans_le (invClock_spec hT hc h0 ⟨not_lt.1 hv', hv''⟩).1.1
      · have e2 : invClock u T v' = T + (v' - u T) := by
          unfold invClock; rw [if_neg hv', if_neg hv'']
        rw [e2]; linarith [not_le.1 hv'']
  · by_cases hvT : v ≤ u T
    · have h1 := invClock_spec hT hc h0 ⟨not_lt.1 hv, hvT⟩
      by_cases hv'' : v' ≤ u T
      · have h2 := invClock_spec hT hc h0 ⟨(not_lt.1 hv).trans hvv'.le, hv''⟩
        by_contra hle
        have := hm.monotoneOn h2.1 h1.1 (not_lt.1 hle)
        rw [h1.2, h2.2] at this
        linarith
      · have e2 : invClock u T v' = T + (v' - u T) := by
          unfold invClock
          rw [if_neg (by linarith [not_lt.1 hv] : ¬ v' < 0), if_neg hv'']
        rw [e2]; linarith [h1.1.2, not_le.1 hv'']
    · have e1 : invClock u T v = T + (v - u T) := by unfold invClock; rw [if_neg hv, if_neg hvT]
      have e2 : invClock u T v' = T + (v' - u T) := by
        unfold invClock
        rw [if_neg (by linarith [not_lt.1 hv] : ¬ v' < 0),
          if_neg (by linarith [not_le.1 hvT] : ¬ v' ≤ u T)]
      rw [e1, e2]; linarith

theorem continuous_invClock (hT : 0 ≤ T) (hc : ContinuousOn u (Icc 0 T))
    (hm : StrictMonoOn u (Icc 0 T)) (h0 : u 0 = 0) : Continuous (invClock u T) := by
  have huT : 0 ≤ u T := (clock_mem hT hm h0 (right_mem_Icc.2 hT)).1
  refine (strictMono_invClock hT hc hm h0).monotone.continuous_of_surjective fun s => ?_
  by_cases hs : s < 0
  · exact ⟨s, by unfold invClock; rw [if_pos hs]⟩
  · by_cases hsT : s ≤ T
    · exact ⟨u s, invClock_clock hT hc hm h0 ⟨not_lt.1 hs, hsT⟩⟩
    · refine ⟨u T + (s - T), ?_⟩
      unfold invClock
      rw [if_neg (by linarith [not_le.1 hsT] : ¬ u T + (s - T) < 0),
        if_neg (by linarith [not_le.1 hsT] : ¬ u T + (s - T) ≤ u T)]
      ring

end Clock

/-! ### Windows: the pole, the chart parameters and the clock -/

/-- The Cayley coordinate of the driver seen from the pole, `cot((θ - w)/2)`. -/
def zc (θ : ℝ → ℝ) (W : Angle) (s : ℝ) : ℝ := Real.cot ((θ s - W s.toNNReal) / 2)

/-- The clock speed `u̇ = A²(Z²+1)²/4`. -/
def udot (A θ : ℝ → ℝ) (W : Angle) (s : ℝ) : ℝ := A s ^ 2 * (zc θ W s ^ 2 + 1) ^ 2 / 4

/-- The chordal driver `A Z + C`. -/
def wch (A C θ : ℝ → ℝ) (W : Angle) (s : ℝ) : ℝ := A s * zc θ W s + C s

/-- A window of the radial driver `W` on `[0,T]`: a pole angle `θ` moved by the radial flow and
never met by the driver, and chart parameters `A > 0`, `C` and clock `u` solving the
Schramm–Wilson equations. -/
structure IsWindow (W : Angle) (T : ℝ) (θ A C u : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ T
  cont : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 T)
  pole : ∀ s ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ s - W s.toNNReal) / 2)) (Icc 0 T) s
  sep : ∀ s ∈ Icc 0 T, Real.sin ((θ s - W s.toNNReal) / 2) ≠ 0
  A_pos : ∀ s ∈ Icc 0 T, 0 < A s
  A_deriv : ∀ s ∈ Icc 0 T,
    HasDerivWithinAt A (-(A s) * (zc θ W s ^ 2 + 1) / 2) (Icc 0 T) s
  C_deriv : ∀ s ∈ Icc 0 T,
    HasDerivWithinAt C (-(A s) * (zc θ W s ^ 2 + 1) * zc θ W s / 2) (Icc 0 T) s
  u_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (udot A θ W s) (Icc 0 T) s
  u_zero : u 0 = 0

namespace IsWindow

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
include hw

theorem continuousOn_θ : ContinuousOn θ (Icc 0 T) := fun s hs => (hw.pole s hs).continuousWithinAt
theorem continuousOn_A : ContinuousOn A (Icc 0 T) := fun s hs => (hw.A_deriv s hs).continuousWithinAt
theorem continuousOn_C : ContinuousOn C (Icc 0 T) := fun s hs => (hw.C_deriv s hs).continuousWithinAt
theorem continuousOn_u : ContinuousOn u (Icc 0 T) := fun s hs => (hw.u_deriv s hs).continuousWithinAt

theorem continuousOn_zc : ContinuousOn (zc θ W) (Icc 0 T) := by
  have h : ContinuousOn (fun s => (θ s - W s.toNNReal) / 2) (Icc 0 T) :=
    (hw.continuousOn_θ.sub hw.cont).div_const 2
  have e : zc θ W = fun s => Real.cos ((θ s - W s.toNNReal) / 2) /
      Real.sin ((θ s - W s.toNNReal) / 2) := funext fun s => Real.cot_eq_cos_div_sin _
  rw [e]
  exact (Real.continuous_cos.comp_continuousOn h).div (Real.continuous_sin.comp_continuousOn h)
    hw.sep

theorem continuousOn_udot : ContinuousOn (udot A θ W) (Icc 0 T) := by
  unfold udot
  exact ((hw.continuousOn_A.pow 2).mul ((hw.continuousOn_zc.pow 2).add continuousOn_const |>.pow 2)).div_const 4

theorem continuousOn_wch : ContinuousOn (wch A C θ W) (Icc 0 T) :=
  (hw.continuousOn_A.mul hw.continuousOn_zc).add hw.continuousOn_C

theorem udot_pos {s : ℝ} (hs : s ∈ Icc 0 T) : 0 < udot A θ W s := by
  unfold udot
  have := hw.A_pos s hs
  positivity

theorem strictMonoOn_u : StrictMonoOn u (Icc 0 T) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T) hw.continuousOn_u
    (fun s hs => (hw.u_deriv s (interior_subset hs)).mono interior_subset)
    (fun s hs => hw.udot_pos (interior_subset hs))

/-- The pole as a point of the circle moves by the radial field. -/
theorem pole_flow {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => cis (θ r)) (radField W s (cis (θ s))) (Icc 0 T) s := by
  have hd := hw.pole s hs
  have e : Real.cot ((θ s - W s.toNNReal) / 2) = -Real.cot ((W s.toNNReal - θ s) / 2) := by
    rw [show (θ s - W s.toNNReal) / 2 = -((W s.toNNReal - θ s) / 2) by ring,
      Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
  rw [e] at hd
  exact cis_flow_hasDerivWithinAt hd (hw.sep s hs)

/-- The chart of a radial trajectory moves by the time-changed chordal field. -/
theorem chart_flow {ξ : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc 0 T) (hpξ : cis (θ s) - ξ s ≠ 0)
    (hwξ : cis (W s.toNNReal) - ξ s ≠ 0)
    (hξ : HasDerivWithinAt ξ (radField W s (ξ s)) (Icc 0 T) s) :
    HasDerivWithinAt (fun r => mob (A r) (C r) (cis (θ r)) (ξ r))
      ((udot A θ W s : ℂ) * 2 / (mob (A s) (C s) (cis (θ s)) (ξ s) - wch A C θ W s))
      (Icc 0 T) s := by
  have hpw : cis (θ s) - cis (W s.toNNReal) ≠ 0 := cis_sub_ne (hw.sep s hs)
  have hZ : cay (cis (θ s)) (cis (W s.toNNReal)) = zc θ W s := cay_cis (hw.sep s hs)
  have hwp : cis (W s.toNNReal) - cis (θ s) ≠ 0 := by intro h; apply hpw; linear_combination -h
  have hp := hw.pole_flow hs
  rw [radField_eq W s _ hwp] at hp
  rw [radField_eq W s _ hwξ] at hξ
  have := hasDerivWithinAt_mob (A := A) (C := C) (p := fun r => cis (θ r))
    (w := fun r => cis (W r.toNNReal)) (ξ := ξ) (s := s) hZ hpξ hwξ hpw
    (hw.A_pos s hs).ne' (cis_ne_zero _) (hw.A_deriv s hs) (hw.C_deriv s hs) hp hξ
  have hw' : mob (A s) (C s) (cis (θ s)) (cis (W s.toNNReal)) = (wch A C θ W s : ℂ) := by
    rw [mob_eq, hZ, wch]; push_cast; ring
  rw [hw'] at this
  convert this using 2
  rfl

theorem chart_sub_wch_ne {ξ : ℂ} {s : ℝ} (hs : s ∈ Icc 0 T) (hpξ : cis (θ s) - ξ ≠ 0)
    (hwξ : cis (W s.toNNReal) - ξ ≠ 0) :
    mob (A s) (C s) (cis (θ s)) ξ - wch A C θ W s ≠ 0 := by
  have hpw : cis (θ s) - cis (W s.toNNReal) ≠ 0 := cis_sub_ne (hw.sep s hs)
  have hZ : cay (cis (θ s)) (cis (W s.toNNReal)) = zc θ W s := cay_cis (hw.sep s hs)
  have hw' : mob (A s) (C s) (cis (θ s)) (cis (W s.toNNReal)) = (wch A C θ W s : ℂ) := by
    rw [mob_eq, hZ, wch]; push_cast; ring
  rw [← hw', mob_sub _ _ _ _ _ hpξ hpw]
  have hA : (A s : ℂ) ≠ 0 := ofReal_ne_zero.2 (hw.A_pos s hs).ne'
  have hξw : ξ - cis (W s.toNNReal) ≠ 0 := by intro h; apply hwξ; linear_combination -h
  have := cis_ne_zero (θ s)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA I_ne_zero)
    two_ne_zero) this) hξw) (mul_ne_zero hpξ hpw)

/-- The chart of a radial trajectory, as a function of radial time. -/
def chart (A C θ : ℝ → ℝ) (ξ : ℝ → ℂ) (r : ℝ) : ℂ := mob (A r) (C r) (cis (θ r)) (ξ r)

variable {ξ : ℝ → ℂ} (hξ : ∀ s ∈ Icc 0 T, HasDerivWithinAt ξ (radField W s (ξ s)) (Icc 0 T) s)
  (hpξ : ∀ s ∈ Icc 0 T, cis (θ s) - ξ s ≠ 0) (hwξ : ∀ s ∈ Icc 0 T, cis (W s.toNNReal) - ξ s ≠ 0)
include hξ hpξ hwξ

theorem continuousOn_chart : ContinuousOn (chart A C θ ξ) (Icc 0 T) := fun s hs =>
  (hw.chart_flow hs (hpξ s hs) (hwξ s hs) (hξ s hs)).continuousWithinAt

theorem continuousOn_chart_speed :
    ContinuousOn (fun r => (udot A θ W r : ℂ) * 2 / (chart A C θ ξ r - wch A C θ W r))
      (Icc 0 T) := by
  refine ((continuous_ofReal.comp_continuousOn hw.continuousOn_udot).mul continuousOn_const).div
    ((hw.continuousOn_chart hξ hpξ hwξ).sub
      (continuous_ofReal.comp_continuousOn hw.continuousOn_wch)) ?_
  intro s hs
  exact hw.chart_sub_wch_ne hs (hpξ s hs) (hwξ s hs)

/-- The integrated chart equation in radial time. -/
theorem chart_integral {s : ℝ} (hs : s ∈ Icc 0 T) :
    chart A C θ ξ s - chart A C θ ξ 0 =
      ∫ r in (0 : ℝ)..s, (udot A θ W r : ℂ) * 2 / (chart A C θ ξ r - wch A C θ W r) := by
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
    ((hw.continuousOn_chart hξ hpξ hwξ).mono hsub) (fun r hr => ?_)
    (((hw.continuousOn_chart_speed hξ hpξ hwξ).mono hsub).intervalIntegrable_of_Icc hs.1)).symm
  have hrT : r ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hr)
  have hd := hw.chart_flow hrT (hpξ r hrT) (hwξ r hrT) (hξ r hrT)
  have hnhds : Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hr.1 (lt_of_lt_of_le hr.2 hs.2)
  exact (hd.hasDerivAt hnhds).hasDerivWithinAt

/-- The chart in chordal time solves the chordal Loewner equation (integrated form). -/
theorem chart_chordal_integral {t : ℝ} (ht : t ∈ Icc 0 (u T)) :
    chart A C θ ξ (invClock u T t) - chart A C θ ξ 0 =
      ∫ v in (0 : ℝ)..t, 2 / (chart A C θ ξ (invClock u T v) - wch A C θ W (invClock u T v)) := by
  have hT := hw.nonneg
  have hc := hw.continuousOn_u
  have hm := hw.strictMonoOn_u
  have h0 := hw.u_zero
  obtain ⟨hs, hus⟩ := invClock_spec hT hc h0 ht
  set s := invClock u T t
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  rw [hw.chart_integral hξ hpξ hwξ hs]
  conv_rhs => rw [← hus, ← h0]
  have hσc := continuous_invClock hT hc hm h0
  have hg : ContinuousOn (fun v => 2 / (chart A C θ ξ (invClock u T v) - wch A C θ W (invClock u T v)))
      (u '' uIcc 0 s) := by
    rw [uIcc_of_le hs.1]
    have hmaps : MapsTo (invClock u T) (u '' Icc 0 s) (Icc 0 T) := by
      rintro _ ⟨r, hr, rfl⟩
      rw [invClock_clock hT hc hm h0 (hsub hr)]
      exact hsub hr
    refine continuousOn_const.div (((hw.continuousOn_chart hξ hpξ hwξ).comp hσc.continuousOn hmaps).sub
      ((continuous_ofReal.comp_continuousOn hw.continuousOn_wch).comp hσc.continuousOn hmaps)) ?_
    intro v hv
    exact hw.chart_sub_wch_ne (hmaps hv) (hpξ _ (hmaps hv)) (hwξ _ (hmaps hv))
  rw [← intervalIntegral.integral_deriv_smul_comp'' (f := u) (f' := udot A θ W)
    ((hc.mono hsub).mono (by rw [uIcc_of_le hs.1])) (fun r hr => ?_)
    ((hw.continuousOn_udot.mono hsub).mono (by rw [uIcc_of_le hs.1])) hg]
  · refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    simp only [Function.comp_apply, Complex.real_smul]
    rw [invClock_clock hT hc hm h0 (hsub hr)]
    ring
  · rw [min_eq_left hs.1, max_eq_right hs.1] at hr
    have hrT : r ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hr)
    have hnhds : Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hr.1 (lt_of_lt_of_le hr.2 hs.2)
    exact ((hw.u_deriv r hrT).hasDerivAt hnhds).hasDerivWithinAt

/-- **Schramm–Wilson, radial to chordal.** The chart of a radial trajectory, centred at the
chordal driver and read in the chordal clock, is a solution of the centred chordal Loewner flow
driven by `wch ∘ invClock` up to chordal time `u T`. -/
theorem isForwardSol_chart :
    QuantumZipper.IsForwardSol (fun v => wch A C θ W (invClock u T v)) (chart A C θ ξ 0) (u T)
      (fun v => chart A C θ ξ (invClock u T v) - wch A C θ W (invClock u T v)) := by
  have hT := hw.nonneg
  have hc := hw.continuousOn_u
  have hm := hw.strictMonoOn_u
  have h0 := hw.u_zero
  have hσc := continuous_invClock hT hc hm h0
  have hmaps : MapsTo (invClock u T) (Icc 0 (u T)) (Icc 0 T) := fun v hv =>
    (invClock_spec hT hc h0 hv).1
  refine ⟨((hw.continuousOn_chart hξ hpξ hwξ).comp hσc.continuousOn hmaps).sub
    ((continuous_ofReal.comp_continuousOn hw.continuousOn_wch).comp hσc.continuousOn hmaps),
    fun t ht => ⟨hw.chart_sub_wch_ne (hmaps ht) (hpξ _ (hmaps ht)) (hwξ _ (hmaps ht)), ?_⟩⟩
  have := hw.chart_chordal_integral hξ hpξ hwξ ht
  rw [← this]
  ring

end IsWindow

namespace IsWindow

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
include hw

/-- The pole moves by `ṗ = i Z p`. -/
theorem pole_flow' {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => cis (θ r)) (cis (θ s) * (I * (zc θ W s : ℂ))) (Icc 0 T) s := by
  have hpw : cis (θ s) - cis (W s.toNNReal) ≠ 0 := cis_sub_ne (hw.sep s hs)
  have hwp : cis (W s.toNNReal) - cis (θ s) ≠ 0 := by intro h; apply hpw; linear_combination -h
  have hZ : cay (cis (θ s)) (cis (W s.toNNReal)) = zc θ W s := cay_cis (hw.sep s hs)
  have hp := hw.pole_flow hs
  rw [radField_eq W s _ hwp] at hp
  convert hp using 2
  rw [← hZ]
  unfold cay
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **Schramm–Wilson, chordal to radial.** A trajectory of the time-changed chordal field in the
upper half-plane, read through the inverse chart, solves the radial equation. -/
theorem radial_of_chordal {Φ : ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc 0 T) (hH : 0 < (Φ s).im)
    (hΦ : HasDerivWithinAt Φ ((udot A θ W s : ℂ) * 2 / (Φ s - wch A C θ W s)) (Icc 0 T) s) :
    HasDerivWithinAt (fun r => mobInv (A r) (C r) (cis (θ r)) (Φ r))
      (radField W s (mobInv (A s) (C s) (cis (θ s)) (Φ s))) (Icc 0 T) s := by
  have hA0 := hw.A_pos s hs
  have hA' : (A s : ℂ) ≠ 0 := ofReal_ne_zero.2 hA0.ne'
  have hI : I ≠ 0 := I_ne_zero
  set Z : ℂ := (zc θ W s : ℂ) with hZdef
  set q : ℂ := (Φ s - C s) / A s with hqdef
  have hqI : q + I ≠ 0 := q_add_I_ne hA0 hH
  have hqim : 0 < q.im := by rw [hqdef, im_q]; exact div_pos hH hA0
  have hqZ : q - Z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.sub_im, hZdef, Complex.ofReal_im, Complex.zero_im] at this
    linarith
  have hwch : Φ s - (wch A C θ W s : ℂ) = A s * (q - Z) := by
    rw [hqdef, hZdef, wch]; push_cast; field_simp; ring
  -- derivative of q
  have hdq : HasDerivWithinAt (fun r => (Φ r - C r) / A r)
      ((((udot A θ W s : ℂ) * 2 / (Φ s - wch A C θ W s) -
          ((-(A s) * (zc θ W s ^ 2 + 1) * zc θ W s / 2 : ℝ) : ℂ)) * A s -
        (Φ s - C s) * ((-(A s) * (zc θ W s ^ 2 + 1) / 2 : ℝ) : ℂ)) / (A s : ℂ) ^ 2)
      (Icc 0 T) s :=
    (hΦ.sub (hw.C_deriv s hs).ofReal_comp).div (hw.A_deriv s hs).ofReal_comp hA'
  have hq' : (((udot A θ W s : ℂ) * 2 / (Φ s - wch A C θ W s) -
          ((-(A s) * (zc θ W s ^ 2 + 1) * zc θ W s / 2 : ℝ) : ℂ)) * A s -
        (Φ s - C s) * ((-(A s) * (zc θ W s ^ 2 + 1) / 2 : ℝ) : ℂ)) / (A s : ℂ) ^ 2 =
      (Z ^ 2 + 1) * (q ^ 2 + 1) / (2 * (q - Z)) := by
    rw [hwch]
    have hΦq : Φ s = A s * q + C s := by rw [hqdef]; field_simp; ring
    rw [hΦq]
    unfold udot
    push_cast
    rw [← hZdef]
    field_simp
    ring
  rw [hq'] at hdq
  -- derivative of m(q)
  have hdm : HasDerivWithinAt (fun r => ((Φ r - C r) / A r - I) / ((Φ r - C r) / A r + I))
      (((Z ^ 2 + 1) * (q ^ 2 + 1) / (2 * (q - Z)) * (q + I) -
        (q - I) * ((Z ^ 2 + 1) * (q ^ 2 + 1) / (2 * (q - Z)))) / (q + I) ^ 2) (Icc 0 T) s :=
    (hdq.sub_const I).div (hdq.add_const I) hqI
  have hdξ := (hw.pole_flow' hs).mul hdm
  have hξ : mobInv (A s) (C s) (cis (θ s)) (Φ s) = cis (θ s) * ((q - I) / (q + I)) := rfl
  have hnorm : ‖mobInv (A s) (C s) (cis (θ s)) (Φ s)‖ < 1 :=
    norm_mobInv_lt hA0 (norm_cis _) hH
  have hwξ : cis (W s.toNNReal) - mobInv (A s) (C s) (cis (θ s)) (Φ s) ≠ 0 := by
    intro h
    have : cis (W s.toNNReal) = mobInv (A s) (C s) (cis (θ s)) (Φ s) := by linear_combination h
    rw [← this, norm_cis] at hnorm
    exact lt_irrefl _ hnorm
  rw [radField_eq W s _ hwξ]
  refine hdξ.congr_deriv ?_
  simp only [← hqdef, ← hZdef]
  -- the algebra
  have hpw : cis (θ s) - cis (W s.toNNReal) ≠ 0 := cis_sub_ne (hw.sep s hs)
  have hZc : I * (cis (θ s) + cis (W s.toNNReal)) / (cis (θ s) - cis (W s.toNNReal)) = Z :=
    cay_cis (hw.sep s hs)
  have hZI : Z + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.add_im, hZdef, Complex.ofReal_im, Complex.I_im, Complex.zero_im] at this
    norm_num at this
  set p := cis (θ s)
  set e := cis (W s.toNNReal)
  have hp0 : p ≠ 0 := cis_ne_zero _
  have hratio : (e + mobInv (A s) (C s) p (Φ s)) / (e - mobInv (A s) (C s) p (Φ s)) =
      I * (Z * q + 1) / (q - Z) := by
    rw [hξ]
    have h0 : I * (p + e) = Z * (p - e) := by rw [← hZc]; field_simp
    have h0' : e * (Z + I) = p * (Z - I) := by linear_combination h0
    have he : e = p * ((Z - I) / (Z + I)) := by
      field_simp; linear_combination h0'
    have hZq : Z - q ≠ 0 := by intro h; apply hqZ; linear_combination -h
    have hnum : e + p * ((q - I) / (q + I)) = p * (2 * (Z * q + 1)) / ((Z + I) * (q + I)) := by
      rw [he]; field_simp; ring_nf; rw [I_sq]; ring
    have hden : e - p * ((q - I) / (q + I)) = p * (2 * I * (Z - q)) / ((Z + I) * (q + I)) := by
      rw [he]; field_simp; ring
    rw [hnum, hden]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [hratio, hξ]
  have hq2 : q ^ 2 + 1 = (q + I) * (q - I) := by ring_nf; rw [I_sq]; ring
  rw [hq2]
  field_simp
  ring

end IsWindow

/-! ### The chordal driver and the domain correspondence -/

/-- The chordal driver of a window, continued by constants outside `[0, u T]`. -/
def chordDriver (A C θ : ℝ → ℝ) (W : Angle) (u : ℝ → ℝ) (T : ℝ) (v : ℝ) : ℝ :=
  wch A C θ W (max 0 (min T (invClock u T v)))

theorem isForwardSol_congr {W₁ W₂ : ℝ → ℝ} {z : ℂ} {T : ℝ} {U : ℝ → ℂ}
    (h : EqOn W₁ W₂ (Icc 0 T)) (hU : QuantumZipper.IsForwardSol W₁ z T U) :
    QuantumZipper.IsForwardSol W₂ z T U :=
  ⟨hU.1, fun t ht => ⟨(hU.2 t ht).1, by rw [(hU.2 t ht).2, h ht]⟩⟩

namespace IsWindow

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
include hw

theorem continuous_chordDriver : Continuous (chordDriver A C θ W u T) := by
  have hσ := continuous_invClock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero
  refine hw.continuousOn_wch.comp_continuous (continuous_const.max (continuous_const.min hσ))
    fun v => ⟨le_max_left _ _, max_le hw.nonneg (min_le_left _ _)⟩

theorem chordDriver_eq {v : ℝ} (hv : v ∈ Icc 0 (u T)) :
    chordDriver A C θ W u T v = wch A C θ W (invClock u T v) := by
  have h := (invClock_spec hw.nonneg hw.continuousOn_u hw.u_zero hv).1
  unfold chordDriver
  rw [min_eq_right h.2, max_eq_right h.1]

theorem chordDriver_clock {s : ℝ} (hs : s ∈ Icc 0 T) :
    chordDriver A C θ W u T (u s) = wch A C θ W s := by
  rw [hw.chordDriver_eq (clock_mem hw.nonneg hw.strictMonoOn_u hw.u_zero hs),
    invClock_clock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero hs]

/-- **Domain correspondence.** A point of the disk survives the radial flow up to time `T`
exactly when its chart survives the chordal flow up to the chordal time `u T`. -/
theorem diskSol_iff {t : ℝ≥0} (ht : (t : ℝ) = T) {z : ℂ} (hz : z ∈ D) :
    (∃ y, DiskSol W t z y) ↔ ∃ U, QuantumZipper.IsForwardSol (chordDriver A C θ W u T)
      (mob (A 0) (C 0) (cis (θ 0)) z) (u T) U := by
  have hT0 := hw.nonneg
  have hD : ∀ ζ ∈ D, ∀ a : ℝ, cis a - ζ ≠ 0 := by
    intro ζ hζ a h
    have : cis a = ζ := by linear_combination h
    have hn : ‖ζ‖ < 1 := by simpa [D, Metric.mem_ball, dist_zero_right] using hζ
    rw [← this, norm_cis] at hn
    exact lt_irrefl _ hn
  constructor
  · rintro ⟨y, hy0, hyD, hyd⟩
    rw [ht] at hyD hyd
    have hξ : ∀ s ∈ Icc 0 T, HasDerivWithinAt y (radField W s (y s)) (Icc 0 T) s := hyd
    have hpξ : ∀ s ∈ Icc 0 T, cis (θ s) - y s ≠ 0 := fun s hs => hD _ (hyD hs) _
    have hwξ : ∀ s ∈ Icc 0 T, cis (W s.toNNReal) - y s ≠ 0 := fun s hs => hD _ (hyD hs) _
    refine ⟨fun v => chart A C θ y (invClock u T v) - wch A C θ W (invClock u T v),
      isForwardSol_congr (fun v hv => (hw.chordDriver_eq hv).symm) ?_⟩
    have := hw.isForwardSol_chart hξ hpξ hwξ
    simpa only [chart, hy0] using this
  · rintro ⟨U, hU⟩
    have hz0 : 0 < (mob (A 0) (C 0) (cis (θ 0)) z).im :=
      im_mob_pos (hw.A_pos 0 ⟨le_rfl, hT0⟩) (norm_cis _) (by simpa [D, Metric.mem_ball, dist_zero_right] using hz)
    have hUim := (QuantumZipper.im_isForwardSol_le hw.continuous_chordDriver hz0 hU).2
    have hmaps : MapsTo u (Icc 0 T) (Icc 0 (u T)) := fun s hs =>
      clock_mem hT0 hw.strictMonoOn_u hw.u_zero hs
    set Φ : ℝ → ℂ := fun s => U (u s) + (chordDriver A C θ W u T (u s) : ℂ)
    have hΦim : ∀ s ∈ Icc 0 T, 0 < (Φ s).im := fun s hs => by
      simp only [Φ, Complex.add_im, Complex.ofReal_im, add_zero]
      exact hUim _ (hmaps hs)
    have hΦd : ∀ s ∈ Icc 0 T, HasDerivWithinAt Φ
        ((udot A θ W s : ℂ) * 2 / (Φ s - wch A C θ W s)) (Icc 0 T) s := by
      intro s hs
      have h1 := QuantumZipper.FwdHolo.hasDerivWithinAt_shift hU (hmaps hs)
      have h2 := h1.scomp s (hw.u_deriv s hs) hmaps
      refine h2.congr_deriv ?_
      have hU0 : U (u s) ≠ 0 := (hU.2 _ (hmaps hs)).1
      have e : Φ s - wch A C θ W s = U (u s) := by
        simp only [Φ]; rw [hw.chordDriver_clock hs]; ring
      rw [e, Complex.real_smul]
      ring
    have huT : 0 ≤ u T := (clock_mem hT0 hw.strictMonoOn_u hw.u_zero ⟨hT0, le_rfl⟩).1
    refine ⟨fun s => mobInv (A s) (C s) (cis (θ s)) (Φ s), ?_, ?_, ?_⟩
    · have h0 : Φ 0 = mob (A 0) (C 0) (cis (θ 0)) z := by
        have := (hU.2 0 ⟨le_rfl, huT⟩).2
        simp only [intervalIntegral.integral_same, add_zero] at this
        simp only [Φ, hw.u_zero, this]
        ring
      show mobInv (A 0) (C 0) (cis (θ 0)) (Φ 0) = z
      rw [h0]
      exact mobInv_mob (hw.A_pos 0 ⟨le_rfl, hT0⟩).ne' (cis_ne_zero _) (hD z hz _)
    · intro s hs
      rw [ht] at hs
      have := norm_mobInv_lt (C := C s) (hw.A_pos s hs) (norm_cis (θ s)) (hΦim s hs)
      simpa [D, Metric.mem_ball, dist_zero_right] using this
    · intro s hs
      rw [ht] at hs ⊢
      exact hw.radial_of_chordal hs (hΦim s hs) (hΦd s hs)

end IsWindow

/-! ### Existence of windows -/

/-- FTC inside a closed interval. -/
theorem hasDerivWithinAt_integral_Icc {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) {s : ℝ}
    (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun x => ∫ r in (0 : ℝ)..x, f r) (f s) (Icc 0 T) s := by
  haveI : Fact (s ∈ Icc 0 T) := ⟨hs⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)

set_option maxHeartbeats 1000000 in
/-- The pole flow, clamped at separation `k`, from the initial angle `x`. -/
theorem pole_exists {w : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hw : ContinuousOn w (Icc 0 T))
    {k : ℝ} (hk : 0 < k) (x : ℝ) :
    ∃ θ : ℝ → ℝ, θ 0 = x ∧ ∀ r ∈ Icc 0 T, HasDerivWithinAt θ (clampF w k r (θ r)) (Icc 0 T) r := by
  have hL : (0 : ℝ) ≤ 1 / k := by positivity
  have hPL : IsPicardLindelof (clampF w k) (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ x
      ⟨1 / k * T, mul_nonneg hL hT⟩ 0 ⟨1 / k, hL⟩
      (Real.toNNReal (1 / k + 1 / (k * k))) :=
    { lipschitzOnWith := fun r _ => (clampF_lipschitz w hk r).lipschitzOnWith
      continuousOn := fun θ _ => clampF_continuousOn hw hk θ
      norm_le := fun r _ θ _ => by
        rw [Real.norm_eq_abs]
        exact clampF_abs_le w hk r θ
      mul_max_le := by
        show 1 / k * max (T - 0) (0 - 0) ≤ 1 / k * T - 0
        rw [sub_self, sub_zero, sub_zero, max_eq_left hT] }
  obtain ⟨α, hα0, -, hαder⟩ := pl_exists_mem hPL (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
  exact ⟨α, hα0, hαder⟩

/-- While the driver keeps distance `k` from the clamped pole, the clamp is inactive. -/
theorem pole_of_clamp {W : Angle} {T k : ℝ} {θ : ℝ → ℝ}
    (hθ : ∀ r ∈ Icc 0 T, HasDerivWithinAt θ (clampF (fun r => W r.toNNReal) k r (θ r)) (Icc 0 T) r)
    (hsep : ∀ r ∈ Icc 0 T, k ≤ Real.sin ((W r.toNNReal - θ r) / 2)) :
    ∀ r ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 T) r := by
  intro r hr
  have e : clampF (fun r => W r.toNNReal) k r (θ r) = Real.cot ((θ r - W r.toNNReal) / 2) := by
    have h1 : clampF (fun r => W r.toNNReal) k r (θ r) = -Real.cot ((W r.toNNReal - θ r) / 2) :=
      clampF_eq (w := fun r => W r.toNNReal) (hsep r hr)
    rw [h1, show (θ r - W r.toNNReal) / 2 = -((W r.toNNReal - θ r) / 2) by ring,
      Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
  exact (hθ r hr).congr_deriv e

theorem continuousOn_zc {W : Angle} {T : ℝ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 T))
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 T))
    (hsep : ∀ s ∈ Icc 0 T, Real.sin ((θ s - W s.toNNReal) / 2) ≠ 0) :
    ContinuousOn (zc θ W) (Icc 0 T) := by
  have h : ContinuousOn (fun s => (θ s - W s.toNNReal) / 2) (Icc 0 T) := (hθ.sub hW).div_const 2
  have e : zc θ W = fun s => Real.cos ((θ s - W s.toNNReal) / 2) /
      Real.sin ((θ s - W s.toNNReal) / 2) := funext fun s => Real.cot_eq_cos_div_sin _
  rw [e]
  exact (Real.continuous_cos.comp_continuousOn h).div (Real.continuous_sin.comp_continuousOn h)
    hsep

/-- Given a pole moved by the radial flow and never met by the driver, the chart parameters and
the clock exist, with any initial `A₀ > 0` and `C₀`. -/
theorem exists_window {W : Angle} {T : ℝ} (hT : 0 ≤ T)
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 T)) {θ : ℝ → ℝ}
    (hθ : ∀ s ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ s - W s.toNNReal) / 2)) (Icc 0 T) s)
    (hsep : ∀ s ∈ Icc 0 T, Real.sin ((θ s - W s.toNNReal) / 2) ≠ 0) {A₀ : ℝ} (hA₀ : 0 < A₀)
    (C₀ : ℝ) :
    ∃ A C u : ℝ → ℝ, IsWindow W T θ A C u ∧ A 0 = A₀ ∧ C 0 = C₀ := by
  have hθc : ContinuousOn θ (Icc 0 T) := fun s hs => (hθ s hs).continuousWithinAt
  have hz := continuousOn_zc hθc hW hsep
  set g : ℝ → ℝ := fun r => -((zc θ W r ^ 2 + 1) / 2)
  have hg : ContinuousOn g (Icc 0 T) := ((hz.pow 2).add continuousOn_const |>.div_const 2).neg
  set A : ℝ → ℝ := fun s => A₀ * Real.exp (∫ r in (0 : ℝ)..s, g r)
  have hA : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (-(A s) * (zc θ W s ^ 2 + 1) / 2) (Icc 0 T) s := by
    intro s hs
    have := ((hasDerivWithinAt_integral_Icc hg hs).exp).const_mul A₀
    refine this.congr_deriv ?_
    rw [show A s = A₀ * Real.exp (∫ r in (0 : ℝ)..s, g r) from rfl]
    simp only [g]
    ring
  have hAc : ContinuousOn A (Icc 0 T) := fun s hs => (hA s hs).continuousWithinAt
  set h : ℝ → ℝ := fun r => -(A r) * (zc θ W r ^ 2 + 1) * zc θ W r / 2
  have hh : ContinuousOn h (Icc 0 T) :=
    (((hAc.neg).mul ((hz.pow 2).add continuousOn_const)).mul hz).div_const 2
  set C : ℝ → ℝ := fun s => C₀ + ∫ r in (0 : ℝ)..s, h r
  have hC : ∀ s ∈ Icc 0 T, HasDerivWithinAt C (h s) (Icc 0 T) s := fun s hs =>
    (hasDerivWithinAt_integral_Icc hh hs).const_add C₀
  have hud : ContinuousOn (udot A θ W) (Icc 0 T) := by
    unfold udot
    exact ((hAc.pow 2).mul (((hz.pow 2).add continuousOn_const).pow 2)).div_const 4
  set u : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, udot A θ W r
  refine ⟨A, C, u, ⟨hT, hW, hθ, hsep, fun s _ => by positivity, hA, hC,
    fun s hs => hasDerivWithinAt_integral_Icc hud hs, by simp [u]⟩, by simp [A], by simp [C]⟩

end IGBlueprint.Lib.SW
