import IGBlueprint.Lib.N59_2FinBV
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N28_3MobiusBank
import IGBlueprint.Lib.N29_8PlaneImg
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N7_3FinFld
import IGBlueprint.Lib.N28_2P3FibField
import IGBlueprint.Lib.N21_2FieldSequence

/-!
# Node 64.2: a change of the chart which keeps the constant boundary value

`bv_mob`: the boundary value of a field after a real Möbius map, near a real point which is not sent to infinity. `rigid`: if a field with
constant boundary value `b` is read through a conformal automorphism of the half-plane which fixes `i`, with the term `σ arg φ' + c`, and again
has the constant boundary value `b`, then the automorphism is the identity and the field is the same: at the point which is sent to infinity the
argument of the derivative jumps by `2π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA (realMobius)
open IGBlueprint.Lib.N59_2Fin (Germ RH)

/-- **The boundary value after a Möbius map, near one real point.** -/
theorem bv_mob {a b c d p : ℝ} (hdet : 0 < a * d - b * c) (hp : c * p + d ≠ 0) (hH : MapsTo (realMobius a b c d) H H)
    (hi : InjOn (realMobius a b c d) H) (hd : DifferentiableOn ℂ (realMobius a b c d) H) {B β : ℂ → ℝ} {β₀ v : ℝ} (hB : ContinuousOn B H)
    (hβ : ∀ᶠ z in 𝓝 (p : ℂ), ContinuousAt β z ∧ (z ∈ H → B z = β z) ∧ (z.im = 0 → β z = β₀))
    {g : HField} (hg : boundaryValue g univ v) {v' : ℝ} (hg' : boundaryValue (pullAdd hWin (realMobius a b c d) B g) univ v') :
    v' = v + β₀ := by
  set G := realMobius a b c d with hG
  set q : ℝ := (a * p + b) / (c * p + d) with hq
  have hGp : G p = q := N6_6.realMobius_ofReal a b c d p
  set Ψ := realMobius d (-b) (-c) a with hΨ
  have hpc : (c : ℂ) * p + d ≠ 0 := by exact_mod_cast hp
  have hqd : -c * q + a = (a * d - b * c) / (c * p + d) := by rw [hq]; field_simp; ring
  have hq0 : -c * q + a ≠ 0 := by rw [hqd]; exact div_ne_zero hdet.ne' hp
  have hq1 : ((-c : ℝ) : ℂ) * q + a ≠ 0 := by exact_mod_cast hq0
  have dG : ∀ z : ℂ, (c : ℂ) * z + d ≠ 0 → HasDerivAt G (((a : ℂ) * d - b * c) / ((c : ℂ) * z + d) ^ 2) z := fun z hz =>
    N28_3.hasDerivAt_realMobius hz
  have dΨ : ∀ z : ℂ, ((-c : ℝ) : ℂ) * z + a ≠ 0 → DifferentiableAt ℂ Ψ z := fun z hz => (N28_3.hasDerivAt_realMobius hz).differentiableAt
  have hleft : ∀ z : ℂ, (c : ℂ) * z + d ≠ 0 → Ψ (G z) = z := fun z hz => by
    have hD : ((a : ℂ) * d - b * c) ≠ 0 := by exact_mod_cast hdet.ne'
    show ((d : ℂ) * ((a * z + b) / (c * z + d)) + ((-b : ℝ) : ℂ)) / (((-c : ℝ) : ℂ) * ((a * z + b) / (c * z + d)) + a) = z
    have h1 : (d : ℂ) * ((a * z + b) / (c * z + d)) + ((-b : ℝ) : ℂ) = (a * d - b * c) * z / (c * z + d) := by
      rw [eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz]; push_cast; ring
    have h2 : ((-c : ℝ) : ℂ) * ((a * z + b) / (c * z + d)) + a = (a * d - b * c) / (c * z + d) := by
      rw [eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz]; push_cast; ring
    rw [h1, h2]; field_simp
  have hinjΨ : ∀ z w : ℂ, ((-c : ℝ) : ℂ) * z + a ≠ 0 → ((-c : ℝ) : ℂ) * w + a ≠ 0 → Ψ z = Ψ w → z = w := fun z w hz hw h => by
    have h1 : ((d : ℂ) * z + ((-b : ℝ) : ℂ)) / (((-c : ℝ) : ℂ) * z + a) = (d * w + ((-b : ℝ) : ℂ)) / (((-c : ℝ) : ℂ) * w + a) := h
    rw [div_eq_div_iff hz hw] at h1
    have hD : ((a : ℂ) * d - b * c) ≠ 0 := by exact_mod_cast hdet.ne'
    refine mul_left_cancel₀ hD ?_
    push_cast at h1
    linear_combination h1
  -- the radii
  obtain ⟨ρ, hρ, hρ1⟩ := Metric.eventually_nhds_iff_ball.1
    ((show ContinuousAt (fun z : ℂ => ((-c : ℝ) : ℂ) * z + a) q by fun_prop).eventually_ne hq1)
  have hcG : ContinuousAt G p := (dG p hpc).continuousAt
  have e1 : ∀ᶠ z in 𝓝 (p : ℂ), G z ∈ ball (q : ℂ) (ρ / 2) := hcG.eventually_mem (hGp ▸ ball_mem_nhds _ (half_pos hρ))
  have e2 : ∀ᶠ z in 𝓝 (p : ℂ), (c : ℂ) * z + d ≠ 0 := (show ContinuousAt (fun z : ℂ => (c : ℂ) * z + d) p by fun_prop).eventually_ne hpc
  have e3 : ∀ᶠ z in 𝓝 (p : ℂ), 0 < (((a : ℂ) * d - b * c) / ((c : ℂ) * z + d) ^ 2).re := by
    have h1 : ContinuousAt (fun z : ℂ => (((a : ℂ) * d - b * c) / ((c : ℂ) * z + d) ^ 2).re) p :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.div (by fun_prop) (pow_ne_zero 2 hpc))
    refine h1.eventually_const_lt ?_
    have : (((a : ℂ) * d - b * c) / ((c : ℂ) * p + d) ^ 2) = (((a * d - b * c) / (c * p + d) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    show 0 < (((a : ℂ) * d - b * c) / ((c : ℂ) * p + d) ^ 2).re
    rw [this, Complex.ofReal_re]; positivity
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and hβ)))
  have hgerm : Germ G Ψ p q r ρ :=
    { rhG := ⟨fun z hz => (dG z (hr1 z hz).2.1).differentiableAt.differentiableWithinAt, fun x _ => by
        rw [hG, N6_6.realMobius_ofReal, Complex.ofReal_im]⟩
      rhΨ := ⟨fun z hz => (dΨ z (hρ1 z hz)).differentiableWithinAt, fun x _ => by rw [hΨ, N6_6.realMobius_ofReal, Complex.ofReal_im]⟩
      injΨ := fun z hz w hw h => hinjΨ z w (hρ1 z hz) (hρ1 w hw) h
      val := hGp
      re := fun z hz => by rw [(dG z (hr1 z hz).2.1).deriv]; exact (hr1 z hz).2.2.1
      maps := fun z hz => ball_subset_ball (half_le_self hρ.le) (hr1 z hz).1
      left := fun z hz => hleft z (hr1 z hz).2.1 }
  set U := win (ball (p : ℂ) r ∩ H)
  set V := win (ball (q : ℂ) (ρ / 2) ∩ H)
  have hU : points U = ball (p : ℂ) r ∩ H := N59_2Fin.points_half p r
  have hV : points V = ball (q : ℂ) (ρ / 2) ∩ H := N59_2Fin.points_half q (ρ / 2)
  have hUH : U ≤ hWin := fun z hz => by
    have : z ∈ points U := hz
    rw [hU] at this; exact this.2
  have hVH : V ≤ hWin := fun z hz => by
    have : z ∈ points V := hz
    rw [hV] at this; exact this.2
  have hUs : points U ⊆ H := hU ▸ inter_subset_right
  have hmV : MapsTo G (points U) (points V) := fun z hz => by
    rw [hU] at hz; rw [hV]; exact ⟨(hr1 z hz.1).1, hH hz.2⟩
  have b1 : boundaryValue (restrictField V g) {y | Side.right.sign * (y - q) ∈ Ioo 0 (ρ / 2)} v :=
    N62_8Fin.bv_restrict hVH hV hg (subset_univ _) fun x hx => by
      have h1 : Side.right.sign * (x - q) ∈ Ioo 0 (ρ / 2) := hx
      simp only [Side.sign, one_mul] at h1
      constructor <;> linarith [h1.1, h1.2]
  have b2 := N59_2Fin.bv_transport hgerm le_rfl (half_lt_self hρ) (fun z hz => (hr1 z hz).1) hU hV
    (β := β) (β₀ := β₀) (fun z hz => (hr1 z hz).2.2.2.1.continuousWithinAt) (fun x hx => (hr1 x hx).2.2.2.2.2 (Complex.ofReal_im x)) b1
  have b3 : pullAdd U G β (restrictField V g) = restrictField U (pullAdd hWin G B g) := by
    rw [N14_1.pullAdd_congrOn (U := V) (V := U) (f := G) (g := G) (b := B) (fun _ _ => rfl)
      (fun z hz => by rw [hU] at hz; exact ((hr1 z hz.1).2.2.2.2.1 hz.2).symm) _]
    rw [N25_6Fin.pullAdd_restr (hd.mono hUs) (hi.mono hUs) hmV hVH (hB.mono hUs) g]
    exact (N21_2.restrictField_pullAdd (U := hWin) (V := hWin) hUH hd hi hH hB g).symm
  rw [b3] at b2
  refine N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop)) ⟨p + r / 2, ?_⟩
    (N62_8Fin.bv_restrict (I := {y | Side.right.sign * (y - p) ∈ Ioo 0 r}) hUH hU hg' (subset_univ _) fun x hx => ?_) b2
  · show Side.right.sign * (p + r / 2 - p) ∈ Ioo 0 r
    simp only [Side.sign, one_mul]; constructor <;> linarith
  · have h1 : Side.right.sign * (x - p) ∈ Ioo 0 r := hx
    simp only [Side.sign, one_mul] at h1
    constructor <;> linarith [h1.1, h1.2]

/-- The argument of the derivative of a real Möbius map. -/
theorem mob_lift {a b c d : ℝ} (hdet : 0 < a * d - b * c) (hc : 0 < c) :
    Lift H (realMobius a b c d) fun z => -2 * ((c : ℂ) * z + d).arg := by
  have him : ∀ z ∈ H, 0 < ((c : ℂ) * z + d).im := fun z hz => by
    have : ((c : ℂ) * z + d).im = c * z.im := by simp
    rw [this]; exact mul_pos hc hz
  have h0 : ∀ z ∈ H, (c : ℂ) * z + d ≠ 0 := fun z hz h => by
    have := him z hz
    rw [h] at this; exact lt_irrefl _ this
  refine ⟨continuousOn_const.mul fun z hz => ?_, fun z hz => ?_⟩
  · exact ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (him z hz).ne'))).comp
      (f := fun z : ℂ => (c : ℂ) * z + d) (by fun_prop)).continuousWithinAt
  · rw [(N28_3.hasDerivAt_realMobius (h0 z hz)).deriv]
    set w := (c : ℂ) * z + d with hw
    have hw0 := h0 z hz
    have e1 : ((a : ℂ) * d - b * c) = ((a * d - b * c : ℝ) : ℂ) := by push_cast; ring
    refine ⟨div_ne_zero (by rw [e1]; exact_mod_cast hdet.ne') (pow_ne_zero 2 hw0), ?_⟩
    have e2 : w = (‖w‖ : ℂ) * Complex.exp (w.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I w).symm
    have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw0
    rw [norm_div, norm_pow, e1, Complex.norm_real, Real.norm_of_nonneg hdet.le]
    show _ = _ * Complex.exp (((-2 * w.arg : ℝ) : ℂ) * Complex.I)
    have e3 : Complex.exp (((-2 * w.arg : ℝ) : ℂ) * Complex.I) * Complex.exp (w.arg * Complex.I) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    rw [div_eq_iff (pow_ne_zero 2 hw0)]
    conv_rhs => rw [show w ^ 2 = ((‖w‖ : ℂ) * Complex.exp (w.arg * Complex.I)) ^ 2 by rw [← e2]]
    rw [mul_pow, Complex.ofReal_div, Complex.ofReal_pow]
    set E := Complex.exp (((-2 * w.arg : ℝ) : ℂ) * Complex.I)
    set E' := Complex.exp (w.arg * Complex.I)
    have e4 : ((a * d - b * c : ℝ) : ℂ) / (‖w‖ : ℂ) ^ 2 * E * ((‖w‖ : ℂ) ^ 2 * E' ^ 2) = ((a * d - b * c : ℝ) : ℂ) * (E * E' ^ 2) := by
      field_simp
    rw [e4, e3, mul_one]

/-- **Rigidity.** -/
theorem rigid {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ H) (hb : BijOn φ H H) (hI : φ Complex.I = Complex.I) {A : ℂ → ℝ} (hA : Lift H φ A)
    {σ k v : ℝ} (hσ : σ ≠ 0) {g g' : HField} (hg : boundaryValue g univ v) (hg' : boundaryValue g' univ v)
    (he : g' = pullAdd hWin φ (fun z => σ * A z + k) g) : EqOn φ id H ∧ g' = g := by
  have hIH : Complex.I ∈ H := show (0:ℝ) < Complex.I.im by simp
  obtain ⟨a, b, c, d, hdet, hM⟩ := N29_8Plane.exists_mob (V := H) hd hb differentiableOn_id (bijOn_id H)
  have hpre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  -- the sign of `c` may be chosen
  obtain ⟨a, b, c, d, hdet, hM, hc0⟩ : ∃ a b c d : ℝ, 0 < a * d - b * c ∧ EqOn φ (realMobius a b c d) H ∧ 0 ≤ c := by
    rcases le_total 0 c with h | h
    · exact ⟨a, b, c, d, hdet, fun z hz => (hM z hz).2, h⟩
    · refine ⟨-a, -b, -c, -d, by linarith, fun z hz => (hM z hz).2.trans ?_, neg_nonneg.2 h⟩
      show ((a : ℂ) * z + b) / (c * z + d) = (((-a : ℝ) : ℂ) * z + ((-b : ℝ) : ℂ)) / (((-c : ℝ) : ℂ) * z + ((-d : ℝ) : ℂ))
      push_cast
      rw [show -(a : ℂ) * z + -b = -(a * z + b) by ring, show -(c : ℂ) * z + -d = -(c * z + d) by ring, neg_div_neg_eq]
  have hO : IsOpen H := QuantumZipper.isOpen_H
  have hder : ∀ z ∈ H, deriv φ z = deriv (realMobius a b c d) z := fun z hz =>
    (hM.eventuallyEq_of_mem (hO.mem_nhds hz)).deriv_eq
  have hA' : Lift H (realMobius a b c d) A := ⟨hA.1, fun z hz => hder z hz ▸ hA.2 z hz⟩
  have hBc : ContinuousOn (fun z => σ * A z + k) H := (continuousOn_const.mul hA.1).add continuousOn_const
  have he' : g' = pullAdd hWin (realMobius a b c d) (fun z => σ * A z + k) g := he.trans (N14_1.pullAdd_congrOn (U := hWin) (V := hWin) hM (fun _ _ => rfl) g)
  rcases hc0.eq_or_lt with h0 | hc
  · -- affine
    subst h0
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdet
    have hv : ∀ z, realMobius a b 0 d z = ((a / d : ℝ) : ℂ) * z + ((b / d : ℝ) : ℂ) := fun z => by
      show ((a : ℂ) * z + b) / (((0 : ℝ) : ℂ) * z + d) = _
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      push_cast; rw [zero_mul, zero_add]; field_simp
    have h1 : ((a / d : ℝ) : ℂ) * Complex.I + ((b / d : ℝ) : ℂ) = Complex.I := by rw [← hv, ← hM hIH, hI]
    have h2 : b / d = 0 := by simpa using congrArg Complex.re h1
    have h3 : a / d = 1 := by simpa using congrArg Complex.im h1
    have hid : EqOn (realMobius a b 0 d) (fun z => z) H := fun z _ => by rw [hv, h2, h3]; simp
    have hφ : EqOn φ (fun z => z) H := hM.trans hid
    refine ⟨hφ, ?_⟩
    have hL : Lift H (fun z : ℂ => z) A := ⟨hA.1, fun z hz => by
      rw [← (hφ.eventuallyEq_of_mem (hO.mem_nhds hz)).deriv_eq]; exact hA.2 z hz⟩
    have h4 : ∀ z ∈ H, A z = A Complex.I := fun z hz => by
      have hL0 : Lift H (fun z : ℂ => z) fun _ => 0 := ⟨continuousOn_const, fun z _ => by
        rw [deriv_id'']; exact ⟨one_ne_zero, by simp [cis]⟩⟩
      simpa using N7_3Fin.lift_diff hpre hL hL0 hz hIH
    set m := σ * A Complex.I + k
    have h5 : g' = shift g m := by
      have h6 : g' = pullAdd hWin (fun z : ℂ => z) (fun _ => 0 + m) g := he'.trans
        (N14_1.pullAdd_congrOn (U := hWin) (V := hWin) hid (fun z hz => by show σ * A z + k = _; rw [h4 z hz, zero_add]) g)
      rw [h6, N28_2P3.pullAdd_const (U := hWin) (W := hWin) (f := fun z : ℂ => z) (g := fun _ => 0) differentiableOn_id (injOn_id _)
        (mapsTo_id _) continuousOn_const]
      congr 1
      exact (N21_2.pullAdd_id_restrict (U := hWin) (V := hWin) le_rfl g).trans (N21_2.restrictField_self g)
    have h8 := N59_2Fin.boundaryValue_unique isOpen_univ univ_nonempty hg' (h5 ▸ N62_8Fin.bv_shift (c := m) hg)
    have h9 : m = 0 := by linarith
    rw [h5, h9]
    exact N25_2Pin.shift_zero g
  · exfalso
    have hmap : MapsTo (realMobius a b c d) H H := hb.mapsTo.congr hM
    have hinj : InjOn (realMobius a b c d) H := hb.injOn.congr hM
    have hdif : DifferentiableOn ℂ (realMobius a b c d) H := hd.congr fun z hz => (hM hz).symm
    have hL := mob_lift (b := b) hdet hc
    set k₀ := A Complex.I - (-2 * ((c : ℂ) * Complex.I + d).arg) with hk0
    have hAe : ∀ z ∈ H, A z = -2 * ((c : ℂ) * z + d).arg + k₀ := fun z hz => by
      have := N7_3Fin.lift_diff hpre hA' hL hz hIH
      linarith
    have hcC : ∀ z : ℂ, ((c : ℂ) * z + d).re = c * z.re + d ∧ ((c : ℂ) * z + d).im = c * z.im := fun z => by constructor <;> simp
    rw [he'] at hg'
    -- to the right of the pole
    have r1 := bv_mob (p := (1 - d) / c) (β := fun z => σ * (-2 * ((c : ℂ) * z + d).arg + k₀) + k) (β₀ := σ * k₀ + k) hdet
      (by field_simp; norm_num) hmap hinj hdif hBc ?_ hg hg'
    -- to the left of the pole
    have r2 := bv_mob (p := (-1 - d) / c) (β := fun z => σ * (-2 * ((-((c : ℂ) * z + d)).arg + π) + k₀) + k) (β₀ := σ * (-2 * π + k₀) + k) hdet
      (by field_simp; norm_num) hmap hinj hdif hBc ?_ hg hg'
    · have h1 : σ * (2 * π) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact hσ h2
      · exact absurd h2 (by positivity)
    · have : ((c : ℂ) * (((-1 - d) / c : ℝ) : ℂ) + d) = -1 := by
        push_cast; rw [mul_div_cancel₀ _ (by exact_mod_cast hc.ne')]; ring
      have h1 : ∀ᶠ z in 𝓝 (((-1 - d) / c : ℝ) : ℂ), 0 < (-((c : ℂ) * z + d)).re :=
        (show ContinuousAt (fun z : ℂ => (-((c : ℂ) * z + d)).re) _ by fun_prop).eventually_const_lt (by beta_reduce; rw [this]; simp)
      filter_upwards [h1] with z hz
      refine ⟨?_, fun hzH => ?_, fun h0 => ?_⟩
      · have h2 : ContinuousAt (fun z : ℂ => (-((c : ℂ) * z + d)).arg) z :=
          (Complex.continuousAt_arg (Or.inl hz)).comp (f := fun z : ℂ => -((c : ℂ) * z + d)) (by fun_prop)
        exact (continuousAt_const.mul ((continuousAt_const.mul (h2.add continuousAt_const)).add continuousAt_const)).add continuousAt_const
      · have h2 : 0 < ((c : ℂ) * z + d).im := by rw [(hcC z).2]; exact mul_pos hc hzH
        have h3 : ((c : ℂ) * z + d).arg = (-((c : ℂ) * z + d)).arg + π := by
          rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h2]; ring
        show σ * A z + k = _
        rw [hAe z hzH, h3]
      · have h2 : (-((c : ℂ) * z + d)).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hz.le, by rw [Complex.neg_im, (hcC z).2, h0]; simp⟩
        show σ * (-2 * ((-((c : ℂ) * z + d)).arg + π) + k₀) + k = _
        rw [h2]; ring
    · have : ((c : ℂ) * (((1 - d) / c : ℝ) : ℂ) + d) = 1 := by
        push_cast; rw [mul_div_cancel₀ _ (by exact_mod_cast hc.ne')]; ring
      have h1 : ∀ᶠ z in 𝓝 (((1 - d) / c : ℝ) : ℂ), 0 < ((c : ℂ) * z + d).re :=
        (show ContinuousAt (fun z : ℂ => ((c : ℂ) * z + d).re) _ by fun_prop).eventually_const_lt (by beta_reduce; rw [this]; simp)
      filter_upwards [h1] with z hz
      refine ⟨?_, fun hzH => ?_, fun h0 => ?_⟩
      · have h2 : ContinuousAt (fun z : ℂ => ((c : ℂ) * z + d).arg) z :=
          (Complex.continuousAt_arg (Or.inl hz)).comp (f := fun z : ℂ => (c : ℂ) * z + d) (by fun_prop)
        exact (continuousAt_const.mul ((continuousAt_const.mul h2).add continuousAt_const)).add continuousAt_const
      · show σ * A z + k = _
        rw [hAe z hzH]
      · have h2 : ((c : ℂ) * z + d).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hz.le, by rw [(hcC z).2, h0]; simp⟩
        show σ * (-2 * ((c : ℂ) * z + d).arg + k₀) + k = _
        rw [h2]; ring

end IGBlueprint.Lib.N64_2Fin
