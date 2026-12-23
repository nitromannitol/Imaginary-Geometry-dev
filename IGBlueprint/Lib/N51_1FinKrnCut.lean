import IGBlueprint.Lib.N51_1FinTreCha
import IGBlueprint.Lib.N49_2FinMkrPai

/-!
# Node 51.1: the unsigned field of a cut in one change of coordinates, and the change of the target

`tt u W t` is the real lift of the angle of the chart `kk u W t`. `uns_eq`: the unsigned field is the negative of one change of coordinates of
the field by the chart. `same_cut`: for two targets with the same domains the chart and the lift at the new time are those at the old time
after a real affine map (the argument of `N49_2FinMkrPai.same_ofR`, for a cut without a separated mark).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N51_1Fin.Krn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre
open IGBlueprint.Lib.N47_2Fin (Whole norm_hd_lt)
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem hd_dh one_sub_ne hasDerivAt_dh)
open IGBlueprint.Lib.N49_1Fin (slit argOf_pos argOf_dh argOf_exp norm_mul_cis Old rho bet cz ang mm Mb Mb_hd lift_uniq argOf_cis toHalf_Mb ld_flow ne_one cis_mul_neg dom_maps)
open IGBlueprint.Lib.N49_1Fin.Cu (isOpen_H arg_cont)
open IGBlueprint.Lib.N49_2Fin (Oth drvR)

/-- The logarithm of the derivative of the inverse radial map. -/
def ldW (W : Angle) (t : ℝ≥0) : ℂ → ℂ := logDeriv D (radialInv W t) (-(t : ℝ))

/-- The angle of the chart of the cell. -/
def tt (W : Angle) (t : ℝ≥0) (z : ℂ) : ℝ :=
  (π/2 - 2 * (1 - radialInv W t (Gg W t z)).arg) + (ldW W t (Gg W t z)).im + Tre.ang W t z

variable {u v : ℂ} {W : Angle} {t : ℝ≥0}

theorem ld_spec (h : Ck u W t) : DifferentiableOn ℂ (ldW W t) D ∧ ldW W t 0 = Complex.ofReal (-(t:ℝ)) ∧
    ∀ z ∈ D, Complex.exp (ldW W t z) = deriv (radialInv W t) z :=
  N21_1Pair.radialInv_logDeriv_spec (RadSew.contW h.cW t)

theorem inv_comp_cont (h : Ck u W t) : ContinuousOn (fun z => radialInv W t (Gg W t z)) H :=
  h.inv_diff.continuousOn.comp G_diff.continuousOn fun _ hz => G_mem hz

theorem tt_cont (h : Ck u W t) : ContinuousOn (tt W t) H :=
  ((continuousOn_const.sub ((arg_cont (inv_comp_cont h) fun _ hz => h.inv_lt (G_lt hz)).const_smul (2:ℝ))).add
    (Complex.continuous_im.comp_continuousOn ((ld_spec h).1.continuousOn.comp G_diff.continuousOn fun _ hz => G_mem hz))).add ang_lift.1

/-- `tt` is a lift of the angle of the chart. -/
theorem tt_arg (h : Ck u W t) {z : ℂ} (hz : z ∈ H) : ArgOf (tt W t z) (deriv (kk u W t) z) := by
  have hG : Gg W t z ∈ D := G_mem hz
  have hp := h.inv_lt (mem_ball_zero_iff.1 hG)
  have d1 := hasDerivAt_dh (u := u) (one_sub_ne hp)
  have d2 := (h.inv_diff _ hG).differentiableAt (RadGen.isOpen_D.mem_nhds hG)
  have d3 := (d1.comp _ d2.hasDerivAt).comp z (G_deriv hz)
  have e : deriv (kk u W t) z = _ := d3.deriv
  rw [e, ← (ld_spec h).2.2 _ hG]
  exact N49_1Fin.ArgOf.mul' (N49_1Fin.ArgOf.mul' (argOf_dh h.u (one_sub_ne hp)) (argOf_exp _)) (ang_arg hz)

/-- **The unsigned field in one change of coordinates.** -/
theorem uns_eq {d : Fusion} (h : Ck d.u (Fusion.r d).W (Fusion.time d)) : Fusion.unsigned d =
    -pullAdd hWin (kk d.u (Fusion.r d).W (Fusion.time d)) (fun z => -chi d.K * tt (Fusion.r d).W (Fusion.time d) z) d.g := by
  obtain ⟨K, w, u, g⟩ := d
  set r := Fusion.r ⟨K, w, u, g⟩
  set t := Fusion.time ⟨K, w, u, g⟩
  have h : Ck u r.W t := h
  have hpts : points dWin = D := N33_1Fin.points_dWin
  have c1 : EqOn (localCoord (diskToHalf u)) (dh u) D := fun z hz => N33_1Fin.localCoord_diskToHalf hz
  have d1 : DifferentiableOn ℂ (dh u) D := fun z hz => (hasDerivAt_dh (one_sub_ne hz)).differentiableAt.differentiableWithinAt
  have b1 : ContinuousOn (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) D :=
    continuousOn_const.mul (continuousOn_const.sub ((arg_cont continuousOn_id fun _ hz => hz).const_smul (2:ℝ)))
  have b2 : ContinuousOn (fun z => -chi K * (ldW r.W t z).im) D :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (ld_spec h).1.continuousOn)
  have hm : MapsTo (radialInv r.W t) D D := fun z hz => h.inv_lt (mem_ball_zero_iff.1 hz)
  have e1 : diskTargetField K u g = pullAdd dWin (dh u) (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) g :=
    N14_1.pullAdd_congrOn (hpts ▸ c1) (fun _ _ => rfl) g
  have e2 : r.rechart 0 (chi K) 0 t (diskTargetField K u g) =
      pullAdd dWin (radialInv r.W t) (fun z => -chi K * (ldW r.W t z).im) (diskTargetField K u g) :=
    N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => by show _ = -chi K * (logDeriv D (r.inv t) (-(t:ℝ)) z).im; ring) _
  have e3 : coordField hWin (localCoord (GG r.W t)) (Tre.ang r.W t) (chi K) (r.rechart 0 (chi K) 0 t (diskTargetField K u g)) =
      pullAdd hWin (Gg r.W t) (fun z => -chi K * Tre.ang r.W t z) (r.rechart 0 (chi K) 0 t (diskTargetField K u g)) :=
    N14_1.pullAdd_congrOn (fun z hz => G_coord hz) (fun _ _ => rfl) _
  have hF : MapsTo (Gg r.W t) H D := fun z hz => G_mem hz
  have k1 := N4_6FieldCompose.pullAdd_comp (U := dWin) (V := dWin) (W := hWin) (hpts ▸ h.inv_diff) (hpts ▸ h.inv_bij.injOn) (hpts ▸ hm)
    (hpts ▸ b2) (g := Gg r.W t) (b := fun z => -chi K * Tre.ang r.W t z) G_diff G_inj (hpts ▸ hF) (continuousOn_const.mul ang_lift.1)
  have k2 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := dWin) (W := hWin) (hpts ▸ d1) (hpts ▸ N33_1Fin.injOn_dh h.u)
    (hpts ▸ fun z hz => dh_mem h.u hz) (hpts ▸ b1) (g := radialInv r.W t ∘ Gg r.W t)
    (b := fun z => -chi K * (ldW r.W t (Gg r.W t z)).im + -chi K * Tre.ang r.W t z)
    (h.inv_diff.comp G_diff hF) (h.inv_bij.injOn.comp G_inj hF) (hpts ▸ hm.comp hF)
    ((b2.comp G_diff.continuousOn hF).add (continuousOn_const.mul ang_lift.1)) g
  show -coordField hWin (localCoord (GG r.W t)) (Tre.ang r.W t) (chi K) (r.rechart 0 (chi K) 0 t (diskTargetField K u g)) = _
  rw [e3, e2, e1, k1, k2]
  congr 1
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => by simp only [tt, Function.comp_apply]; ring) _

/-! ### The change of the target -/

section Link

variable {r r' : Radial} {T : ℝ≥0} {y : ℝ → ℂ} (hr : Whole r) (hu : u ∈ H) (hr' : Whole r') (hv : v ∈ H) (O : Oth u v r r')
  (hs : r.W 0 = 2 * u.arg) (hs' : r'.W 0 = 2 * v.arg) (h : Old r.W T (cz u v) y)

include hr hu hr' hv O hs hs' h

/-- **The inverse maps.** -/
theorem inv_link {p : ℂ} (hp1 : ‖p‖ < 1) :
    r'.inv (rho r.W T y T).toNNReal (Mb (bet r.W T y (N49_1Fin.ang u v) T) (y T) p) = Mb (N49_1Fin.ang u v) (cz u v) (r.inv T p) := by
  obtain ⟨-, l2, -⟩ := drvR hu hr' hv O hs hs' h le_rfl
  have hc := RadSew.contW hr.cont T
  have hc' := RadSew.contW hr'.cont (rho r.W T y T).toNNReal
  have hpD : p ∈ D := mem_ball_zero_iff.2 hp1
  obtain ⟨x, hx⟩ := (RadGen.bijOn_radialInv hc).mapsTo hpD
  have e1 : x T = p := by rw [← radialMap_eq hx]; exact (RadGen.invOn_radial hc).1 hpD
  have hx' := h.sol_new (b₀ := N49_1Fin.ang u v) le_rfl hx
  have d1 := h.dom_new (b₀ := N49_1Fin.ang u v) le_rfl
  have e2 := radialMap_eq hx'
  have hm : Mb (N49_1Fin.ang u v) (cz u v) (radialInv r.W T p) ∈
      radialDomain (N49_1Fin.Wn r.W T y (N49_1Fin.ang u v)) (rho r.W T y T).toNNReal := ⟨_, hx'⟩
  have e3 := (dom_maps h.Wn_cont hr'.cont (d1.trans l2.symm)).2 hm
  have hT : ((rho r.W T y T).toNNReal : ℝ) = rho r.W T y T := Real.coe_toNNReal _ (h.rho_nonneg T.coe_nonneg)
  simp only [hT, h.th_rho, e1] at e2
  rw [e2] at e3
  rw [e3]
  exact (RadGen.invOn_radial hc').2 (l2.symm ▸ ⟨_, (RadGen.bijOn_radialInv hc).mapsTo hpD, rfl⟩ : _ ∈ r'.dom _)

/-- **The charts and the lifts of the two cuts** differ by a real affine map. -/
theorem same_cut (h1 : Ck u r.W T) (h2 : Ck v r'.W (rho r.W T y T).toNNReal) : ∃ a b : ℝ, 0 < a ∧ ∀ z ∈ H, ((a:ℂ) * z + b) ∈ H ∧
    kk u r.W T z = kk v r'.W (rho r.W T y T).toNNReal (a * z + b) ∧ tt r.W T z = tt r'.W (rho r.W T y T).toNNReal (a * z + b) := by
  obtain ⟨-, -, l3⟩ := drvR hu hr' hv O hs hs' h le_rfl
  have hyT : ‖y T‖ < 1 := h.y_lt ⟨T.coe_nonneg, le_rfl⟩
  have hlink := fun {p : ℂ} (hp1 : ‖p‖ < 1) => inv_link hr hu hr' hv O hs hs' h hp1
  have hld : (ldW r.W T (y T)).im = _ := ld_flow hr h
  set β := bet r.W T y (N49_1Fin.ang u v) T with hβ
  set S := (rho r.W T y T).toNNReal with hS
  set p := y T * cis (-r.W T) with hpd
  have hp1 : ‖p‖ < 1 := norm_mul_cis hyT _
  have hyp : cis (r.W T) * p = y T := by rw [hpd, mul_left_comm, cis_mul_neg, mul_one]
  set c := dh Complex.I p with hc
  have hcH : c ∈ H := dh_mem Tre.I_mem (mem_ball_zero_iff.2 hp1)
  have hhc : hd Complex.I c = p := hd_dh Tre.I_mem (ne_one hp1)
  have hc0 : 0 < c.im := hcH
  have hc1 : (c.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  -- the affine map
  refine ⟨c.im⁻¹, -c.re / c.im, inv_pos.2 hc0, ?_⟩
  set A : ℂ → ℂ := fun z => ((c.im⁻¹ : ℝ) : ℂ) * z + ((-c.re / c.im : ℝ) : ℂ) with hA
  have hAH : ∀ z ∈ H, A z ∈ H := fun z hz => by
    show 0 < (((c.im⁻¹ : ℝ) : ℂ) * z + ((-c.re / c.im : ℝ) : ℂ)).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_pos (inv_pos.2 hc0) hz
  have k0 : ∀ z : ℂ, hd c z = hd Complex.I (A z) := fun z => by
    have hcc : c = (c.re : ℂ) + c.im * Complex.I := (Complex.re_add_im c).symm
    have hcs : star c = (c.re : ℂ) - c.im * Complex.I := by
      apply Complex.ext <;> simp
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    have e1 : z - c = c.im * (A z - Complex.I) := by
      simp only [hA]; push_cast; rw [mul_sub, mul_add, ← mul_assoc, mul_inv_cancel₀ hc1, one_mul, mul_div_cancel₀ _ hc1]
      nth_rw 1 [hcc]; ring
    have e2 : z - star c = c.im * (A z - star Complex.I) := by
      simp only [hA]; push_cast; rw [mul_sub, mul_add, ← mul_assoc, mul_inv_cancel₀ hc1, one_mul, mul_div_cancel₀ _ hc1, hcs, hI]; ring
    unfold hd
    rw [e1, e2, mul_div_mul_left _ _ hc1]
  have k1 : ∀ z ∈ H, Mb β (y T) (Gg r.W T z) = Gg r'.W S (A z) := fun z hz => by
    have := Mb_hd Tre.I_mem hp1 (le_of_lt hz) β (r.W T)
    rw [hyp, ← hc, k0 z] at this
    unfold Gg
    rw [this, l3]
  have k5 : ∀ z ∈ H, kk u r.W T z = kk v r'.W S (A z) := fun z hz => by
    have hlt := G_lt (W := r.W) (t := T) hz
    have hi := h1.inv_lt hlt
    have e1 : radialInv r'.W S (Gg r'.W S (A z)) = Mb (N49_1Fin.ang u v) (cz u v) (radialInv r.W T (Gg r.W T z)) := by
      rw [← k1 z hz]; exact hlink hlt
    have e2 := toHalf_Mb hu hv (mem_ball_zero_iff.1 hi)
    rw [← e1] at e2
    rw [N33_1Fin.diskToHalf_pt fun e => one_sub_ne (h2.inv_lt (G_lt (hAH z hz))) (by rw [e, sub_self]),
      N33_1Fin.diskToHalf_pt fun e => one_sub_ne hi (by rw [e, sub_self])] at e2
    exact (OnePoint.coe_injective e2).symm
  have hAd : ∀ z, HasDerivAt A ((c.im⁻¹ : ℝ) : ℂ) z := fun z => by
    have := ((hasDerivAt_id z).const_mul ((c.im⁻¹ : ℝ) : ℂ)).add_const ((-c.re / c.im : ℝ) : ℂ)
    rwa [mul_one] at this
  have k6 : EqOn (tt r.W T) (fun z => tt r'.W S (A z)) H := by
    refine lift_uniq (tt_cont h1) ((tt_cont h2).comp (continuous_iff_continuousAt.2 fun z => (hAd z).continuousAt).continuousOn hAH)
      (fun z hz => ?_) hcH ?_
    · have e1 := tt_arg h1 hz
      have e2 := tt_arg h2 (hAH z hz)
      have e3 : kk u r.W T =ᶠ[𝓝 z] fun z => kk v r'.W S (A z) := eventually_of_mem (isOpen_H.mem_nhds hz) k5
      have d1 := ((h2.k_diff _ (hAH z hz)).differentiableAt (isOpen_H.mem_nhds (hAH z hz))).hasDerivAt.comp z (hAd z)
      have d2 : deriv (fun z => kk v r'.W S (A z)) z = _ := d1.deriv
      rw [e3.deriv_eq, d2] at e1
      have e4 : ArgOf 0 ((c.im⁻¹ : ℝ) : ℂ) := by
        have := argOf_pos (x := 0) (inv_pos.2 hc0); rwa [show cis 0 = 1 by simp [cis], mul_one] at this
      have e5 := N49_1Fin.ArgOf.mul' e2 e4
      rw [add_zero] at e5
      exact argOf_cis e1 e5
    · have e0 : A c = Complex.I := by
        have : (c.im : ℂ) * (A c - Complex.I) = 0 := by
          simp only [hA]; push_cast; rw [mul_sub, mul_add, ← mul_assoc, mul_inv_cancel₀ hc1, one_mul, mul_div_cancel₀ _ hc1]
          nth_rw 1 [← Complex.re_add_im c]; ring
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc1)
      have e1 : Gg r.W T c = y T := by unfold Gg; rw [hhc, hyp]
      have e2 : radialInv r.W T (y T) = cz u v := by
        rw [← radialMap_eq h.sol]; exact (RadGen.invOn_radial (RadSew.contW hr.cont T)).2 ⟨y, h.sol⟩
      have e3 : hd Complex.I Complex.I = 0 := by unfold hd; rw [sub_self, zero_div]
      have e4 : Gg r'.W S Complex.I = 0 := by unfold Gg; rw [e3, mul_zero]
      show tt r.W T c = tt r'.W S (A c)
      rw [e0]
      unfold tt
      rw [ang_eq hcH, ang_eq Tre.I_mem, hhc, e1, e2, e3, e4, hld, radialInv_zero (RadSew.contW hr'.cont S), (ld_spec h2).2.1, l3, hβ]
      unfold mm bet N49_1Fin.ang
      rw [Complex.ofReal_im, sub_zero, Complex.arg_one]
      ring
  exact fun z hz => ⟨hAH z hz, k5 z hz, k6 hz⟩

end Link

end IGBlueprint.Lib.N51_1Fin.Krn
