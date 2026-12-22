import IGBlueprint.Lib.N49_1FinMlk
import IGBlueprint.Lib.N49_1FinTot
import IGBlueprint.Lib.N21_1DiskLogFlow
import IGBlueprint.Lib.N21_1DiskMeanSew

/-!
# Node 49.1, change of the target: the two cuts are the same (`same_of`)

The cut of the branch to `v` at the time `rho T` has the domain, the accesses and the field of the cut of the branch to `u` at the time `T`,
in the scale in which the point which goes to `v` has modulus one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N47_2Fin (Whole hd_zero)
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem sub_star_ne sub_star_ne' hd_dh dh_hd one_sub_ne hasDerivAt_dh)

variable {u v : ℂ} {T : ℝ≥0} {y : ℝ → ℂ}

theorem arg_mem {z : ℂ} (hz : z ∈ H) : z.arg ∈ Ioo 0 π := by
  have h : (0:ℝ) < z.im := hz
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun e => ?_, lt_of_le_of_ne (Complex.arg_le_pi z) fun e => ?_⟩
  · exact h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  · exact h.ne' (Complex.arg_eq_pi_iff.1 e).2

theorem cis_inj {x x' : ℝ} (hx : x ∈ Ioo 0 π) (hx' : x' ∈ Ioo 0 π) (h : cis (2 * x) = cis (2 * x')) : x = x' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hn' : 2 * x = 2 * x' + n * (2 * π) := by simpa using congrArg Complex.im hn
  have hp := Real.pi_pos
  have b1 : (n:ℝ) < 1 := by by_contra h; nlinarith [hx.1, hx.2, hx'.1, hx'.2, not_lt.1 h]
  have b2 : (-1:ℝ) < n := by by_contra h; nlinarith [hx.1, hx.2, hx'.1, hx'.2, not_lt.1 h]
  have c1 : n < 1 := by exact_mod_cast b1
  have c2 : -1 < n := by exact_mod_cast b2
  obtain rfl : n = 0 := by omega
  simp at hn'; exact hn'

theorem norm_cis_arg (z : ℂ) : z = ‖z‖ * cis z.arg := (Complex.norm_mul_exp_arg_mul_I z).symm

/-- **The Möbius map in the coordinates of the half-plane.** -/
theorem Mb_hd {A p z : ℂ} (hA : A ∈ H) (hp : ‖p‖ < 1) (hz : 0 ≤ z.im) (β V : ℝ) :
    Mb β (cis V * p) (cis V * hd A z) = cis (mm β (cis V * p) V) * hd (dh A p) z := by
  have hp' : ‖cis V * p‖ < 1 := by rw [norm_mul, norm_cis, one_mul]; exact hp
  have hpD : p ∈ D := mem_ball_zero_iff.2 hp
  have hzc : z ∈ closure H := by
    have : closure H = {z : ℂ | 0 ≤ z.im} := by
      show closure {z : ℂ | 0 < z.im} = _; exact Complex.closure_setOfPred_lt_im 0
    rw [this]; exact hz
  have h1 := sub_star_ne' hA hzc
  have h2 := sub_star_ne' (dh_mem hA hpD) hzc
  have h3 := one_sub_ne hpD
  have h4 : 1 - conj p ≠ 0 := by rw [← map_one conj, ← map_sub]; exact (map_ne_zero _).2 h3
  have h5 := cis_mul_neg V
  have h6 := cis_ne V
  have e0 : ∀ q : ℂ, Mb β (cis V * p) (cis V * q) = cis β * cis V * ((q - p) / (1 - conj p * q)) := fun q => by
    unfold Mb
    rw [map_mul, conj_cis, show cis (-V) * conj p * (cis V * q) = (cis V * cis (-V)) * (conj p * q) by ring, h5, one_mul, ← mul_sub,
      ← mul_assoc, mul_div_assoc]
  have e1 : cis (mm β (cis V * p) V) = cis β * cis V * ((1 - p) / (1 - conj p)) := by
    rw [cis_mm hp']; have := e0 1; rwa [mul_one, mul_one] at this
  rw [e1, e0, mul_assoc (cis β * cis V)]
  congr 1
  have c1 : hd A z - p = (1 - p) * (z - dh A p) / (z - star A) := by unfold hd dh; field_simp; ring
  have s1 : star (dh A p) = (star A - conj p * A) / (1 - conj p) := by
    unfold dh; rw [Complex.star_def, map_div₀]; simp only [map_sub, map_mul, map_one, Complex.conj_conj]
  have c2 : 1 - conj p * hd A z = (1 - conj p) * (z - star (dh A p)) / (z - star A) := by rw [s1]; unfold hd; field_simp; ring
  rw [c1, c2, div_div_div_cancel_right₀ h1]
  unfold hd
  rw [mul_div_mul_comm]

section

variable {r r' : Radial} (hr : Whole r) (hu : u ∈ H) (hr' : Whole r') (hv : v ∈ H) {A : Curve} (h0 : A.start = pt 0)
    (htr : A.trace = closure half) (hp : A.projectsTo half (pt u) (r.path.map (diskToHalf u)))
    (hq : A.projectsTo half (pt v) (r'.path.map (diskToHalf v))) (F : Fine u r) (F' : Fine v r')
    (h : Old r.W T (cz u v) y)

include hr hu hr' hv h0 htr hp hq F F' h

/-- **The inverse maps.** -/
theorem inv_link {p : ℂ} (hp1 : ‖p‖ < 1) :
    r'.inv (rho r.W T y T).toNNReal (Mb (bet r.W T y (ang u v) T) (y T) p) = Mb (ang u v) (cz u v) (r.inv T p) := by
  obtain ⟨-, l2, -⟩ := drv_link hr hu hr' hv h0 htr hp hq F.start F'.start h le_rfl
  have hc := RadSew.contW hr.cont T
  have hc' := RadSew.contW hr'.cont (rho r.W T y T).toNNReal
  have hpD : p ∈ D := mem_ball_zero_iff.2 hp1
  obtain ⟨x, hx⟩ := (RadGen.bijOn_radialInv hc).mapsTo hpD
  have e1 : x T = p := by rw [← radialMap_eq hx]; exact (RadGen.invOn_radial hc).1 hpD
  have hx' := h.sol_new (b₀ := ang u v) le_rfl hx
  have d1 := h.dom_new (b₀ := ang u v) le_rfl
  have e2 := radialMap_eq hx'
  have hm : Mb (ang u v) (cz u v) (radialInv r.W T p) ∈ radialDomain (Wn r.W T y (ang u v)) (rho r.W T y T).toNNReal := ⟨_, hx'⟩
  have e3 := (dom_maps h.Wn_cont hr'.cont (d1.trans l2.symm)).2 hm
  have hT : ((rho r.W T y T).toNNReal : ℝ) = rho r.W T y T := Real.coe_toNNReal _ (h.rho_nonneg T.coe_nonneg)
  simp only [hT, h.th_rho, e1] at e2
  rw [e2] at e3
  rw [e3]
  exact (RadGen.invOn_radial hc').2 (l2.symm ▸ ⟨_, (RadGen.bijOn_radialInv hc).mapsTo hpD, rfl⟩ : _ ∈ r'.dom _)

omit hu hr' hv h0 htr hp hq F F' in
/-- The angle of the derivative along the flow. -/
theorem ld_flow : (ld ⟨u, r, 1, T⟩ (y T)).im = ∫ s in (0:ℝ)..T, bb (pv r.W T y s) := by
  have hc := RadSew.contW hr.cont T
  have hyT : y T ∈ D := h.sol.2.1 ⟨T.coe_nonneg, le_rfl⟩
  have hz : cz u v ∈ r.dom T := ⟨y, h.sol⟩
  have e1 : r.inv T (y T) = cz u v := by
    rw [← radialMap_eq h.sol]; exact (RadGen.invOn_radial hc).2 hz
  have e2 := N21_1Pair.radial_logDeriv_inverse_cancel hr.cont T hyT
  rw [e1] at e2
  have e3 := N21_1Pair.radialMap_logDeriv_integral hc hz
  have e4 : ld ⟨u, r, 1, T⟩ (y T) = -∫ s in (0:ℝ)..T, N21_1Pair.radialDerivFactor (N21_1Pair.radialImageFactor r.W s (cz u v)) := by
    exact (neg_eq_iff_eq_neg.1 (e2.symm.trans e3))
  have e5 : ∀ s ∈ uIcc (0:ℝ) T, N21_1Pair.radialDerivFactor (N21_1Pair.radialImageFactor r.W s (cz u v)) = 2 / (1 - pv r.W T y s) ^ 2 - 1 := by
    intro s hs
    rw [uIcc_of_le T.coe_nonneg] at hs
    unfold N21_1Pair.radialDerivFactor N21_1Pair.radialImageFactor pv
    rw [N21_3.radialMap_eq_of_le h.sol (Real.toNNReal_le_iff_le_coe.2 hs.2), Real.coe_toNNReal _ hs.1, cl_eq hs]
  have hi : Continuous fun s => 2 / (1 - pv r.W T y s) ^ 2 - 1 :=
    (continuous_const.div ((continuous_const.sub h.cont_pv).pow 2) fun s => pow_ne_zero 2 (ne_one (h.pv_lt s))).sub continuous_const
  rw [e4, intervalIntegral.integral_congr e5, Complex.neg_im]
  have e6 := (Complex.imCLM.intervalIntegral_comp_comm (hi.intervalIntegrable (μ := volume) 0 T))
  simp only [Complex.imCLM_apply] at e6
  rw [← e6, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show -(2 / (1 - pv r.W T y s) ^ 2 - 1).im = bb (pv r.W T y s)
  unfold bb; rw [Complex.sub_im, Complex.one_im, sub_zero]

/-- **The two cuts are the same.** -/
theorem same_of (K : ℝ) (g : HField) (hs : (⟨u, r, 1, T⟩ : OneCut).separated) :
    Same K g ⟨u, r, 1, T⟩ ⟨v, r', 1, (rho r.W T y T).toNNReal⟩ := by
  obtain ⟨l1, -, l3⟩ := drv_link hr hu hr' hv h0 htr hp hq F.start F'.start h le_rfl
  have l4 := mark_link hr hu hr' hv h0 htr hp hq F F' h le_rfl
  have hyT : ‖y T‖ < 1 := h.y_lt ⟨T.coe_nonneg, le_rfl⟩
  set β := bet r.W T y (ang u v) T with hβ
  have hs' : (⟨v, r', 1, (rho r.W T y T).toNNReal⟩ : OneCut).separated := by
    show r'.V 1 _ - r'.W _ ∈ Ioo 0 (2 * π)
    rw [l3, l4]; exact (mm_gap' hyT β).2 hs
  have ca := F.cu hu hs
  have cb := F'.cu hv hs'
  have hlink := fun {p : ℂ} (hp1 : ‖p‖ < 1) => inv_link hr hu hr' hv h0 htr hp hq F F' h hp1
  have hld := ld_flow hr h
  set a : OneCut := ⟨u, r, 1, T⟩
  set b : OneCut := ⟨v, r', 1, (rho r.W T y T).toNNReal⟩
  have hbV : b.V = mm β (y T) a.V := l4
  have hbW : b.W = mm β (y T) a.W := l3
  set p := y T * cis (-a.V) with hpd
  have hp1 : ‖p‖ < 1 := norm_mul_cis hyT _
  have hyp : cis a.V * p = y T := by rw [hpd, mul_left_comm, cis_mul_neg, mul_one]
  set c := dh a.v p with hc
  have hcH : c ∈ H := dh_mem ca.v_mem (mem_ball_zero_iff.2 hp1)
  have hhc : hd a.v c = p := hd_dh ca.v_mem (ne_one hp1)
  have hc0 : c ≠ 0 := fun e => by rw [e] at hcH; exact lt_irrefl (0:ℝ) hcH
  have hs0 : 0 < ‖c‖ := norm_pos_iff.2 hc0
  -- the moving map in the half-plane
  have k1 : ∀ z : ℂ, 0 ≤ z.im → Mb β (y T) (FF a z) = cis b.V * hd c z := fun z hz => by
    have := Mb_hd ca.v_mem hp1 hz β a.V
    rw [hyp] at this; rw [hbV]; exact this
  -- the centre
  have k2 : cis (2 * ((fullTurn - b.gap) / 2)) = cis (2 * c.arg) := by
    have e1 := k1 0 (by simp)
    have e2 : FF a 0 = cis a.W := by
      have := ca.F_zero; rw [ca.F_pt (by simp)] at this; exact OnePoint.coe_injective this
    rw [e2, ← cis_mm hyT, ← hbW, hd_zero hcH, ← cis_add] at e1
    have e3 : 2 * ((fullTurn - b.gap) / 2) = b.W + 2 * π + -b.V := by unfold OneCut.gap fullTurn; ring
    rw [e3, cis_add, cis_add, cis_two_pi, mul_one, e1, ← cis_add]; congr 1; ring
  have k3 : c = ‖c‖ * b.v := by
    have : b.v = cis c.arg := by unfold OneCut.v; rw [cis_inj cb.half_gap (arg_mem hcH) k2]
    rw [this]; exact norm_cis_arg c
  have hs1 : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  have hsm : ∀ z ∈ H, ((‖c‖ : ℝ) : ℂ) * z ∈ H := fun z hz => by
    show 0 < (((‖c‖ : ℝ) : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hs0 hz
  have k4 : ∀ z ∈ H, FF b z = Mb β (y T) (FF a (‖c‖ * z)) := fun z hz => by
    rw [k1 _ (le_of_lt (hsm z hz))]
    have e : hd c (‖c‖ * z) = hd b.v z := by
      have : star c = ‖c‖ * star b.v := by conv_lhs => rw [k3]
                                           simp
      unfold hd
      rw [this]; nth_rewrite 2 [k3]
      rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hs1]
    rw [e]; rfl
  have k5 : ∀ z ∈ H, ff b z = ff a (‖c‖ * z) := fun z hz => by
    have hz' := hsm z hz
    have hlt := ca.FF_lt hz'
    have hi := ca.inv_lt hlt
    have e1 : b.r.inv b.t (FF b z) = Mb (ang u v) (cz u v) (a.r.inv a.t (FF a (‖c‖ * z))) := by rw [k4 z hz]; exact hlink hlt
    have e2 := toHalf_Mb hu hv (mem_ball_zero_iff.1 hi)
    rw [← e1] at e2
    rw [N33_1Fin.diskToHalf_pt fun e => one_sub_ne (cb.inv_lt (cb.FF_lt hz)) (by rw [e, sub_self]),
      N33_1Fin.diskToHalf_pt fun e => one_sub_ne hi (by rw [e, sub_self])] at e2
    exact OnePoint.coe_injective e2
  -- the angles
  have k6 : EqOn (tot b) (fun z => tot a (‖c‖ * z)) H := by
    have hm : MapsTo (fun z : ℂ => ((‖c‖ : ℝ) : ℂ) * z) H H := hsm
    refine lift_uniq cb.tot_cont (ca.tot_cont.comp (continuous_const.mul continuous_id).continuousOn hm) (fun z hz => ?_) cb.v_mem ?_
    · have e1 := cb.tot_arg hz
      have e2 := ca.tot_arg (hm hz)
      have e3 : ff b =ᶠ[𝓝 z] fun z => ff a (((‖c‖ : ℝ) : ℂ) * z) := eventually_of_mem (Cu.isOpen_H.mem_nhds hz) k5
      have d1 : HasDerivAt (fun z => ff a (((‖c‖ : ℝ) : ℂ) * z)) (deriv (ff a) (((‖c‖ : ℝ) : ℂ) * z) * (((‖c‖ : ℝ) : ℂ) * 1)) z :=
        ((ca.ff_diff _ (hm hz)).differentiableAt (Cu.isOpen_H.mem_nhds (hm hz))).hasDerivAt.comp z ((hasDerivAt_id z).const_mul _)
      rw [e3.deriv_eq, d1.deriv, mul_one] at e1
      have e4 : ArgOf 0 (((‖c‖ : ℝ) : ℂ)) := by have := argOf_pos (x := 0) hs0; rwa [show cis 0 = 1 by simp [cis], mul_one] at this
      have e5 := ArgOf.mul' e2 e4
      rw [add_zero] at e5
      exact argOf_cis e1 e5
    · show tot b b.v = tot a (((‖c‖ : ℝ) : ℂ) * b.v)
      rw [cb.tot_centre, ← k3]
      have e1 : FF a c = y T := by unfold FF; rw [hhc, hyp]
      have e2 : a.r.inv a.t (y T) = cz u v := by
        rw [← radialMap_eq h.sol]; exact (RadGen.invOn_radial (RadSew.contW hr.cont T)).2 ⟨y, h.sol⟩
      unfold tot
      rw [ca.α_eq hcH, hhc, e1, e2, hld, hbV, hβ]
      unfold mm bet ang
      ring
  refine ⟨hs', l1, ‖c‖, hs0, fun z hz => ?_, ?_⟩
  · rw [cb.f_pt hz, ca.f_pt (hsm z hz), k5 z hz]
  · rw [cb.field_eq, ca.field_eq]
    have hm : MapsTo (fun z : ℂ => ((‖c‖ : ℝ) : ℂ) * z) H H := hsm
    have e := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) ca.ff_diff ca.ff_inj (fun z hz => ca.ff_mem hz)
      (a := fun z => -chi K * tot a z) (continuousOn_const.mul ca.tot_cont) (g := fun z : ℂ => ((‖c‖ : ℝ) : ℂ) * z) (b := 0)
      ((differentiable_const _).mul differentiable_id).differentiableOn (fun z _ w _ e => mul_left_cancel₀ hs1 e) hm continuousOn_const g
    show _ = pullAdd hWin (fun z : ℂ => ((‖c‖ : ℝ) : ℂ) * z) 0 _
    rw [e]
    exact N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (fun z hz => k5 z hz) (fun z hz => by simp only [Pi.zero_apply, add_zero]; rw [k6 hz]) g

end

end IGBlueprint.Lib.N49_1Fin
