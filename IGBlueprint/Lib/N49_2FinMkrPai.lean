import IGBlueprint.Lib.N49_2FinMkrLnk
import IGBlueprint.Lib.N49_1FinPai

/-!
# Node 49.2, change of the target: two branches of the root

`same_ofR`: the cut of the branch to `v` at the new time has the domain, the accesses and the field of the cut of the branch to `u`
(the argument of `N49_1FinSam`). `PairR`: two branches whose domains agree as long as the targets are together. `detR`: an event before a
time of the branch to `u` is read from the branch to `v` (the argument of `N49_1FinPai`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole hd_zero)
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem sub_star_ne sub_star_ne' hd_dh dh_hd one_sub_ne hasDerivAt_dh)
open IGBlueprint.Lib.N49_1Fin (Ur Old rho bet pv cz ang mm Mb Wn th Same Cu FF ff tot argOf_pos argOf_cis lift_uniq cis_two_pi cis_add cis_mul_neg cis_mm mm_gap' norm_mul_cis ne_one Mb_hd arg_mem cis_inj norm_cis_arg toHalf_Mb toHalf_cz dom_maps ld_flow kap kap_eq kap_nonneg rho_restr right_open zero_dom toHalf_zero isEmb Ur_inj cl_mem cl cis_ne)

variable {s : Side} {u v : ℂ} {T : ℝ≥0} {y : ℝ → ℂ}

section

variable {r r' : Radial} (hr : Whole r) (hu : u ∈ H) (hr' : Whole r') (hv : v ∈ H) (O : Oth u v r r') (F : FineR s u r) (F' : FineR s v r')
    (h : Old r.W T (cz u v) y)

include hr hu hr' hv O F F' h

/-- **The inverse maps.** -/
theorem inv_linkR {p : ℂ} (hp1 : ‖p‖ < 1) :
    r'.inv (rho r.W T y T).toNNReal (Mb (bet r.W T y (ang u v) T) (y T) p) = Mb (ang u v) (cz u v) (r.inv T p) := by
  obtain ⟨-, l2, -⟩ := drvR hu hr' hv O F.start F'.start h le_rfl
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

/-- **The two cuts are the same.** -/
theorem same_ofR (K : ℝ) (g : HField) (hs : (⟨u, r, ix s, T⟩ : OneCut).separated) :
    Same K g ⟨u, r, ix s, T⟩ ⟨v, r', ix s, (rho r.W T y T).toNNReal⟩ := by
  obtain ⟨l1, -, l3⟩ := drvR hu hr' hv O F.start F'.start h le_rfl
  have l4 := markR hu hr' hv O F F' h le_rfl
  have hyT : ‖y T‖ < 1 := h.y_lt ⟨T.coe_nonneg, le_rfl⟩
  set β := bet r.W T y (ang u v) T with hβ
  have hs' : (⟨v, r', ix s, (rho r.W T y T).toNNReal⟩ : OneCut).separated := by
    show r'.V (ix s) _ - r'.W _ ∈ Ioo 0 (2 * π)
    rw [l3, l4]; exact (mm_gap' hyT β).2 hs
  have ca := F.cu hu hs
  have cb := F'.cu hv hs'
  have hlink := fun {p : ℂ} (hp1 : ‖p‖ < 1) => inv_linkR hr hu hr' hv O F F' h hp1
  have hld : (N49_1Fin.ld ⟨u, r, ix s, T⟩ (y T)).im = _ := ld_flow hr h
  set a : OneCut := ⟨u, r, ix s, T⟩
  set b : OneCut := ⟨v, r', ix s, (rho r.W T y T).toNNReal⟩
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
      have e5 := N49_1Fin.ArgOf.mul' e2 e4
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

/-! ### Two branches -/

structure PairR (s : Side) (u v : ℂ) (r r' : Radial) : Prop where
  hr : Whole r
  hu : u ∈ H
  hr' : Whole r'
  hv : v ∈ H
  O : Oth u v r r'
  O' : Oth v u r' r
  F : FineR s u r
  F' : FineR s v r'

variable {r r' : Radial}

theorem PairR.symm (L : PairR s u v r r') : PairR s v u r' r := ⟨L.hr', L.hv, L.hr, L.hu, L.O', L.O, L.F', L.F⟩

namespace PairR

variable (L : PairR s u v r r')
include L

theorem old (h : cz u v ∈ r.dom T) : ∃ y, Old r.W T (cz u v) y := by
  obtain ⟨y, hy⟩ := h; exact ⟨y, L.hr.cont, hy⟩

theorem alive_iff : pt v ∈ Ur u r T ↔ cz u v ∈ r.dom T := by
  unfold Ur
  rw [image_image, ← toHalf_cz L.hu L.hv]
  exact (isEmb L.hu).injective.mem_set_image

/-- **The change of time and its inverse.** -/
theorem back (h : cz u v ∈ r.dom T) : Ur v r' (kap r.W (cz u v) T).toNNReal = Ur u r T ∧ cz v u ∈ r'.dom (kap r.W (cz u v) T).toNNReal ∧
    (kap r'.W (cz v u) (kap r.W (cz u v) T).toNNReal).toNNReal = T := by
  have key : ∀ {u v : ℂ} {r r' : Radial} (L : PairR s u v r r') {T : ℝ≥0}, cz u v ∈ r.dom T →
      Ur v r' (kap r.W (cz u v) T).toNNReal = Ur u r T := by
    intro u v r r' L T h
    obtain ⟨y, hy⟩ := L.old h
    rw [kap_eq hy]
    exact (drvR L.hu L.hr' L.hv L.O L.F.start L.F'.start hy le_rfl).1
  have h1 := key L h
  have h2 : cz v u ∈ r'.dom (kap r.W (cz u v) T).toNNReal := by
    rw [← L.symm.alive_iff, h1]
    exact ⟨pt 0, ⟨0, zero_dom L.hr T, rfl⟩, toHalf_zero⟩
  refine ⟨h1, h2, ?_⟩
  have h3 := (key L.symm h2).trans h1
  exact (dom_maps L.hr.cont L.hr.cont (Ur_inj L.hu h3)).1

/-- The branch to `v` in the new time. -/
theorem link (h : Old r.W T (cz u v) y) {x : ℝ≥0} (hs : x ≤ T) :
    r'.W (rho r.W T y x).toNNReal = mm (bet r.W T y (ang u v) x) (y x) (r.W x) ∧
      r'.V (ix s) (rho r.W T y x).toNNReal = mm (bet r.W T y (ang u v) x) (y x) (r.V (ix s) x) :=
  ⟨(drvR L.hu L.hr' L.hv L.O L.F.start L.F'.start h hs).2.2,
    markR L.hu L.hr' L.hv L.O L.F L.F' h hs⟩

theorem same (K : ℝ) (g : HField) (h : cz u v ∈ r.dom T) (hs : (⟨u, r, ix s, T⟩ : OneCut).separated) :
    Same K g ⟨u, r, ix s, T⟩ ⟨v, r', ix s, (kap r.W (cz u v) T).toNNReal⟩ := by
  obtain ⟨y, hy⟩ := L.old h
  rw [kap_eq hy]
  exact same_ofR L.hr L.hu L.hr' L.hv L.O L.F L.F' hy K g hs

end PairR

/-- **Two pairs with the same branch to `v` up to the time `q` have the same branch to `u` up to the new time.** -/
theorem agreeR {r₁ r₁' r₂ r₂' : Radial} (L₁ : PairR s u v r₁ r₁') (L₂ : PairR s u v r₂ r₂') {q : ℝ≥0}
    (hW : EqOn r₁'.W r₂'.W (Iic q)) (hV : EqOn (r₁'.V (ix s)) (r₂'.V (ix s)) (Iic q)) (h : cz v u ∈ r₁'.dom q) :
    cz v u ∈ r₂'.dom q ∧ kap r₁'.W (cz v u) q = kap r₂'.W (cz v u) q ∧ ∀ x : ℝ≥0, (x:ℝ) ≤ kap r₁'.W (cz v u) q →
      r₁.W x = r₂.W x ∧ r₁.V (ix s) x = r₂.V (ix s) x := by
  obtain ⟨y, h1⟩ := L₁.symm.old h
  have h2 : Old r₂'.W q (cz v u) y := ⟨L₂.hr'.cont, by rw [← N23_1.diskSol_eq_of_prefix hW]; exact h1.sol⟩
  have e : ∀ s, pv r₁'.W q y s = pv r₂'.W q y s := fun s => by
    unfold pv; rw [hW (show (cl q s).toNNReal ≤ q from Real.toNNReal_le_iff_le_coe.2 (cl_mem s).2)]
  have e1 : rho r₁'.W q y = rho r₂'.W q y := by funext s; unfold rho; simp only [e]
  have e2 : bet r₁'.W q y (ang v u) = bet r₂'.W q y (ang v u) := by funext s; unfold bet; simp only [e]
  refine ⟨⟨y, h2.sol⟩, by rw [kap_eq h1, kap_eq h2, e1], fun x hx => ?_⟩
  rw [kap_eq h1] at hx
  have h3 := h1.th_mem ⟨x.coe_nonneg, hx⟩
  set x₀ : ℝ≥0 := ⟨_, h3.1⟩
  have hs : x₀ ≤ q := by exact_mod_cast h3.2
  have h4 : (rho r₁'.W q y x₀).toNNReal = x := by
    show (rho r₁'.W q y (th r₁'.W q y x)).toNNReal = x
    rw [h1.rho_th, Real.toNNReal_coe]
  have l1 := L₁.symm.link h1 hs
  have l2 := L₂.symm.link h2 hs
  rw [h4] at l1
  rw [← e1, ← e2, h4, ← hW hs, ← hV hs] at l2
  exact ⟨l1.1.trans l2.1.symm, l1.2.trans l2.2.symm⟩

/-- **The event is read from the branch to `v`.** -/
theorem detR {r₁ r₁' r₂ r₂' : Radial} (L₁ : PairR s u v r₁ r₁') (L₂ : PairR s u v r₂ r₂') {T₁ T₂ t s₁ : ℝ≥0} (hts : t < s₁)
    (hW : EqOn r₁'.W r₂'.W (Iic s₁)) (hV : EqOn (r₁'.V (ix s)) (r₂'.V (ix s)) (Iic s₁))
    (hT : ∀ x x' : ℚ≥0, x < x' → (∀ z : ℝ≥0, z ≤ x' → r₁.W z = r₂.W z ∧ r₁.V (ix s) z = r₂.V (ix s) z) → T₁ ≤ x → T₂ ≤ x)
    (h : cz u v ∈ r₁.dom T₁ ∧ (kap r₁.W (cz u v) T₁).toNNReal ≤ t) :
    cz u v ∈ r₂.dom T₂ ∧ (kap r₂.W (cz u v) T₂).toNNReal ≤ t := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨-, b2, b3⟩ := L₁.back h1
  set a := (kap r₁.W (cz u v) T₁).toNNReal with ha
  -- a later time at which `u` survives
  obtain ⟨δ, hδ, h3⟩ := right_open L₁.hr' b2
  obtain ⟨a', ha1, ha2⟩ : ∃ a' : ℝ≥0, a < a' ∧ (a' : ℝ) < a + δ ∧ a' ≤ s₁ := by
    obtain ⟨e, he, he'⟩ : ∃ e : ℝ≥0, 0 < e ∧ (e:ℝ) < δ := ⟨(δ/2).toNNReal, Real.toNNReal_pos.2 (by linarith), by
      rw [Real.coe_toNNReal _ (by linarith)]; linarith⟩
    refine ⟨min (a + e) s₁, lt_min (lt_add_of_pos_right a he) (h2.trans_lt hts), ?_, min_le_right _ _⟩
    refine lt_of_le_of_lt (NNReal.coe_le_coe.2 (min_le_left _ _)) ?_
    rw [NNReal.coe_add]; linarith
  have h4 : cz v u ∈ r₁'.dom a' := h3 a' ha2.1
  obtain ⟨y, h5⟩ := L₁.symm.old h4
  have h6 : Old r₂'.W a' (cz v u) y :=
    ⟨L₂.hr'.cont, by rw [← N23_1.diskSol_eq_of_prefix (hW.mono (Iic_subset_Iic.2 ha2.2))]; exact h5.sol⟩
  have e1 : ∀ q : ℝ≥0, q ≤ a' → kap r₁'.W (cz v u) q = rho r₁'.W a' y q ∧ kap r₂'.W (cz v u) q = rho r₁'.W a' y q := fun q hq => by
    have h7 := (rho_restr h5 hq).2
    have h8 : cz v u ∈ r₁'.dom q := ⟨y, (rho_restr h5 hq).1.sol⟩
    have h9 := agreeR L₁ L₂ (hW.mono (Iic_subset_Iic.2 (hq.trans ha2.2))) (hV.mono (Iic_subset_Iic.2 (hq.trans ha2.2))) h8
    exact ⟨h7, by rw [← h9.2.1, h7]⟩
  have e2 : (T₁ : ℝ) = rho r₁'.W a' y a := by
    rw [← (e1 a ha1.le).1, ← b3, Real.coe_toNNReal _ (kap_nonneg (rho_restr h5 ha1.le).1)]
  -- the second time is not later
  have h7 : (T₂ : ℝ) ≤ T₁ := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have h8 : (T₁:ℝ) < min c (rho r₁'.W a' y a') := lt_min hc (by rw [e2]; exact h5.rho_mono (by exact_mod_cast ha1))
    obtain ⟨x', hx1, hx2⟩ := exists_rat_btwn h8
    obtain ⟨x, hx3, hx4⟩ := exists_rat_btwn hx1
    have p1 : (0:ℚ) ≤ x := by exact_mod_cast (T₁.coe_nonneg.trans hx3.le)
    have p2 : (0:ℚ) ≤ x' := by exact_mod_cast (T₁.coe_nonneg.trans hx1.le)
    have h9 := agreeR L₁ L₂ (hW.mono (Iic_subset_Iic.2 ha2.2)) (hV.mono (Iic_subset_Iic.2 ha2.2)) h4
    have h10 := hT ⟨x, p1⟩ ⟨x', p2⟩ (by exact_mod_cast hx4) (fun z hz => h9.2.2 z (by
      rw [(e1 a' le_rfl).1]
      have : (z:ℝ) ≤ x' := by exact_mod_cast hz
      exact this.trans (hx2.le.trans (min_le_right _ _)))) (by
        rw [← NNReal.coe_le_coe]; exact hx3.le)
    have h11 : (T₂:ℝ) ≤ x := by exact_mod_cast h10
    exact h11.trans ((hx4.trans (hx2.trans_le (min_le_left _ _))).le)
  have h8 := h5.th_mem (s := a) ⟨T₂.coe_nonneg, h7.trans e2.le⟩
  set b : ℝ≥0 := ⟨_, h8.1⟩
  have hb : b ≤ a := by exact_mod_cast h8.2
  have e3 : (kap r₂'.W (cz v u) b).toNNReal = T₂ := by
    rw [(e1 b (hb.trans ha1.le)).2]
    show (rho r₁'.W a' y (th r₁'.W a' y T₂)).toNNReal = T₂
    rw [h5.rho_th, Real.toNNReal_coe]
  obtain ⟨-, c2, c3⟩ := L₂.symm.back (T := b) ⟨y, (rho_restr h6 (hb.trans ha1.le)).1.sol⟩
  rw [e3] at c2 c3
  exact ⟨c2, by rw [c3]; exact hb.trans h2⟩

end IGBlueprint.Lib.N49_2Fin
