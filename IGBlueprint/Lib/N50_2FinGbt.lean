import IGBlueprint.Lib.N50_2FinGbs

/-!
# Node 50.2, `LaterStep`: no multiple of the period for the late lenses

`etg_eq`: the angle over the target is the argument of the derivative of the exponential of `ζ`, plus the multiple of the period which belongs to the lower
disk. `late_star`: for a cell over a late lens, with its lift `τ` grounded on the walks of the band, the angle of the lens is the diagonal of `τ` plus the
angle over the target; the multiple of the period is the one of the common disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (br ar0 cl_iff isOpen_H convex_H conf_neginv)
open IGBlueprint.Lib.N57_2Fin (clH_half gi coverIn_pt coverOut_pt gi_mem gi_diff neg_inv_mem neg_inv_inv arg_neg_inv arg_contH H_ne)
open IGBlueprint.Lib.N47_4Fin (dg)
open IGBlueprint.Lib.N29_5Fin (pk lineArc)

variable {d : Host} {F : SphereMap} {C : Chamber} {Z : BankPair} {Φ : SphereMap} {ζ : ℂ → ℂ} {j : ℤ} {δ : ℝ} {P Lz ρ : ℂ → ℂ → ℝ}

theorem inv_lift : Lift H (fun z : ℂ => -z⁻¹) fun z => -2 * z.arg := by
  refine ⟨continuousOn_const.mul arg_contH, fun z hz => ?_⟩
  have h0 := H_ne hz
  have e : deriv (fun z : ℂ => -z⁻¹) z = z⁻¹ * z⁻¹ := by
    refine (hasDerivAt_inv h0).neg.deriv.trans ?_
    rw [neg_neg, sq, mul_inv]
  rw [e]
  show ArgOf (-2 * z.arg) (z⁻¹ * z⁻¹)
  rw [show -2 * z.arg = -z.arg + -z.arg by ring]
  have h4 := N47_2FinLaw.argInv (⟨h0, (Complex.norm_mul_exp_arg_mul_I z).symm⟩ : ArgOf z.arg z)
  exact N47_2FinLaw.argMul h4 h4

/-- The argument of the coordinate at the target. -/
theorem gi_lift {q : ℂ} (hq : q ∈ H) : Lift H (gi q) fun v => coverArgument v + 2 * (gi q v).arg := by
  have l2 := N59_2Fin.lift_cover hq
  have ho : ∀ {v}, v ∈ H → localCoord (coverOut q) v = -(gi q v)⁻¹ := fun {v} hv => by
    show value (coverOut q (pt v)) = _
    rw [coverOut_pt hq hv]; rfl
  have hm : MapsTo (localCoord (coverOut q)) H H := fun v hv => by rw [ho hv]; exact neg_inv_mem (gi_mem hq hv)
  have hd : DifferentiableOn ℂ (localCoord (coverOut q)) H := fun v hv => by
    by_contra hn
    exact (l2.2 v hv).1 (deriv_zero_of_not_differentiableAt fun h => hn h.differentiableWithinAt)
  have h1 := N6_4Fin.lift_comp isOpen_H conf_neginv.hol hd hm inv_lift l2
  refine ⟨(h1.1.add (continuousOn_const (c := 2 * π))).congr fun v hv => ?_, fun v hv => ?_⟩
  · show coverArgument v + 2 * (gi q v).arg = -2 * (localCoord (coverOut q) v).arg + coverArgument v + 2 * π
    rw [ho hv, arg_neg_inv (gi_mem hq hv)]; ring
  · have h2 := N59_2Fin.argOf_add_int (h1.2 v hv) 1
    have h3 : gi q =ᶠ[𝓝 v] (fun z : ℂ => -z⁻¹) ∘ localCoord (coverOut q) := by
      filter_upwards [isOpen_H.mem_nhds hv] with w hw
      show gi q w = -(localCoord (coverOut q) w)⁻¹
      rw [ho hw, neg_inv_inv]
    rw [h3.deriv_eq]
    have h4 : coverArgument v + 2 * (gi q v).arg = -2 * (localCoord (coverOut q) v).arg + coverArgument v + ((1:ℤ):ℝ) * (2 * π) := by
      rw [ho hv, arg_neg_inv (gi_mem hq hv)]; push_cast; ring
    show ArgOf (coverArgument v + 2 * (gi q v).arg) _
    rw [h4]; exact h2

/-- Two arguments of the derivative of the projection. -/
theorem etg_diff (hc : d.clean) (S : Site d) (hζ : Zet d ζ) (hLz : PairLift (closure H \ {0}) ζ Lz) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) :
    Etg d v - ((ζ v).im + dg Lz v) = Etg d w - ((ζ w).im + dg Lz w) := by
  have vC : d.C.valid := hc.2.1.1.1
  have hsub : H ⊆ closure H \ {0} := fun v hv => ⟨subset_closure hv, H_ne hv⟩
  have hd := hζ.diff
  have hi := hζ.inj.mono hsub
  have k1 := dg_lift hd hi (N27_3Fin.pairLift_mono hLz hsub)
  have hE : ∀ z ∈ H, d.C.project (gi d.q z) + d.z = Complex.exp (ζ z) + d.u := fun z hz => by
    refine OnePoint.coe_injective ?_
    show pt (d.C.project (gi d.q z) + d.z) = pt (Complex.exp (ζ z) + d.u)
    rw [← N34_5FinPrj.chartAt_pt vC d.z (gi_mem S.q_mem hz), ← hζ.val z (hsub hz)]
    show d.inC (pt (gi d.q z)) = d.inC (coverIn d.q (pt z))
    rw [coverIn_pt hz]
  have l1 : Lift H (fun z => Complex.exp (ζ z) + d.u) fun z => (ζ z).im + dg Lz z := by
    refine ⟨(Complex.continuous_im.comp_continuousOn hd.continuousOn).add k1.1, fun z hz => ?_⟩
    have h1 : HasDerivAt ζ (deriv ζ z) z := (hd.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt
    rw [(h1.cexp.add_const d.u).deriv]
    exact N47_2FinLaw.argMul (N34_5FinDsk.argOf_exp (ζ z)) (k1.2 z hz)
  have l2 : Lift H (fun z => Complex.exp (ζ z) + d.u) (Etg d) := by
    have h1 := N6_4Fin.lift_comp isOpen_H (N48_2Fin.prj_diff (z := d.z) vC) (gi_diff S.q_mem) (fun z hz => gi_mem S.q_mem hz)
      (N48_2Fin.prj_lift (z := d.z) vC) (gi_lift S.q_mem)
    have h2 := N6_4Fin.lift_congr (g := fun z => Complex.exp (ζ z) + d.u) h1 fun z hz => (hE z hz).symm
    refine ⟨h2.1.congr fun z _ => ?_, fun z hz => ?_⟩
    · show Etg d z = phs d.C (gi d.q z) + (coverArgument z + 2 * (gi d.q z).arg)
      unfold Etg; ring
    · have h3 : ArgOf (phs d.C (gi d.q z) + (coverArgument z + 2 * (gi d.q z).arg)) (deriv (fun z => Complex.exp (ζ z) + d.u) z) := h2.2 z hz
      have h4 : Etg d z = phs d.C (gi d.q z) + (coverArgument z + 2 * (gi d.q z).arg) := by unfold Etg; ring
      rw [h4]; exact h3
  exact N7_3Fin.lift_diff convex_H.isPreconnected l2 l1 hv hw

/-- **The angle over the target.** -/
theorem etg_eq (hc : d.clean) (S : Site d) (R : resolved d) (hF : Fra d F C) (hL : Lat d F C Z Φ ζ j) (hP : Pdt d δ P)
    (hLz : PairLift (closure H \ {0}) ζ Lz) (hρ : PairLift (closure H) (Rch F) ρ)
    (hA : ∀ z ∈ H, Aex d F z = dg ρ z + coverArgument (Rch F z)) {n : ℤ}
    (hn : ∀ z ∈ Hpl δ, ∀ w ∈ Hpl δ, z ≠ w → d.V.turn (Pw d z) (Pw d w) + P z w = Lz (Rch F z) (Rch F w) + ρ z w + n * (2 * π)) {v : ℂ} (hv : v ∈ H) :
    Etg d v = (ζ v).im + dg Lz v + (n - j + ni d - nj d) * (2 * π) := by
  have vV : d.V.valid := S.walls.1.1
  have hsub : H ⊆ closure H \ {0} := fun v hv => ⟨subset_closure hv, H_ne hv⟩
  obtain ⟨hVd, hVi⟩ := N34_5FinDsk.lift_conf vV
  have hz := I_mem
  set z := Complex.I
  have hPd := Pw_diff S R
  have hPi : InjOn (Pw d) H := fun x hx y hy e => hL.pinj hF (subset_closure hx) (subset_closure hy) (Qw_fin S R hx) (Qw_fin S R hy) e
  have hPm : MapsTo (Pw d) H H := fun x hx => Pw_mem S R hx
  have k1 := (dg_comp hPd hPi hPm hVd hVi (N27_3Fin.pairLift_mono vV.2.2.2.2 hsub) hz).add
    (dg_tendsto hPd hPi (N27_3Fin.pairLift_mono hP.pair (Hpl_sub δ)) hz)
  have k2 := (dg_comp hF.rdiff (hF.rinj.mono subset_closure) hF.rmaps hL.zet.diff (hL.zet.inj.mono hsub) (N27_3Fin.pairLift_mono hLz hsub) hz).add
    (dg_tendsto hF.rdiff (hF.rinj.mono subset_closure) (N27_3Fin.pairLift_mono hρ subset_closure) hz)
  have k3 := dg_rel (U := fun z w => d.V.turn (Pw d z) (Pw d w) + P z w) (V := fun z w => Lz (Rch F z) (Rch F w) + ρ z w) (c := n * (2 * π)) hz k1 k2
    fun w hw hzw => hn z (Hpl_sub δ hz) w (Hpl_sub δ hw) hzw
  rw [hP.diag z hz] at k3
  have k4 := hA z hz
  have k5 := congrArg Complex.im (hL.comH (subset_closure hz) (Qw_fin S R hz))
  have k6 : (d.V.liftMap (Pw d z) + j * (2 * π * Complex.I)).im = (d.V.liftMap (Pw d z)).im + j * (2 * π) := by simp
  rw [k6] at k5
  have k7 := etg_diff hc S hL.zet hLz hv (hF.rmaps hz)
  have k8 : Etg d (Rch F z) = coverArgument (Rch F z) + 2 * (gi d.q (Rch F z)).arg + phs d.C (gi d.q (Rch F z)) := rfl
  have k9 : Aex d F z = phs d.V (Pw d z) + Apv d z + (ni d - nj d) * (2 * π) - phs d.C (gi d.q (Rch F z)) - 2 * (gi d.q (Rch F z)).arg := by
    rw [Pw_eq S R hz]; rfl
  have k10 : phs d.V (Pw d z) = (d.V.liftMap (Pw d z)).im + dg d.V.turn (Pw d z) := rfl
  rw [k9, k10] at k4
  linear_combination k7 + k8 - k4 + k3 - k5

end IGBlueprint.Lib.N50_2Fin
