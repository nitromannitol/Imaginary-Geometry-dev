import IGBlueprint.Lib.N64_2FinRig
import IGBlueprint.Lib.N64_2FinFrm
import IGBlueprint.Lib.N44_2FinFrm
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N51_1FinKrnCut
import IGBlueprint.Lib.N57_2FinFld
import IGBlueprint.Lib.N27_1FinLaunch
import IGBlueprint.Lib.N49_1FinTot

/-!
# Node 64.2: the field of the cell in one change of coordinates

`Crd σ f g h`: the field `g` is the field `h` read through the chart `f`, with the term `σ arg f' + k` for one continuous argument and one
constant. This is stable under composition (`Crd.comp`), under the change of the sign, and it can be cancelled (`Crd.cancel`). `gap_crd`: the
field of the cell; `uns_crd`: the field after the fusion.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (argOf_inv')

/-- The field `g` is `h` read through `f`. -/
structure Crd (σ : ℝ) (f : ℂ → ℂ) (g h : HField) : Prop where
  diff : DifferentiableOn ℂ f H
  inj : InjOn f H
  maps : MapsTo f H H
  lift : ∃ (A : ℂ → ℝ) (k : ℝ), Lift H f A ∧ g = pullAdd hWin f (fun z => σ * A z + k) h

variable {σ : ℝ} {f f' m : ℂ → ℂ} {g g' h : HField}

theorem H_open : IsOpen H := QuantumZipper.isOpen_H

theorem lift_congr {A : ℂ → ℝ} (hA : Lift H f A) (he : EqOn f f' H) : Lift H f' A :=
  ⟨hA.1, fun z hz => by rw [← (he.eventuallyEq_of_mem (H_open.mem_nhds hz)).deriv_eq]; exact hA.2 z hz⟩

theorem Crd.congr (h1 : Crd σ f g h) (he : EqOn f f' H) : Crd σ f' g h := by
  obtain ⟨A, k, hA, e⟩ := h1.lift
  exact ⟨h1.diff.congr fun z hz => (he hz).symm, h1.inj.congr he, h1.maps.congr he, A, k, lift_congr hA he,
    e.trans (N14_1.pullAdd_congrOn (U := hWin) (V := hWin) he (fun _ _ => rfl) h)⟩

theorem Crd.comp (h1 : Crd σ f g h) (h2 : Crd σ f' g' g) : Crd σ (f ∘ f') g' h := by
  obtain ⟨A, k, hA, e⟩ := h1.lift
  obtain ⟨A', k', hA', e'⟩ := h2.lift
  refine ⟨h1.diff.comp h2.diff h2.maps, h1.inj.comp h2.inj h2.maps, h1.maps.comp h2.maps, fun z => A (f' z) + A' z, k + k',
    ⟨(hA.1.comp h2.diff.continuousOn h2.maps).add hA'.1, fun z hz => ?_⟩, ?_⟩
  · have d1 := (h1.diff _ (h2.maps hz)).differentiableAt (H_open.mem_nhds (h2.maps hz))
    have d2 := (h2.diff _ hz).differentiableAt (H_open.mem_nhds hz)
    rw [deriv_comp z d1 d2]
    exact N49_1Fin.ArgOf.mul' (hA.2 _ (h2.maps hz)) (hA'.2 z hz)
  · rw [e', e, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (a := fun z => σ * A z + k)
      (b := fun z => σ * A' z + k') h1.diff h1.inj h1.maps ((continuousOn_const.mul hA.1).add continuousOn_const) h2.diff h2.inj h2.maps ((continuousOn_const.mul hA'.1).add continuousOn_const)]
    exact N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (fun _ _ => rfl) (fun z _ => by ring) h

theorem Crd.neg (h1 : Crd σ f g h) : Crd (-σ) f (-g) (-h) := by
  obtain ⟨A, k, hA, e⟩ := h1.lift
  refine ⟨h1.diff, h1.inj, h1.maps, A, -k, hA, ?_⟩
  rw [e, N34_5FinDsk.pull_neg (U := hWin) (V := hWin) (b := fun z => -σ * A z + -k) h1.diff h1.inj h1.maps ((continuousOn_const.mul hA.1).add continuousOn_const)]
  congr 1
  exact N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (fun _ _ => rfl) (fun z _ => by ring) h

/-- Two readings of one field, through charts which differ by a map of the half-plane. -/
theorem Crd.cancel (h1 : Crd σ f g h) (h2 : Crd σ f' g' h) (hd : DifferentiableOn ℂ m H) (hi : InjOn m H) (hm : MapsTo m H H)
    (he : EqOn f' (f ∘ m) H) : Crd σ m g' g := by
  obtain ⟨A, k, hA, e⟩ := h1.lift
  obtain ⟨A', k', hA', e'⟩ := h2.congr he |>.lift
  refine ⟨hd, hi, hm, fun z => A' z - A (m z), k' - k, ⟨hA'.1.sub (hA.1.comp hd.continuousOn hm), fun z hz => ?_⟩, ?_⟩
  · have d1 := (h1.diff _ (hm hz)).differentiableAt (H_open.mem_nhds (hm hz))
    have d2 := (hd _ hz).differentiableAt (H_open.mem_nhds hz)
    have h3 := hA'.2 z hz
    rw [deriv_comp z d1 d2] at h3
    have h4 := N49_1Fin.ArgOf.mul' (argOf_inv' (hA.2 _ (hm hz))) h3
    rw [← mul_assoc, inv_mul_cancel₀ (hA.2 _ (hm hz)).1, one_mul] at h4
    show ArgOf (A' z - A (m z)) _
    rwa [show A' z - A (m z) = -A (m z) + A' z by ring]
  · rw [e', e, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (a := fun z => σ * A z + k)
      (b := fun z => σ * (A' z - A (m z)) + (k' - k)) h1.diff h1.inj h1.maps ((continuousOn_const.mul hA.1).add continuousOn_const) hd hi hm
      ((continuousOn_const.mul (hA'.1.sub (hA.1.comp hd.continuousOn hm))).add continuousOn_const)]
    exact N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (fun _ _ => rfl) (fun z _ => by ring) h

/-! ### The field of the cell -/

theorem inv_ne {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => lt_irrefl (0:ℝ) (by rw [h] at hz; exact hz)

theorem inv_maps : MapsTo (fun z : ℂ => -z⁻¹) H H := fun z hz => by
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.2 (inv_ne hz))

theorem inv_lift : Lift H (fun z : ℂ => -z⁻¹) fun z => -2 * z.arg := by
  refine ⟨continuousOn_const.mul fun z hz => (Complex.continuousAt_arg (Or.inr (ne_of_gt hz))).continuousWithinAt, fun z hz => ?_⟩
  have h1 : deriv (fun z : ℂ => -z⁻¹) z = z⁻¹ * z⁻¹ := by
    refine ((hasDerivAt_inv (inv_ne hz)).neg).deriv.trans ?_
    have := inv_ne hz
    field_simp
  have h2 : ArgOf z.arg z := ⟨inv_ne hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  show ArgOf (-2 * z.arg) _
  rw [h1, show -2 * z.arg = -z.arg + -z.arg by ring]
  exact N49_1Fin.ArgOf.mul' (argOf_inv' h2) (argOf_inv' h2)

theorem inv_crd {c : ℝ} (k : ℝ) {a : ℂ → ℝ} (ha : ∀ z ∈ H, a z = c * (-2 * z.arg) + k) (h : HField) :
    Crd c (fun z => -z⁻¹) (pullAdd hWin (fun z => -z⁻¹) a h) h :=
  ⟨fun z hz => ((differentiableAt_inv (inv_ne hz)).neg).differentiableWithinAt, fun z _ w _ e => inv_injective (neg_injective e), inv_maps,
    _, k, inv_lift, N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (fun _ _ => rfl) ha h⟩

theorem exc_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := N33_1Fin.exchange_pt hz

theorem signed_crd (k : ℝ) (X : HField) : Crd (chi k) (fun z => -z⁻¹) (signedIn k X) (-X) :=
  inv_crd (π * chi k) (fun z _ => by ring) _

theorem out_crd (k : ℝ) (X : HField) : Crd (chi k) (fun z => -z⁻¹) (-centeredOut k X) X := by
  have h1 : Crd (-chi k) (fun z => -z⁻¹) (centeredOut k X) (-X) := inv_crd (-(π * chi k)) (fun z _ => by ring) _
  have h2 := h1.neg
  rwa [neg_neg, neg_neg] at h2

/-- **The field of the cell.** -/
theorem gap_crd {d : TargetFrame} {C : Chamber} {D₀ : RoundCell} (hK : 0 < d.K) (h : Frm d C D₀) (hc : Celled d C D₀) :
    Crd (-chi d.K) (localCoord (d.toCell D₀)) (d.gapField D₀) d.g := by
  have hχ : chi (dual d.K) = -chi d.K := N57_2Fin.chi_dual hK
  -- the chart of the cell
  have hch : ∀ z ∈ H, ∃ w ∈ H, D₀.chart Complex.I (pt z) = pt w ∧ pt (-w⁻¹) = diskToHalf Complex.I (D₀.f (pt z)) := fun z hz => by
    have h1 : D₀.f (pt z) ∈ disc := h.sub_disc (h.strip.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
    obtain ⟨y, hy, e⟩ := (N47_2Fin.bijOn_roundIn I_mem).surjOn h1
    have h2 : diskToHalf Complex.I (D₀.f (pt z)) = y := by rw [← e, (N47_2Fin.dth_roundIn I_mem (subset_closure hy)).2]
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨-v⁻¹, inv_maps hv, ?_, by rw [h2]; congr 1; rw [inv_neg, inv_inv, neg_neg]⟩
    show exchange (diskToHalf Complex.I (D₀.f (pt z))) = _
    rw [h2]; exact exc_pt (inv_ne hv)
  set ch := localCoord (D₀.chart Complex.I) with hchd
  have e1 : ∀ z ∈ H, ch z ∈ H ∧ pt (-(ch z)⁻¹) = diskToHalf Complex.I (D₀.f (pt z)) := fun z hz => by
    obtain ⟨w, hw, h1, h2⟩ := hch z hz
    have : ch z = w := by show value (D₀.chart Complex.I (pt z)) = w; rw [h1]; rfl
    rw [this]; exact ⟨hw, h2⟩
  have hL : Lift H ch D₀.arg := hc.data.2.2.1.2.1
  have hd : DifferentiableOn ℂ ch H := fun z hz => (differentiableAt_of_deriv_ne_zero (hL.2 z hz).1).differentiableWithinAt
  have hi : InjOn ch H := fun z hz w hw e => by
    have h1 : diskToHalf Complex.I (D₀.f (pt z)) = diskToHalf Complex.I (D₀.f (pt w)) := by rw [← (e1 z hz).2, e, (e1 w hw).2]
    have hm : ∀ z ∈ H, D₀.f (pt z) ∈ closure disc := fun z hz => subset_closure (h.sub_disc (h.strip.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩))
    exact OnePoint.coe_injective (h.strip.1.1.1.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (N47_2Fin.injOn_dth I_mem (hm z hz) (hm w hw) h1))
  set k := dual d.K
  have c1 : Crd (-chi k) ch (coordField hWin ch D₀.arg (chi k) (centeredOut k d.h)) (centeredOut k d.h) :=
    ⟨hd, hi, fun z hz => (e1 z hz).1, D₀.arg, 0, hL, N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (fun _ _ => rfl) (fun z _ => (add_zero _).symm) _⟩
  have c2 := c1.neg
  rw [neg_neg] at c2
  have c3 := ((out_crd k d.h).comp c2).comp (signed_crd k (coordField hWin ch D₀.arg (chi k) (centeredOut k d.h)))
  change Crd (chi k) _ (d.gapField D₀) d.h at c3
  rw [hχ] at c3
  -- the change of the target
  have key : ∀ z ∈ H, pt ((((fun z : ℂ => -z⁻¹) ∘ ch) ∘ fun z : ℂ => -z⁻¹) z) = diskToHalf Complex.I (D₀.f (exchange (pt z))) := fun z hz => by
    rw [exc_pt (inv_ne hz)]; exact (e1 _ (inv_maps hz)).2
  by_cases he : d.e = pole
  · have h1 : d.h = d.g := ite_eq_left he
    rw [h1] at c3
    refine c3.congr fun z hz => ?_
    show _ = value (d.f (diskToHalf Complex.I (D₀.f (exchange (pt z)))))
    rw [← key z hz, show d.f = id from ite_eq_left he]; rfl
  · have hp : d.p ≠ 0 := N47_2Fin.value_ne_zero h.he h.h0 he
    have h1 : d.h = targetField d.K d.p d.g := ite_eq_right he
    have c4 : Crd (-chi d.K) (N44_2Fin.psi d.p) d.h d.g := by
      refine ⟨fun z hz => (N44_2Fin.psi_deriv (N44_2Fin.H_ne' hz)).differentiableAt.differentiableWithinAt,
        fun z hz w hw e => N44_2Fin.psi_inj hp (N44_2Fin.H_ne' hz) (N44_2Fin.H_ne' hw) e, fun z hz => N44_2Fin.psi_H hp hz,
        targetArgument d.p, 0, N44_2Fin.targ_lift hp, ?_⟩
      rw [h1]
      exact N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (fun _ _ => rfl) (fun z _ => (add_zero _).symm) _
    refine (c4.comp c3).congr fun z hz => ?_
    show value (targetMap d.p (pt _)) = value (d.f (diskToHalf Complex.I (D₀.f (exchange (pt z)))))
    rw [← key z hz, show d.f = targetMap d.p from ite_eq_right he]

/-- **The field after the fusion.** -/
theorem uns_crd {d : Fusion} (h : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) :
    Crd (-chi d.K) (N51_1Fin.Tre.kk d.u (Fusion.r d).W (Fusion.time d)) (-Fusion.unsigned d) d.g := by
  refine ⟨h.k_diff, h.k_inj, fun z hz => h.k_mem hz, N51_1Fin.Krn.tt (Fusion.r d).W (Fusion.time d), 0,
    ⟨N51_1Fin.Krn.tt_cont h, fun z hz => N51_1Fin.Krn.tt_arg h hz⟩, ?_⟩
  rw [N51_1Fin.Krn.uns_eq h, neg_neg]
  exact N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (fun _ _ => rfl) (fun z _ => (add_zero _).symm) _

end IGBlueprint.Lib.N64_2Fin
