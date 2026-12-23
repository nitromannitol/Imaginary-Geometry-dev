import IGBlueprint.Lib.N63_1FinSwc
import IGBlueprint.Lib.N50_2FinFld
import IGBlueprint.Lib.N43_5FinInF
import IGBlueprint.Lib.N43_1FinPre

/-!
# Node 63.1: the active field in the outward picture

`out_active`: let `J z = -1/z` and let `f` be the chart of a cut. In the outward picture the active field is the pull back of the field under
`J ∘ f ∘ J`, and this chart is the chart `Psw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N43_1Fin (Conf)
open IGBlueprint.Lib.N50_2Fin (cor_J)

/-- The inversion. -/
def Ji (z : ℂ) : ℂ := -z⁻¹

theorem Ji_Ji (z : ℂ) : Ji (Ji z) = z := by unfold Ji; rw [inv_neg, neg_neg, inv_inv]
theorem Ji_map : MapsTo Ji H H := N7_1F.mapsTo_J
theorem Ji_inj : InjOn Ji H := N7_1F.injOn_J
theorem Ji_diff : DifferentiableOn ℂ Ji H := N7_1F.differentiableOn_J

theorem arg_J {z : ℂ} (hz : z ∈ H) : ArgOf (-2 * z.arg) (deriv Ji z) := by
  have h0 : z ≠ 0 := N43_5Fin.ne_zero_of_H hz
  have h1 : deriv Ji z = z⁻¹ * z⁻¹ := by
    refine ((hasDerivAt_inv h0).neg).deriv.trans ?_
    rw [neg_neg, sq, mul_inv]
  rw [h1, show -2 * z.arg = -z.arg + -z.arg by ring]
  have h2 := N25_6Fin.argOf_inv (N25_6Fin.argOf_arg h0)
  exact N25_6Fin.argOf_mul h2 h2

theorem out_two (k : ℝ) (h : HField) : -h = centeredOut k (-(centeredOut k h)) := by
  have h1 := N48_1Fin.out_exch k h
  have h2 := N48_1Fin.out_exch k (-(centeredOut k h))
  rw [h2, neg_neg, h1, N43_3Fin.exch_exch]

theorem cont_c (k : ℝ) : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π)) H :=
  continuousOn_const.mul ((continuousOn_const.mul N50_2Fin.cont_arg).sub continuousOn_const)

/-- **The active field in the outward picture.** -/
theorem out_active {K : ℝ} (hχ : chi K = -chi (dual K)) {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) (t : ℝ≥0) :
    ∃ (V : Window) (G : ℂ → ℂ) (A : ℂ → ℝ), V ≤ hWin ∧ Conf hWin V (Ji ∘ a.unzip t ∘ Ji) G A ∧
      ∀ h : HField, centeredOut (dual K) (a.active K h t) = pullAdd hWin (Ji ∘ a.unzip t ∘ Ji) (fun v => -chi (dual K) * A v) (centeredOut (dual K) h) := by
  set χ := chi (dual K) with hχd
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have h0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  set f := a.unzip t with hf
  set β : ℂ → ℝ := fun z => -N37_3.logTerm a.toDrive.realDriver t z with hβ
  obtain ⟨b1, b2⟩ : Lift H f β := N43_5Fin.lift_unzip hc h0 t.coe_nonneg
  have fd : DifferentiableOn ℂ f H := QuantumZipper.RS.differentiableOn_fwdMapInv hc h0 t.coe_nonneg
  have fi : InjOn f H := QuantumZipper.RS.injOn_fwdMapInv_H hc h0 t.coe_nonneg
  have fm : MapsTo f H H := fun z hz => (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc h0 t.coe_nonneg hz).1
  have hfJ : MapsTo (f ∘ Ji) H H := fm.comp Ji_map
  have dfJ : DifferentiableOn ℂ (f ∘ Ji) H := fd.comp Ji_diff Ji_map
  have ifJ : InjOn (f ∘ Ji) H := fi.comp Ji_inj Ji_map
  have dF : DifferentiableOn ℂ (Ji ∘ f ∘ Ji) H := Ji_diff.comp dfJ hfJ
  have iF : InjOn (Ji ∘ f ∘ Ji) H := Ji_inj.comp ifJ hfJ
  have mF : MapsTo (Ji ∘ f ∘ Ji) H H := Ji_map.comp hfJ
  let A : ℂ → ℝ := fun z => -2 * (f (Ji z)).arg + (β (Ji z) + -2 * z.arg) + 2 * π
  have hA : ContinuousOn A H :=
    ((continuousOn_const.mul (N50_2Fin.cont_arg.comp dfJ.continuousOn hfJ)).add
      ((b1.comp Ji_diff.continuousOn Ji_map).add (continuousOn_const.mul N50_2Fin.cont_arg))).add continuousOn_const
  have hAa : ∀ z ∈ H, ArgOf (A z) (deriv (Ji ∘ f ∘ Ji) z) := fun z hz => by
    have e1 := (Ji_diff.differentiableAt (N29_7Fin.H_open.mem_nhds hz)).hasDerivAt
    have e2 := (fd.differentiableAt (N29_7Fin.H_open.mem_nhds (Ji_map hz))).hasDerivAt
    have e3 := (Ji_diff.differentiableAt (N29_7Fin.H_open.mem_nhds (hfJ hz))).hasDerivAt
    rw [((e3.comp z (e2.comp z e1))).deriv]
    have h1 := N25_6Fin.argOf_mul (arg_J (hfJ hz)) (N25_6Fin.argOf_mul (b2 _ (Ji_map hz)) (arg_J hz))
    refine ⟨h1.1, ?_⟩
    have h2 := N34_5FinDsk.cis_turn (-2 * (f (Ji z)).arg + (β (Ji z) + -2 * z.arg)) 1
    show _ = _ * cis (_ + 2 * π)
    rw [show (-2 * (f (Ji z)).arg + (β (Ji z) + -2 * z.arg) + 2 * π) = -2 * (f (Ji z)).arg + (β (Ji z) + -2 * z.arg) + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring, h2]
    exact h1.2
  obtain ⟨c1, c2⟩ := N43_1Fin.conf_of (W := hWin) N43_1Fin.half_sc dF iF hA hAa
  refine ⟨_, _, A, ?_, c2, fun h => ?_⟩
  · show points _ ⊆ points hWin
    rw [c1]; exact mF.image_subset
  have e0 : a.active K h t = pullAdd hWin f (fun z => χ * β z) h := by
    show pullAdd hWin f (fun z => chi K * N37_3.logTerm a.toDrive.realDriver t z) h = _
    refine congrArg (fun b => pullAdd hWin f b h) (funext fun z => ?_)
    rw [hχ]; simp only [hβ]; ring
  have hβc : ContinuousOn (fun z => χ * β z) H := continuousOn_const.mul b1
  have e1 : -(a.active K h t) = pullAdd hWin f (fun z => -(χ * β z)) (-h) := by
    rw [e0]; 
    have := N34_5FinDsk.pull_neg (U := hWin) (V := hWin) fd fi fm (b := fun z => -(χ * β z)) hβc.neg h
    rw [this]
    refine congrArg Neg.neg (congrArg (fun b => pullAdd hWin f b h) (funext fun z => (neg_neg _).symm))
  have e2 : -h = pullAdd hWin Ji (fun z => χ * (2 * z.arg - π)) (centeredOut (dual K) h) := by
    conv_lhs => rw [out_two (dual K) h]
    show pullAdd hWin Ji _ (- -(centeredOut (dual K) h)) = _
    rw [neg_neg]
  show pullAdd hWin Ji (fun z => χ * (2 * z.arg - π)) (-(a.active K h t)) = _
  rw [e1, e2, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (a := fun z => χ * (2 * z.arg - π)) (b := fun z => -(χ * β z))
      Ji_diff Ji_inj Ji_map (cont_c _) fd fi fm hβc.neg,
    N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := Ji ∘ f) (g := Ji)
      (a := fun z => χ * (2 * (f z).arg - π) + -(χ * β z)) (b := fun z => χ * (2 * z.arg - π)) (Ji_diff.comp fd fm) (Ji_inj.comp fi fm) (Ji_map.comp fm)
      (((cont_c _).comp fd.continuousOn fm).add hβc.neg) Ji_diff Ji_inj Ji_map (cont_c _)]
  refine N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v hv => ?_) _
  show χ * (2 * (f (Ji v)).arg - π) + -(χ * β (Ji v)) + χ * (2 * v.arg - π) = -χ * A v
  simp only [A]; ring

/-- The chart in coordinates. -/
theorem Psw_pt {y : ℂ} {a : Stage} (ha : a ∈ GoodSt) (h0 : tsw y a ≠ 0) {z : ℂ} (hz : z ∈ H) :
    Psw y a (pt z) = pt ((Ji ∘ a.unzip (tsw y a) ∘ Ji) z) := by
  have hc : Continuous a.toDrive.realDriver := ha.2.2.1.1.comp continuous_real_toNNReal
  have h1 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using ha.2.2.2
  unfold Psw
  rw [ite_eq_right h0]
  show exchange (a.zipChart _ (exchange (pt z))) = _
  rw [show exchange (pt z) = pt (Ji z) from N6_3.exchange_pt (N43_5Fin.ne_zero_of_H hz), (LiftedFuture.zipChart_spec ha (pos_iff_ne_zero.2 h0)).2 _ (Ji_map hz)]
  exact N6_3.exchange_pt (N43_5Fin.ne_zero_of_H (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc h1 (tsw y a).coe_nonneg (Ji_map hz)).1)

end IGBlueprint.Lib.N63_1Fin
