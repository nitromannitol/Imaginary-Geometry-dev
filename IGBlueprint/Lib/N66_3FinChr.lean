import IGBlueprint.Lib.N66_1FinGeo
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N66_3FinTst

/-!
# Node 66.3: the field of a cell in one change of coordinates

`rh d u` is the chart of the cell `d` over the cover, with the path from `0` to infinity, and `ah d u` a lift of its angle. `coverField_chart`: the
field of the cell is the original field in this chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (gi Cht coverField_eq gi_mem neg_inv_mem neg_inv_inv arg_neg_inv arg_contH chi_dual coverOut_pt coverIn_pt)
open IGBlueprint.Lib.N42_1Fin (Conf)

/-- The chart of a cell over the cover, with the path from `0` to infinity. -/
def rh (d : RoundCell) (u : ℂ) (z : ℂ) : ℂ := gi u (localCoord d.f (-z⁻¹))

/-- A lift of its angle. -/
def ah (d : RoundCell) (u : ℂ) (z : ℂ) : ℝ := (d.projected u).arg (-z⁻¹) + 2 * (rh d u z).arg - 2 * z.arg

variable {K : ℝ} {u : ℂ} {d : RoundCell}

theorem rh_conf (hu : u ∈ H) (h : Cht u d (localCoord d.f)) : Conf (rh d u) := by
  have h1 := h.conf hu
  have h2 := N47_2FinLaw.conf_neginv
  exact ⟨h1.hol.comp h2.hol h2.maps, fun z hz w hw e => h2.inj hz hw (h1.inj (h2.maps hz) (h2.maps hw) e), fun z hz => h1.maps (h2.maps hz)⟩

/-- The chart in the sphere. -/
theorem rh_pt (h : Cht u d (localCoord d.f)) {z : ℂ} (hz : z ∈ H) : coverIn u (d.f (exchange (pt z))) = pt (rh d u z) := by
  rw [N59_2Fin.exchange_of_ne (N57_2Fin.H_ne hz), h.eq _ (neg_inv_mem hz), coverIn_pt (h.maps (neg_inv_mem hz))]; rfl

theorem ah_lift (hu : u ∈ H) (h : Cht u d (localCoord d.f)) (hl : Lift H (localCoord ((d.projected u).chart u)) (d.projected u).arg) :
    Lift H (rh d u) (ah d u) := by
  have h1 := h.conf hu
  have hn := N47_2FinLaw.conf_neginv
  have hinv : Lift H (fun z : ℂ => -z⁻¹) fun z => -(2 * z.arg) := by
    refine ⟨(continuousOn_const.mul arg_contH).neg, fun z hz => ?_⟩
    have h0 := N57_2Fin.H_ne hz
    have e : HasDerivAt (fun z : ℂ => -z⁻¹) ((z ^ 2)⁻¹) z := ((hasDerivAt_inv h0).neg).congr_deriv (neg_neg _)
    rw [e.deriv]
    have a1 : ArgOf z.arg z := ⟨h0, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
    have a2 := N4_5X.argOf_mul a1 a1
    have a3 : ArgOf 0 (1 : ℂ) := ⟨one_ne_zero, by unfold cis; simp⟩
    have a4 := N5_3LiftDivide.argOf_quotient a3 a2
    rw [show (1 : ℂ) / (z * z) = (z ^ 2)⁻¹ by rw [pow_two, one_div], zero_sub, ← two_mul] at a4
    exact a4
  have e1 : EqOn (fun z => gi u (localCoord d.f z)) ((fun w : ℂ => -w⁻¹) ∘ localCoord ((d.projected u).chart u)) H := fun z hz => by
    show _ = -(value (coverOut u (d.f (pt z))))⁻¹
    rw [h.eq z hz, coverOut_pt hu (h.maps hz)]
    exact (neg_inv_inv _).symm
  have hm : MapsTo (localCoord ((d.projected u).chart u)) H H := fun z hz => by
    show value (coverOut u (d.f (pt z))) ∈ H
    rw [h.eq z hz, coverOut_pt hu (h.maps hz)]
    exact neg_inv_mem (gi_mem hu (h.maps hz))
  have hd : DifferentiableOn ℂ (localCoord ((d.projected u).chart u)) H := by
    refine (hn.hol.comp h1.hol h1.maps).congr fun z hz => ?_
    show value (coverOut u (d.f (pt z))) = _
    rw [h.eq z hz, coverOut_pt hu (h.maps hz)]; rfl
  have k1 := N6_4Fin.lift_congr (N6_4Fin.lift_comp QuantumZipper.isOpen_H hn.hol hd hm hinv hl) e1
  have k2 := N6_4Fin.lift_comp QuantumZipper.isOpen_H h1.hol hn.hol hn.maps k1 hinv
  have k3 : Lift H (rh d u) fun z => ah d u z - ((1 : ℤ) : ℝ) * (2 * π) := by
    refine ⟨k2.1.congr fun z hz => ?_, fun z hz => ?_⟩ <;> [skip; have := k2.2 z hz] 
    all_goals
      have e3 : (localCoord ((d.projected u).chart u) (-z⁻¹)).arg = π - (rh d u z).arg := by
        have hz' := neg_inv_mem hz
        show (value (coverOut u (d.f (pt (-z⁻¹))))).arg = _
        rw [h.eq _ hz', coverOut_pt hu (h.maps hz')]
        exact arg_neg_inv (gi_mem hu (h.maps hz'))
      have e4 : ah d u z - ((1 : ℤ) : ℝ) * (2 * π) = -(2 * (localCoord ((d.projected u).chart u) (-z⁻¹)).arg) + (d.projected u).arg (-z⁻¹) + -(2 * z.arg) := by
        rw [e3]; unfold ah; push_cast; ring
    · exact e4
    · show ArgOf (ah d u z - ((1 : ℤ) : ℝ) * (2 * π)) _
      rw [e4]; exact this
  refine ⟨(k3.1.add (continuousOn_const (c := ((1 : ℤ) : ℝ) * (2 * π)))).congr fun z _ => by simp, fun z hz => ?_⟩
  obtain ⟨p1, p2⟩ := k3.2 z hz
  refine ⟨p1, ?_⟩
  have e5 := N34_5FinDsk.cis_turn (ah d u z - ((1 : ℤ) : ℝ) * (2 * π)) 1
  rw [sub_add_cancel] at e5
  rw [e5]; exact p2

/-- **The field of a cell is the field in the chart.** -/
theorem coverField_chart (hK : 0 < K) (hu : u ∈ H) (h : Cht u d (localCoord d.f)) (hA : ContinuousOn (d.projected u).arg H) (g : HField) :
    d.coverField K u g = coordField hWin (rh d u) (ah d u) (chi K) g := by
  have h1 := h.conf hu
  have hn := N47_2FinLaw.conf_neginv
  rw [coverField_eq h hu hA]
  set ρ : ℂ → ℂ := fun z => gi u (localCoord d.f z) with hρ
  set A : ℂ → ℝ := fun z => (d.projected u).arg z - π + 2 * (ρ z).arg with hAd
  have hAc : ContinuousOn A H := (hA.sub continuousOn_const).add (continuousOn_const.mul (arg_contH.comp h1.hol.continuousOn h1.maps))
  have e1 : -coordField hWin ρ A (chi (dual K)) (-g) = pullAdd hWin ρ (fun z => chi (dual K) * A z) g := by
    have hb : ContinuousOn (fun z => -chi (dual K) * A z) H := continuousOn_const.mul hAc
    rw [coordField, N34_5FinDsk.pull_neg h1.hol h1.inj h1.maps hb, neg_neg]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => by ring) _
  show pullAdd hWin (fun z => -z⁻¹) (fun z => chi (dual K) * (π - 2 * z.arg)) (-coordField hWin ρ A (chi (dual K)) (-g)) = _
  have c1 : ContinuousOn (fun z => chi (dual K) * A z) H := continuousOn_const.mul hAc
  have c2 : ContinuousOn (fun z : ℂ => chi (dual K) * (π - 2 * z.arg)) H := continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul arg_contH))
  rw [e1]
  refine (h1.pullAdd_comp hn c1 c2 g).trans ?_
  refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => ?_) _
  show chi (dual K) * ((d.projected u).arg (-z⁻¹) - π + 2 * (rh d u z).arg) + chi (dual K) * (π - 2 * z.arg) = -chi K * _
  rw [chi_dual hK]; unfold ah; ring

end IGBlueprint.Lib.N66_3Fin
