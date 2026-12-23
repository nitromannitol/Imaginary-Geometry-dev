import IGBlueprint.Lib.N49_1FinLaw

/-!
# Node 49.1: the order rule is measurable (`RuleMeas`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N33_1Fin (dh hd dh_hd one_sub_ne hasDerivAt_dh injOn_dh dh_mem localCoord_diskToHalf eventuallyEq_dh points_dWin continuousOn_turn)
open IGBlueprint.Lib.N36_2Fin (Rule swl)
open IGBlueprint.Lib.N36_2Fin.Rad (cw circ_eq tc tc_eq meas_cw meas_tc)
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair (decodeAngle decodeAngle_enc measurable_decodeAngle_eval)

variable {K : ℝ}

theorem meas_H : MeasurableSet H := N36_2Fin.isOpen_H.measurableSet

theorem I_mem : Complex.I ∈ H := by show 0 < Complex.I.im; simp

/-- `v` in the half-plane, `i` off it. -/
def sn (v : ℂ) : ℂ := if v ∈ H then v else Complex.I

theorem sn_mem (v : ℂ) : sn v ∈ H := by
  unfold sn; split_ifs with h
  · exact h
  · exact I_mem

theorem sn_eq {v : ℂ} (h : v ∈ H) : sn v = v := ite_eq_left h

theorem meas_sn : Measurable sn := Measurable.ite meas_H measurable_id measurable_const

/-- The field seen from the target is a measurable function of the target and of the field. -/
def dtf (K : ℝ) (p : HField × ℂ) : DiskField := diskTargetField K (sn p.2) p.1

theorem meas_dtf (K : ℝ) : Measurable (dtf K) := by
  refine N29_2.measurable_pullAdd_chartFamily (Ω := ℂ) (U := hWin) (V := dWin) (fun v => localCoord (diskToHalf (sn v)))
    (fun _ z => -chi K * (π / 2 - 2 * (1 - z).arg)) (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun z hz => ?_) (fun _ => ?_)
    (fun _ _ => measurable_const)
  · rw [points_dWin]
    exact fun z hz => ((hasDerivAt_dh (one_sub_ne hz)).congr_of_eventuallyEq (eventuallyEq_dh hz)).differentiableAt.differentiableWithinAt
  · rw [points_dWin]
    exact fun a ha b hb h => injOn_dh (sn_mem v) ha hb (by rwa [localCoord_diskToHalf ha, localCoord_diskToHalf hb] at h)
  · rw [points_dWin]
    intro z hz
    show _ ∈ H
    rw [localCoord_diskToHalf hz]; exact dh_mem (sn_mem v) hz
  · rw [points_dWin] at hz
    have : (fun v => localCoord (diskToHalf (sn v)) z) = fun v => (sn v - z * star (sn v)) / (1 - z) := funext fun v => localCoord_diskToHalf hz
    rw [this]
    have h1 : Measurable fun v => star (sn v) := Complex.continuous_conj.measurable.comp meas_sn
    exact (meas_sn.sub (measurable_const.mul h1)).div_const _
  · rw [points_dWin]; exact continuousOn_const.mul continuousOn_turn

/-- The branch as one function of the target and of the field. -/
def RTm (K : ℝ) (p : ℂ × HField) : Radial :=
  IGBlueprint.jointDisk K 0 ((tc K (sn p.1).arg, cw (sn p.1).arg K), diskTargetField K (sn p.1) p.2)

theorem meas_RTm (hK : 0 < K) : Measurable (RTm K) := by
  have h0 : Measurable (IGBlueprint.jointDisk K 0) := (jointDisk_spec (K := K) (b := 0) hK).1
  have h1 : Measurable fun p : ℂ × HField => (sn p.1).arg := Complex.measurable_arg.comp (meas_sn.comp measurable_fst)
  have h2 : Measurable fun p : ℂ × HField => diskTargetField K (sn p.1) p.2 := by
    have h := (meas_dtf K).comp (measurable_swap (α := ℂ) (β := HField))
    exact h
  have h4 : Measurable fun p : ℂ × HField => tc K (sn p.1).arg := (meas_tc K).comp h1
  have h5 : Measurable fun p : ℂ × HField => cw (sn p.1).arg K := (meas_cw K).comp h1
  have h6 : Measurable fun p : ℂ × HField => ((tc K (sn p.1).arg, cw (sn p.1).arg K), diskTargetField K (sn p.1) p.2) :=
    (h4.prodMk h5).prodMk h2
  exact h0.comp h6

theorem RTm_eq {v : ℂ} (hv : v ∈ H) (g : HField) : RTm K (v, g) = RT K v g := by
  unfold RTm
  show IGBlueprint.jointDisk K 0 ((tc K (sn v).arg, cw (sn v).arg K), diskTargetField K (sn v) g) =
    IGBlueprint.jointDisk K 0 ((Word.bare.diskConstant K v, Word.bare.circular K v), diskTargetField K v g)
  rw [sn_eq hv, circ_eq, tc_eq hv]

/-! ### Reading a path at a point -/

variable {X : Type} [MeasurableSpace X] {r : X → Radial} {ζ : X → ℂ}

/-- The driver and the closing mark, decoded. -/
def dW (r : Radial) : Angle := decodeAngle (enc r.W)
def dV (r : Radial) : Angle := decodeAngle (enc (r.V 1))

theorem dW_eq {r : Radial} (h : Cts r) : dW r = r.W := decodeAngle_enc h.1
theorem dV_eq {r : Radial} (h : Cts r) : dV r = r.V 1 := decodeAngle_enc (h.2 1)

theorem meas_enc_W : Measurable fun r : Radial => enc r.W := OneStrong.measurable_enc.comp N20_1T.measurable_W
theorem meas_enc_V : Measurable fun r : Radial => enc (r.V 1) := OneStrong.measurable_enc.comp ((measurable_pi_apply 1).comp N20_1Z.measurable_V)

theorem meas_dead (hr : Measurable r) (hζ : Measurable ζ) (t : ℝ≥0) : MeasurableSet {x | ζ x ∉ radialDomain (dW (r x)) t} :=
  (N21_1Pair.measurableSet_diskSurvives.preimage ((meas_enc_W.comp hr).prodMk (measurable_const.prodMk hζ))).compl

theorem dead_mono {W : Angle} {z : ℂ} {s t : ℝ≥0} (h : s ≤ t) (hs : z ∉ radialDomain W s) : z ∉ radialDomain W t :=
  fun ⟨y, hy⟩ => hs ⟨y, N21_3.diskSol_restrict hy h⟩

theorem meas_dies (hr : Measurable r) (hζ : Measurable ζ) : MeasurableSet {x | ∃ t, ζ x ∉ radialDomain (dW (r x)) t} := by
  have : {x | ∃ t, ζ x ∉ radialDomain (dW (r x)) t} = ⋃ n : ℕ, {x | ζ x ∉ radialDomain (dW (r x)) n} := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, dead_mono hn ht⟩
    · rintro ⟨n, hn⟩; exact ⟨n, hn⟩
  rw [this]
  exact MeasurableSet.iUnion fun n => meas_dead hr hζ n

/-- The time at which the point leaves. -/
def sT (W : Angle) (z : ℂ) : ℝ≥0 := sInf {t | z ∉ radialDomain W t}

theorem meas_sT (hr : Measurable r) (hζ : Measurable ζ) : Measurable fun x => sT (dW (r x)) (ζ x) := by
  refine measurable_of_Iio fun a => ?_
  have e : (fun x => sT (dW (r x)) (ζ x)) ⁻¹' Iio a =
      (⋃ n : ℕ, {x | TopologicalSpace.denseSeq ℝ≥0 n < a ∧ ζ x ∉ radialDomain (dW (r x)) (TopologicalSpace.denseSeq ℝ≥0 n)}) ∪
        {x | ∃ t, ζ x ∉ radialDomain (dW (r x)) t}ᶜ ∩ {_x | 0 < a} := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    by_cases hx : ∃ t, ζ x ∉ radialDomain (dW (r x)) t
    · have h1 : ¬ x ∈ {x | ∃ t, ζ x ∉ radialDomain (dW (r x)) t}ᶜ := fun h => h hx
      constructor
      · intro h
        obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt hx h
        obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo ⟨_, (exists_between hta).choose_spec⟩
        exact .inl ⟨n, hn.2, dead_mono hn.1.le ht⟩
      · rintro (⟨n, h2, h3⟩ | h)
        · exact (csInf_le (OrderBot.bddBelow _) h3).trans_lt h2
        · exact absurd hx h.1
    · have h2 : sT (dW (r x)) (ζ x) = 0 := by
        have : {t | ζ x ∉ radialDomain (dW (r x)) t} = ∅ := eq_empty_iff_forall_notMem.2 fun t ht => hx ⟨t, ht⟩
        unfold sT; rw [this]; exact NNReal.sInf_empty
      rw [h2]
      constructor
      · exact fun h => .inr ⟨hx, h⟩
      · rintro (⟨n, h3, h4⟩ | h)
        · exact absurd ⟨_, h4⟩ hx
        · exact h.2
  rw [e]
  exact (MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (meas_dead hr hζ _)).union
    ((meas_dies hr hζ).compl.inter (MeasurableSet.const _))

theorem rule_read {v w : ℂ} {g : HField} (hv : v ∈ H) (hw : w ∈ H) (hc : Cts (RT K v g)) : Rule K v w g ↔
    (∃ t, hd v w ∉ radialDomain (dW (RT K v g)) t) ∧
      dV (RT K v g) (sT (dW (RT K v g)) (hd v w)) - dW (RT K v g) (sT (dW (RT K v g)) (hd v w)) ∈ Ioo 0 (2*π) := by
  rw [dW_eq hc, dV_eq hc]
  have h1 : w - star v ≠ 0 := N33_1Fin.sub_star_ne' hv (subset_closure hw)
  have h2 : hd v w ∈ D := by
    have h3 := dh_hd hv h1
    rw [mem_D_iff]
    exact cz_lt hv hw
  have h3 : diskToHalf v (pt (hd v w)) = pt w := by
    rw [N33_1Fin.diskToHalf_pt fun e => one_sub_ne h2 (by rw [e, sub_self]), dh_hd hv h1]
  constructor
  · rintro ⟨z, -, k1, k2, k3⟩
    obtain rfl : z = hd v w := OnePoint.coe_injective (N36_2Fin.inj_toHalf hv (k1.trans h3.symm))
    exact ⟨k2, k3⟩
  · rintro ⟨k2, k3⟩
    exact ⟨_, h2, h3, k2, k3⟩
where
  mem_D_iff {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem ruleMeas : RuleMeas := fun K hK => by
  have hK0 : 0 < K := by linarith [hK.1]
  have hR := meas_RTm hK0
  have a1 : MeasurableSet {p : ℂ × HField | p.1 ∈ H ∧ Cts (RT K p.1 p.2)} := by
    have : {p : ℂ × HField | p.1 ∈ H ∧ Cts (RT K p.1 p.2)} = {p | p.1 ∈ H} ∩ RTm K ⁻¹' N21_3.Cset := by
      ext ⟨v, g⟩
      refine and_congr_right fun hv => ?_
      rw [mem_preimage, RTm_eq hv]; exact Iff.rfl
    rw [this]
    exact (measurable_fst meas_H).inter (hR N21_3.measurableSet_Cset)
  refine ⟨a1, ?_⟩
  let r : (ℂ × ℂ) × HField → Radial := fun p => RTm K (p.1.1, p.2)
  let ζ : (ℂ × ℂ) × HField → ℂ := fun p => hd p.1.1 p.1.2
  have hr : Measurable r := hR.comp (measurable_fst.fst.prodMk measurable_snd)
  have hζ : Measurable ζ := by
    have h1 : Measurable fun p : (ℂ × ℂ) × HField => star p.1.1 := Complex.continuous_conj.measurable.comp measurable_fst.fst
    exact (measurable_fst.snd.sub measurable_fst.fst).div (measurable_fst.snd.sub h1)
  have h2 := meas_sT hr hζ
  have h3 : Measurable fun p => dV (r p) (sT (dW (r p)) (ζ p)) := measurable_decodeAngle_eval.comp ((meas_enc_V.comp hr).prodMk h2)
  have h4 : Measurable fun p => dW (r p) (sT (dW (r p)) (ζ p)) := measurable_decodeAngle_eval.comp ((meas_enc_W.comp hr).prodMk h2)
  have e : {p : (ℂ × ℂ) × HField | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ Cts (RT K p.1.1 p.2) ∧ Rule K p.1.1 p.1.2 p.2} =
      ({p | p.1.2 ∈ H} ∩ (fun p : (ℂ × ℂ) × HField => (p.1.1, p.2)) ⁻¹' {p : ℂ × HField | p.1 ∈ H ∧ Cts (RT K p.1 p.2)}) ∩
      ({p | ∃ t, ζ p ∉ radialDomain (dW (r p)) t} ∩ {p | dV (r p) (sT (dW (r p)) (ζ p)) - dW (r p) (sT (dW (r p)) (ζ p)) ∈ Ioo 0 (2*π)}) := by
    ext ⟨⟨v, w⟩, g⟩
    constructor
    · rintro ⟨hv, hw, hc, h⟩
      have h5 := (rule_read hv hw hc).1 h
      rw [← RTm_eq hv] at h5
      exact ⟨⟨hw, hv, hc⟩, h5⟩
    · rintro ⟨⟨hw, hv, hc⟩, h5⟩
      refine ⟨hv, hw, hc, (rule_read hv hw hc).2 ?_⟩
      rw [← RTm_eq hv]; exact h5
  rw [e]
  exact ((measurable_fst.snd meas_H).inter ((measurable_fst.fst.prodMk measurable_snd) a1)).inter
    ((meas_dies hr hζ).inter ((h3.sub h4) measurableSet_Ioo))

end IGBlueprint.Lib.N49_1Fin
