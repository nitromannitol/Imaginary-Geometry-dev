import IGBlueprint.Lib.N49_2FinMkrCst
import IGBlueprint.Lib.N49_1FinMap

/-!
# Node 49.2: the order rule and the chart of the cut are measurable (`RuleMeasR`, `MapMeasR`)

The arguments of `N49_1FinRml` and `N49_1FinMap` with the mark of the root. `mapMeasR` takes 35.3: the chart is read from a continuous path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh hd dh_hd one_sub_ne)
open IGBlueprint.Lib.N36_2Fin (swl)
open InteractingSLE.Sec2.Assembly (enc)
open IGBlueprint.Lib.N21_1Pair (decodeAngle decodeAngle_enc measurable_decodeAngle_eval)
open IGBlueprint.Lib.N49_1Fin (Cts meas_H cz_lt dW dW_eq meas_enc_W meas_dies sT meas_sT meas_cis Cu FF)

variable {K : ℝ} {s : Side}

/-- The mark `i`, decoded. -/
def dM (i : ℕ) (r : Radial) : Angle := decodeAngle (enc (r.V i))

theorem dM_eq {i : ℕ} {r : Radial} (h : Cts r) : dM i r = r.V i := decodeAngle_enc (h.2 i)

theorem meas_enc_M (i : ℕ) : Measurable fun r : Radial => enc (r.V i) :=
  OneStrong.measurable_enc.comp ((measurable_pi_apply i).comp N20_1Z.measurable_V)

theorem rule_readR {v w : ℂ} {g : HField} (hv : v ∈ H) (hw : w ∈ H) (hc : Cts (RR K s v g)) : RuleR K s v w g ↔
    (∃ t, hd v w ∉ radialDomain (dW (RR K s v g)) t) ∧
      dM (ix s) (RR K s v g) (sT (dW (RR K s v g)) (hd v w)) - dW (RR K s v g) (sT (dW (RR K s v g)) (hd v w)) ∈ Ioo 0 (2*π) := by
  rw [dW_eq hc, dM_eq hc]
  have h1 : w - star v ≠ 0 := N33_1Fin.sub_star_ne' hv (subset_closure hw)
  have h2 : hd v w ∈ D := mem_ball_zero_iff.2 (cz_lt hv hw)
  have h3 : diskToHalf v (pt (hd v w)) = pt w := by
    rw [N33_1Fin.diskToHalf_pt fun e => one_sub_ne h2 (by rw [e, sub_self]), dh_hd hv h1]
  constructor
  · rintro ⟨z, -, k1, k2, k3⟩
    obtain rfl : z = hd v w := OnePoint.coe_injective (N36_2Fin.inj_toHalf hv (k1.trans h3.symm))
    exact ⟨k2, k3⟩
  · rintro ⟨k2, k3⟩
    exact ⟨_, h2, h3, k2, k3⟩

/-- **The step `RuleMeasR`.** -/
theorem ruleMeasR : RuleMeasR := fun K s hK => by
  have hK0 : 0 < K := by linarith [hK.1]
  have hR := meas_RRm hK0 s
  have a1 : MeasurableSet {p : ℂ × HField | p.1 ∈ H ∧ Cts (RR K s p.1 p.2)} := by
    have : {p : ℂ × HField | p.1 ∈ H ∧ Cts (RR K s p.1 p.2)} = {p | p.1 ∈ H} ∩ RRm K s ⁻¹' N21_3.Cset := by
      ext ⟨v, g⟩
      refine and_congr_right fun hv => ?_
      rw [mem_preimage, RRm_eq hK s hv]; exact Iff.rfl
    rw [this]
    exact (measurable_fst meas_H).inter (hR N21_3.measurableSet_Cset)
  refine ⟨a1, ?_⟩
  let r : (ℂ × ℂ) × HField → Radial := fun p => RRm K s (p.1.1, p.2)
  let ζ : (ℂ × ℂ) × HField → ℂ := fun p => hd p.1.1 p.1.2
  have hr : Measurable r := hR.comp (measurable_fst.fst.prodMk measurable_snd)
  have hζ : Measurable ζ := by
    have h1 : Measurable fun p : (ℂ × ℂ) × HField => star p.1.1 := Complex.continuous_conj.measurable.comp measurable_fst.fst
    exact (measurable_fst.snd.sub measurable_fst.fst).div (measurable_fst.snd.sub h1)
  have h2 := meas_sT hr hζ
  have h3 : Measurable fun p => dM (ix s) (r p) (sT (dW (r p)) (ζ p)) := measurable_decodeAngle_eval.comp (((meas_enc_M (ix s)).comp hr).prodMk h2)
  have h4 : Measurable fun p => dW (r p) (sT (dW (r p)) (ζ p)) := measurable_decodeAngle_eval.comp ((meas_enc_W.comp hr).prodMk h2)
  have e : {p : (ℂ × ℂ) × HField | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ Cts (RR K s p.1.1 p.2) ∧ RuleR K s p.1.1 p.1.2 p.2} =
      ({p | p.1.2 ∈ H} ∩ (fun p : (ℂ × ℂ) × HField => (p.1.1, p.2)) ⁻¹' {p : ℂ × HField | p.1 ∈ H ∧ Cts (RR K s p.1 p.2)}) ∩
      ({p | ∃ t, ζ p ∉ radialDomain (dW (r p)) t} ∩
        {p | dM (ix s) (r p) (sT (dW (r p)) (ζ p)) - dW (r p) (sT (dW (r p)) (ζ p)) ∈ Ioo 0 (2*π)}) := by
    ext ⟨⟨v, w⟩, g⟩
    constructor
    · rintro ⟨hv, hw, hc, h⟩
      have h5 := (rule_readR hv hw hc).1 h
      rw [← RRm_eq hK s hv] at h5
      exact ⟨⟨hw, hv, hc⟩, h5⟩
    · rintro ⟨⟨hw, hv, hc⟩, h5⟩
      refine ⟨hv, hw, hc, (rule_readR hv hw hc).2 ?_⟩
      rw [← RRm_eq hK s hv]; exact h5
  rw [e]
  exact ((measurable_fst.snd meas_H).inter ((measurable_fst.fst.prodMk measurable_snd) a1)).inter
    ((meas_dies hr hζ).inter ((h3.sub h4) measurableSet_Ioo))

/-- **The step `MapMeasR`.** -/
theorem mapMeasR (h35 : Open35_3) : MapMeasR := fun K s hK u hu T hT => by
  have hr : Measurable (RR K s u) := measurable_RR (by linarith [hK.1]) s hu
  have hT' := hT.measurable_mk
  set T' := hT.mk T
  let W : HField → ℝ := fun g => dW (RR K s u g) (T' g)
  let V : HField → ℝ := fun g => dM (ix s) (RR K s u g) (T' g)
  have hW : Measurable W := measurable_decodeAngle_eval.comp ((meas_enc_W.comp hr).prodMk hT')
  have hV : Measurable V := measurable_decodeAngle_eval.comp (((meas_enc_M (ix s)).comp hr).prodMk hT')
  have he : ∀ᵐ g ∂JR K s, FineR s u (RR K s u g) ∧ (cr K s u g (T g)).W = W g ∧ (cr K s u g (T g)).V = V g ∧ T g = T' g := by
    filter_upwards [fineRStep h35 K s hK u hu, hT.ae_eq_mk] with g h1 h2
    have hc : Cts (RR K s u g) := ⟨h1.cW, h1.cV⟩
    refine ⟨h1, ?_, ?_, h2⟩
    · show (RR K s u g).W (T g) = dW _ _; rw [dW_eq hc, h2]
    · show (RR K s u g).V (ix s) (T g) = dM _ _ _; rw [dM_eq hc, h2]
  constructor
  · refine ⟨{g | V g - W g ∈ Ioo 0 fullTurn}, (hV.sub hW) measurableSet_Ioo, ?_⟩
    filter_upwards [he] with g ⟨_, h1, h2, _⟩
    refine propext ?_
    show (cr K s u g (T g)).V - (cr K s u g (T g)).W ∈ _ ↔ V g - W g ∈ _
    rw [h1, h2]
  · let b : HField → ℂ := fun g => cis ((fullTurn - (V g - W g)) / 2)
    let q : ℂ × HField → ℂ := fun p => cis (V p.2) * hd (b p.2) p.1
    have hb : Measurable b := meas_cis.comp ((measurable_const.sub (hV.sub hW)).div_const _)
    have hq : Measurable q := by
      have h1 : Measurable fun p : ℂ × HField => b p.2 := hb.comp measurable_snd
      have h2 : Measurable fun p : ℂ × HField => star (b p.2) := Complex.continuous_conj.measurable.comp h1
      exact (meas_cis.comp (hV.comp measurable_snd)).mul ((measurable_fst.sub h1).div (measurable_fst.sub h2))
    let i : ℂ × HField → ℂ := fun p => N21_1Pair.diskInvRead (enc (RR K s u p.2).W, (T' p.2, q p))
    have hi : Measurable i := N21_1Pair.measurable_diskInvRead.comp
      (((meas_enc_W.comp hr).comp measurable_snd).prodMk ((hT'.comp measurable_snd).prodMk hq))
    refine ⟨fun p => (u - i p * star u) / (1 - i p), (measurable_const.sub (hi.mul_const _)).div (measurable_const.sub hi), ?_⟩
    filter_upwards [he] with g ⟨h1, h2, h3, h4⟩ hs z hz
    have h : Cu (cr K s u g (T g)) := h1.cu hu hs
    rw [h.f_coord hz]
    have e1 : q (z, g) = FF (cr K s u g (T g)) z := by
      show cis (V g) * hd (cis ((fullTurn - (V g - W g)) / 2)) z = cis _ * hd (cis ((fullTurn - ((cr K s u g (T g)).V - (cr K s u g (T g)).W)) / 2)) z
      rw [h2, h3]
    have e2 : i (z, g) = (cr K s u g (T g)).r.inv (cr K s u g (T g)).t (FF (cr K s u g (T g)) z) := by
      show N21_1Pair.diskInvRead (_, (T' g, q (z, g))) = _
      rw [e1, ← h4]
      unfold N21_1Pair.diskInvRead
      rw [ite_eq_left (show FF (cr K s u g (T g)) z ∈ D from h.FF_mem hz)]
      show radialInv (dW (RR K s u g)) _ _ = _
      rw [dW_eq ⟨h1.cW, h1.cV⟩]; rfl
    show (u - i (z, g) * star u) / (1 - i (z, g)) = _
    rw [e2]; rfl

end IGBlueprint.Lib.N49_2Fin
