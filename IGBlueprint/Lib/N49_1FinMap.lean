import IGBlueprint.Lib.N49_1FinRml
import IGBlueprint.Lib.N49_1FinTot

/-!
# Node 49.1: the chart of the cut is measurable (`MapMeas`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N33_1Fin (dh hd)
open IGBlueprint.Lib.N21_1Pair (decodeAngle measurable_decodeAngle_eval)

theorem Fine.cts {v : ℂ} {r : Radial} (h : Fine v r) : Cts r := ⟨h.cW, h.cV⟩

theorem meas_cis : Measurable fun x : ℝ => cis x := by unfold cis; fun_prop

theorem mapMeas (F : FineStep) (Wh : WholeStep) : MapMeas := fun K hK u hu T hT => by
  have hr : Measurable (RT K u) := (Wh K hK u hu).1
  have hT' := hT.measurable_mk
  set T' := hT.mk T
  let W : HField → ℝ := fun g => dW (RT K u g) (T' g)
  let V : HField → ℝ := fun g => dV (RT K u g) (T' g)
  have hW : Measurable W := measurable_decodeAngle_eval.comp ((meas_enc_W.comp hr).prodMk hT')
  have hV : Measurable V := measurable_decodeAngle_eval.comp ((meas_enc_V.comp hr).prodMk hT')
  have he : ∀ᵐ g ∂J K, Fine u (RT K u g) ∧ (ct K u g (T g)).W = W g ∧ (ct K u g (T g)).V = V g ∧ T g = T' g := by
    filter_upwards [F K hK u hu, hT.ae_eq_mk] with g h1 h2
    refine ⟨h1, ?_, ?_, h2⟩
    · show (RT K u g).W (T g) = dW _ _; rw [dW_eq h1.cts, h2]
    · show (RT K u g).V 1 (T g) = dV _ _; rw [dV_eq h1.cts, h2]
  constructor
  · refine ⟨{g | V g - W g ∈ Ioo 0 fullTurn}, (hV.sub hW) measurableSet_Ioo, ?_⟩
    filter_upwards [he] with g ⟨_, h1, h2, _⟩
    refine propext ?_
    show (ct K u g (T g)).V - (ct K u g (T g)).W ∈ _ ↔ V g - W g ∈ _
    rw [h1, h2]
  · let b : HField → ℂ := fun g => cis ((fullTurn - (V g - W g)) / 2)
    let q : ℂ × HField → ℂ := fun p => cis (V p.2) * hd (b p.2) p.1
    have hb : Measurable b := meas_cis.comp ((measurable_const.sub (hV.sub hW)).div_const _)
    have hq : Measurable q := by
      have h1 : Measurable fun p : ℂ × HField => b p.2 := hb.comp measurable_snd
      have h2 : Measurable fun p : ℂ × HField => star (b p.2) := Complex.continuous_conj.measurable.comp h1
      exact (meas_cis.comp (hV.comp measurable_snd)).mul ((measurable_fst.sub h1).div (measurable_fst.sub h2))
    let i : ℂ × HField → ℂ := fun p => N21_1Pair.diskInvRead (InteractingSLE.Sec2.Assembly.enc (RT K u p.2).W, (T' p.2, q p))
    have hi : Measurable i := N21_1Pair.measurable_diskInvRead.comp
      (((meas_enc_W.comp hr).comp measurable_snd).prodMk ((hT'.comp measurable_snd).prodMk hq))
    refine ⟨fun p => (u - i p * star u) / (1 - i p), (measurable_const.sub (hi.mul_const _)).div (measurable_const.sub hi), ?_⟩
    filter_upwards [he] with g ⟨h1, h2, h3, h4⟩ hs z hz
    have h : Cu (ct K u g (T g)) := h1.cu hu hs
    rw [h.f_coord hz]
    have e1 : q (z, g) = FF (ct K u g (T g)) z := by
      show cis (V g) * hd (cis ((fullTurn - (V g - W g)) / 2)) z = cis _ * hd (cis ((fullTurn - ((ct K u g (T g)).V - (ct K u g (T g)).W)) / 2)) z
      rw [h2, h3]
    have e2 : i (z, g) = (ct K u g (T g)).r.inv (ct K u g (T g)).t (FF (ct K u g (T g)) z) := by
      show N21_1Pair.diskInvRead (_, (T' g, q (z, g))) = _
      rw [e1, ← h4]
      unfold N21_1Pair.diskInvRead
      rw [ite_eq_left (show FF (ct K u g (T g)) z ∈ D from h.FF_mem hz)]
      show radialInv (dW (RT K u g)) _ _ = _
      rw [dW_eq h1.cts]; rfl
    show (u - i (z, g) * star u) / (1 - i (z, g)) = _
    rw [e2]; rfl

end IGBlueprint.Lib.N49_1Fin
