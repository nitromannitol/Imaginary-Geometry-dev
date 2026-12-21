import IGBlueprint.Lib.N4_1RealEndpointFlow
import InteractingSLE.WangWu.ImgChartConstIdent

/-! Geometric force reads stay between surviving buffer endpoints, and
all omitted labels stay separated from the driver. These bounds hold
for an arbitrary continuous generated driver as well as for SLE. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.MartChar.RealFlow

theorem canonical_force_bounds {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {T l r : ℝ} (hT : 0≤T) (hl : l<0) (hr : 0<r)
    {uL uR : ℝ → ℂ} (hL : IsForwardSol W (l:ℂ) T uL)
    (hR : IsForwardSol W (r:ℂ) T uR) :
    let gL := fun t => (gmap W t l).re
    let gR := fun t => (gmap W t r).re
    (∀ t∈Icc 0 T, W t∈Ioo (gL t) (gR t)) ∧
    (∀ p∈Icc l 0, ∀ t∈Icc 0 T, -rightImg (fun s => -W s) (-p) t∈Icc (gL t) (W t)) ∧
    (∀ p∈Icc 0 r, ∀ t∈Icc 0 T, rightImg W p t∈Icc (W t) (gR t)) ∧
    (∃ δ>0, ∀ t∈Icc 0 T,
      (∀ p≤l, δ≤W t+rightImg (fun s => -W s) (-p) t) ∧
      ∀ p≥r, δ≤rightImg W p t-W t) := by
  intro gL gR
  have hL' : ∀ t∈Icc 0 T, -rightImg (fun s => -W s) (-l) t=gL t := by
    intro t ht
    have he := WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hW hW0 ht.1 hl (isForwardSol_restrict hL ht.1 ht.2)
    change _=(fwdMap W t l+W t).re
    rw [add_re,ofReal_re]
    linarith
  have hR' : ∀ t∈Icc 0 T, rightImg W r t=gR t := by
    intro t ht
    have he := WangWu.rightImg_sub_eq_re_fwdMap hW hW0 ht.1 hr (isForwardSol_restrict hR ht.1 ht.2)
    change _=(fwdMap W t r+W t).re
    rw [add_re,ofReal_re]
    linarith
  have hgap : ∀ t∈Icc 0 T, W t∈Ioo (gL t) (gR t) := by
    intro t ht
    have hl0 : l<W 0 := hl.trans_eq hW0.symm
    have hr0 : W 0<r := hW0.trans_lt hr
    have hl' := QuantumZipper.re_neg_isForwardSol_real hW hT hL hl0 t ht
    have hr' := QuantumZipper.re_pos_isForwardSol_real hW hT hR hr0 t ht
    change (fwdMap W t l+W t).re<W t ∧ W t<(fwdMap W t r+W t).re
    rw [fwdMap_eq_of_isForwardSol hW hL ht,fwdMap_eq_of_isForwardSol hW hR ht]
    simp only [add_re,ofReal_re]
    exact ⟨by linarith,by linarith⟩
  have hLc := (real_endpoint_flow hW hT hL).1
  have hRc := (real_endpoint_flow hW hT hR).1
  obtain ⟨u,hu,humin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) (hW.continuousOn.sub hLc)
  obtain ⟨v,hv,hvmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) (hRc.sub hW.continuousOn)
  let δ := min (W u-gL u) (gR v-W v)
  refine ⟨hgap,?_,?_,δ,lt_min (sub_pos.2 (hgap u hu).1) (sub_pos.2 (hgap v hv).2),?_⟩
  · intro p hp t ht
    rw [← hL' t ht]
    exact ⟨neg_le_neg (rightImg_mono_index hW.neg ht.1 (neg_le_neg hp.1)),
      by
        have h := le_rightImg hW.neg (-p) ht.1
        change -W t≤rightImg (fun s => -W s) (-p) t at h
        linarith⟩
  · intro p hp t ht
    rw [← hR' t ht]
    exact ⟨le_rightImg hW p ht.1,rightImg_mono_index hW ht.1 hp.2⟩
  · intro t ht
    refine ⟨fun p hp => ?_,fun p hp => ?_⟩
    · have h := rightImg_mono_index hW.neg ht.1 (neg_le_neg hp)
      change rightImg (fun s => -W s) (-l) t≤rightImg (fun s => -W s) (-p) t at h
      have h' := hL' t ht
      have hm : W u-gL u≤W t-gL t := humin ht
      exact (min_le_left _ _).trans (hm.trans (by linarith))
    · have h := rightImg_mono_index hW ht.1 hp
      have h' := hR' t ht
      have hm : gR v-W v≤gR t-W t := hvmin ht
      exact (min_le_right _ _).trans (hm.trans (by linarith))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.canonical_force_bounds
