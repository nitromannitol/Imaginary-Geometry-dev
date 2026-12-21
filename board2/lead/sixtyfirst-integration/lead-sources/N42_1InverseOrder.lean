import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1ClosedBoundary
import IGBlueprint.Lib.N2_8

/-! The surviving real part of the closed stage chart is a final interval
on each oriented ray, with a strictly increasing old-real coordinate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex InteractingSLE QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1InverseOrder

open N42_1PhysicalMarks N42_1ClosedBoundary N42_1NewBank Certify2426 MartChar.RealFlow

/-- A current real coordinate off the new track has a live real preimage
on the same side. -/
theorem inverse_live {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    {s : Side} {x : ℝ} (hx : x∈s.ray)
    (hoff : extendFrom H (a.unzip T) (x:ℂ)∉a.track T) :
    ∃ y∈s.ray, extendFrom H (a.unzip T) (x:ℂ)=(y:ℂ) ∧
      ∃ u : ℝ → ℂ, IsForwardSol a.toDrive.realDriver (y:ℂ) T u ∧ u T=(x:ℂ) := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hTl (U:=W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  let p := extendFrom H (a.unzip T) (x:ℂ)
  have hcases := inverse_real_cases hWc hz (NNReal.coe_pos.2 hT) hη hηc x
  change p ∈ (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (T:ℝ) ∨ _ at hcases
  rw [N2_8.image_real_Icc a.η T.coe_nonneg,Real.toNNReal_coe] at hcases
  have hcases' := hcases.resolve_left hoff
  obtain ⟨him,hne,u,hu,he⟩ := hcases'
  change p.im=0 at him
  change p.re≠0 at hne
  change IsForwardSol W (p.re:ℂ) T u at hu
  have hp : p=(p.re:ℂ) := Complex.ext (by simp) (by simp [him])
  obtain ⟨_,_,_,_,hside⟩ := N4_1.real_forward_closed hWc hz (NNReal.coe_pos.2 hT) hne hu
  have hs := hside T ⟨T.coe_nonneg,le_rfl⟩
  rw [add_sub_cancel_right,he,Complex.ofReal_re] at hs
  have hys : p.re∈s.ray := by
    cases s with
    | left => exact by simpa [Side.ray,Side.sign] using hs.mp (by simpa [Side.ray,Side.sign] using hx)
    | right =>
      have hxp : 0<x := by simpa [Side.ray,Side.sign] using hx
      have hn : ¬p.re<0 := mt hs.mpr hxp.not_gt
      simpa [Side.ray,Side.sign] using lt_of_le_of_ne (le_of_not_gt hn) hne.symm
  exact ⟨p.re,hys,hp,u,hu,he⟩

/-- Once one point on a chart ray has a surviving inverse coordinate,
every farther point survives and its preimage is strictly farther as
well. -/
theorem inverse_live_outward {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    {s : Side} {x x' : ℝ} (hx : x∈s.ray) (hx' : x'∈s.ray) (hlt : |x| < |x'|)
    (hoff : extendFrom H (a.unzip T) (x:ℂ)∉a.track T) :
    ∃ y∈s.ray, ∃ y'∈s.ray, |y| < |y'| ∧
      extendFrom H (a.unzip T) (x:ℂ)=(y:ℂ) ∧
      extendFrom H (a.unzip T) (x':ℂ)=(y':ℂ) ∧ (y':ℂ)∉a.track T := by
  let W := a.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have hWT : W T=a.W T := by simp [W,Drive.realDriver]
  obtain ⟨y,hy,hyEq,u,hu,hux⟩ := inverse_live hg hW h0 hT hTl hx hoff
  have hf := fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg,le_rfl⟩
  have hoff' : extendFrom H (a.unzip T) (x':ℂ)∉a.track T := by
    cases s with
    | right =>
      have hxpos : 0<x := by simpa [Side.ray,Side.sign] using hx
      have hxpos' : 0<x' := by simpa [Side.ray,Side.sign] using hx'
      have hxy : x<x' := by simpa [abs_of_pos hxpos,abs_of_pos hxpos'] using hlt
      have hypos : 0<y := by simpa [Side.ray,Side.sign] using hy
      have hya := (exists_isForwardSol_iff_alive hWc (by rwa [hz] : W 0<y)).1 ⟨u,hu⟩
      have he := re_fwdMap_eq_cflow hWc (by rwa [hz] : W 0<y) T.coe_nonneg ⟨u,hu⟩
      rw [hf,hux,Complex.ofReal_re] at he
      have hle := rightImg_le_gImg hWc T.coe_nonneg hypos hya
      unfold gImg at hle
      apply right_edge_off hg hW h0 hT hTl
      change rightImg W 0 T-a.W T<x'
      linarith
    | left =>
      have hxneg : x<0 := by simpa [Side.ray,Side.sign] using hx
      have hxneg' : x'<0 := by simpa [Side.ray,Side.sign] using hx'
      have hxy : x'<x := by simpa [abs_of_neg hxneg,abs_of_neg hxneg'] using hlt
      have hyneg : y<0 := by simpa [Side.ray,Side.sign] using hy
      have hyn : (fun r => -W r) 0 < -y := by change -W 0< -y; rw [hz]; linarith
      have hya := (exists_isForwardSol_iff_alive hWc.neg hyn).1
        ((Certify2426.exists_isForwardSol_neg_iff (W:=W)).1 ⟨u,hu⟩)
      have he := re_fwdMap_eq_neg_cflow hWc (by rwa [hz] : y<W 0) T.coe_nonneg ⟨u,hu⟩
      rw [hf,hux,Complex.ofReal_re] at he
      have hle := rightImg_le_gImg hWc.neg T.coe_nonneg (neg_pos.2 hyneg) hya
      unfold gImg at hle
      change rightImg (fun r => -W r) 0 T ≤ -W T + cflow (fun r => -W r) (-y) T at hle
      apply left_edge_off hg hW h0 hT hTl
      change x'< -rightImg (fun r => -W r) 0 T-a.W T
      linarith
  obtain ⟨y',hy',hyEq',v,hv,hvx⟩ := inverse_live hg hW h0 hT hTl hx' hoff'
  have horder : |y| < |y'| := by
    rcases lt_trichotomy |y| |y'| with h|h|h
    · exact h
    · have heq : y=y' := by cases s <;> simp [Side.ray,Side.sign] at hy hy' <;> simp [abs_of_neg,abs_of_pos,hy,hy'] at h <;> linarith
      have hfv := fwdMap_eq_of_isForwardSol hWc hv ⟨T.coe_nonneg,le_rfl⟩
      rw [heq,hfv,hux,hvx] at hf
      have hh := Complex.ofReal_injective hf
      exact False.elim (hlt.ne (by rw [hh]))
    · have he := forward_real_order hWc hz T.coe_nonneg hy' hy hv hu h
      rw [hux,hvx,Complex.ofReal_re,Complex.ofReal_re] at he
      cases s <;> simp [Side.ray,Side.sign] at hx hx' he <;>
        simp [abs_of_neg,abs_of_pos,hx,hx'] at hlt <;> linarith
  exact ⟨y,hy,y',hy',horder,hyEq,hyEq',by rwa [←hyEq']⟩

end IGBlueprint.Lib.N42_1InverseOrder

#print axioms IGBlueprint.Lib.N42_1InverseOrder.inverse_live
#print axioms IGBlueprint.Lib.N42_1InverseOrder.inverse_live_outward
