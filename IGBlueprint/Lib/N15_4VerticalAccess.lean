import IGBlueprint.Lib.N15_4HeightCut
import InteractingSLE.Foundations.Loewner.YuanTrace

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N15_4
open InteractingSLE
open QuantumZipper (H Hbar fwdMapInv fwdHull)

/-- An interior bank coordinate has a vertical segment whose inverse
image first reaches any fixed height above that bank. Before the endpoint
of the segment the inverse images remain below that height. -/
theorem vertical_access {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0) {t : ℝ} (ht : 0 ≤ t)
    (hB : HasBdryLimits (fwdMapInv W t)) {p h : ℝ}
    (hph : (extendFrom H (fwdMapInv W t) (p:ℂ)).im<h) :
    ∃ d : ℝ,0<d ∧ (fwdMapInv W t ((p:ℂ)+(d:ℂ)*I)).im=h ∧
      ∀ s∈Icc (0:ℝ) 1,(extendFrom H (fwdMapInv W t) ((p:ℂ)+(s*d:ℝ)*I)).im ≤ h := by
  obtain ⟨C,hC⟩ := exists_norm_fwdMapInv_sub_le hW hW0 ht
  let D := |C|+|h|+1
  have hD : 0<D := by dsimp [D]; positivity
  let Q : ℝ→ℂ := fun s=>(p:ℂ)+(s*D:ℝ)*I
  have hQi (s : ℝ) : (Q s).im=s*D := by simp [Q]
  have hQ0 : Q 0=(p:ℂ) := by simp [Q]
  have hQh (s : ℝ) (hs : 0<s) : Q s∈H := by change 0<(Q s).im; rw [hQi]; exact mul_pos hs hD
  have hQm : MapsTo Q (Icc 0 1) Hbar := by
    intro s hs
    change 0≤(Q s).im
    rw [hQi]; exact mul_nonneg hs.1 hD.le
  have hQc : Continuous Q := by unfold Q; fun_prop
  let F := extendFrom H (fwdMapInv W t)
  have hF (z : ℂ) (hz : z∈H) : F z=fwdMapInv W t z :=
    extendFrom_H_eq (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).continuousOn hz
  have htop : h<(F (Q 1)).im := by
    have hnorm := hC (Q 1) (hQh 1 zero_lt_one)
    have hi := Complex.abs_im_le_norm (fwdMapInv W t (Q 1)-Q 1)
    rw [Complex.sub_im,hQi,one_mul,←hF _ (hQh 1 zero_lt_one)] at hi
    rw [←hF _ (hQh 1 zero_lt_one)] at hnorm
    have hbound := (neg_le_abs ((F (Q 1)).im-D)).trans (hi.trans hnorm)
    dsimp [D] at hbound
    linarith [le_abs_self C,le_abs_self h]
  have hc : ContinuousOn (fun s=>(F (Q s)).im) (Icc 0 1) :=
    continuous_im.continuousOn.comp (hB.continuousOn.comp hQc.continuousOn hQm) (mapsTo_univ _ _)
  obtain ⟨v,hv,hvh,hpre⟩ := first_height_cut hc (by simpa [F,hQ0] using hph) htop
  have hd : 0<v*D := mul_pos hv.1 hD
  refine ⟨v*D,hd,?_,?_⟩
  · rw [←hF _ (show (p:ℂ)+(v*D:ℝ)*I∈H from hQh v hv.1)]
    exact hvh
  · intro s hs
    have hsv : s*v∈Icc 0 v := ⟨mul_nonneg hs.1 hv.1.le,by nlinarith [hs.2,hv.1]⟩
    simpa only [F,Q,mul_assoc] using hpre (s*v) hsv

end IGBlueprint.Lib.N15_4
