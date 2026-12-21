import IGBlueprint.Lib.N3_2OwnDHatBound
import InteractingSLE.Spec.ZhanGT4.DualSeedRemoteRegularity

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The second actual divided difference is continuous at every own
time. At a collapsed seed interval the holomorphic moving-box
extension fixes the genuine diagonal derivative; at distinct
endpoints its quotient formula gives the same read. -/
theorem continuousOn_second_seed_slope {W U a V : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T r : ℝ}
    (h : OwnData W K φ T a U) (hr : 0<r)
    (hV : ContinuousOn V (Icc 0 T))
    (hclear : ∀ t∈Icc 0 T,∀ z∈uIcc (W t) (V t),
      Disjoint (ball (z:ℂ) r) ((fun z=>fwdMap W t z+W t) '' K)) :
    ContinuousOn (fun t=>dslope (dslope (fun z : ℝ=>(ownExt W U a φ t z).re) (W t)) (W t) (V t))
      (Icc 0 T) := by
  let F (t : ℝ) (z : ℝ) := (ownExt W U a φ t z).re
  have hW := h.cont.continuousOn
  have hclrW (s : ℝ) (hs : s∈Icc 0 T) := hclear s hs _ left_mem_uIcc
  have hclrV (s : ℝ) (hs : s∈Icc 0 T) := hclear s hs _ right_mem_uIcc
  have hL : ContinuousOn (fun t=>dslope (F t) (W t) (V t)) (Icc 0 T) :=
    h.continuousOn_dslope_moving hr hW hV hclrW hclrV
  have hFd : ContinuousOn (fun t=>deriv (F t) (W t)) (Icc 0 T) := by
    apply (h.continuousOn_frzA 1).congr
    intro t ht
    exact (own_interval_real_derivative h ht hr (hclrW t ht)).2
  intro t ht
  by_cases he : W t=V t
  · obtain ⟨b,c,hJ,hJn,htJ,hm,hd,hc⟩ := h.exists_holo_moving_box hr hW hV hclrW ht he.symm
    let G (s : ℝ) (z : ℂ) := dslope (ownExt W U a φ s) (W s) z
    have hdG (s : ℝ) (hs : s∈Icc b c) : DifferentiableOn ℂ (G s) (ball (W t:ℂ) (r/4)) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (hm s hs).1)).2 (hd s hs)
    have hcG : ContinuousOn (fun p : ℝ×ℂ=>G p.1 p.2) (Icc b c×ˢball (W t:ℂ) (r/4)) := by
      -- The family divided-difference lemma includes its holomorphic diagonal.
      exact continuousOn_dslope_family (G:=fun s=>ownExt W U a φ s) (Z:=fun s=>(W s:ℂ))
        hd hc (Complex.continuous_ofReal.comp_continuousOn (hW.mono hJ)) (fun s hs=>(hm s hs).1)
    have hh := continuousOn_dslope_real_family hdG hcG (hW.mono hJ) (hV.mono hJ)
      (fun s hs=>(hm s hs).1) (fun s hs=>(hm s hs).2)
    have hEq (s : ℝ) (hs : s∈Icc b c) :
        (fun z : ℝ=>(G s z).re)=dslope (F s) (W s) := by
      funext z
      exact (dslope_restrict_re ((hd s hs).differentiableAt (isOpen_ball.mem_nhds (hm s hs).1))).symm
    exact ((hh.congr (fun s hs=>by rw [hEq s hs])) t htJ).mono_of_mem_nhdsWithin hJn
  · have hn := ((hW.sub hV) t ht).eventually_ne (sub_ne_zero.2 he)
    have hh := ((hFd.sub hL) t ht).div ((hW.sub hV) t ht) (sub_ne_zero.2 he)
    apply hh.congr_of_eventuallyEq
    · filter_upwards [hn] with s hs
      exact (eq_div_iff hs).2 (by rw [mul_comm,←second_dslope_seed_gap (F:=F s) (sub_ne_zero.1 hs)])
    · exact (eq_div_iff (sub_ne_zero.2 he)).2 (by rw [mul_comm,←second_dslope_seed_gap (F:=F t) he])

/-- The second divided difference is uniformly bounded on the actual
seed interval. A second derivative bound controls the off-diagonal
quotient through the mean value theorem and the true diagonal
through the holomorphic Taylor identity. -/
theorem second_seed_slope_bound {W U a V : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T r t : ℝ}
    (h : OwnData W K φ T a U) (hr : 0<r) (ht : t∈Icc 0 T)
    (hclear : ∀ z∈uIcc (W t) (V t),
      Disjoint (ball (z:ℂ) r) ((fun z=>fwdMap W t z+W t) '' K)) :
    |dslope (dslope (fun z : ℝ=>(ownExt W U a φ t z).re) (W t)) (W t) (V t)|≤384/r := by
  let f := ownExt W U a φ t
  let F (z : ℝ) := (f z).re
  have hF (z : ℝ) (hz : z∈uIcc (W t) (V t)) :
      DifferentiableAt ℝ F z ∧ deriv F z=(deriv f z).re := own_interval_real_derivative h ht hr (hclear z hz)
  have hF' (z : ℝ) (hz : z∈uIcc (W t) (V t)) :
      DifferentiableAt ℝ (deriv F) z ∧ |deriv (deriv F) z|≤384/r := by
    have hd := (h.ownExt_props ht (hclear z hz)).1
    have hd' := (hd.deriv isOpen_ball).differentiableAt (ball_mem_nhds z (by positivity : 0<r/2))
    have he : deriv F=ᶠ[𝓝 z] (fun v : ℝ=>(deriv f v).re) := by
      have hc : ContinuousAt (fun x : ℝ=>(x:ℂ)) z := Complex.continuous_ofReal.continuousAt
      filter_upwards [hc.eventually (ball_mem_nhds (z:ℂ) (by positivity : 0<r/2))] with v hv
      exact (hd.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt.real_of_complex.deriv
    have hda := hd'.hasDerivAt.real_of_complex.congr_of_eventuallyEq he
    exact ⟨hda.differentiableAt,by
      rw [hda.deriv]
      exact (Complex.abs_re_le_norm _).trans (h.norm_deriv2_ownExt_le ht (hclear z hz) (mem_ball_self (by positivity)))⟩
  rcases eq_or_ne (W t) (V t) with he|hne
  · rw [←he]
    have hd := (h.ownExt_props ht (hclear _ left_mem_uIcc)).1
    have hc := hd.differentiableAt (ball_mem_nhds _ (by positivity : 0<r/2))
    have hq : DifferentiableAt ℂ (dslope f (W t)) (W t) :=
      ((Complex.differentiableOn_dslope (ball_mem_nhds _ (by positivity : 0<r/2))).2 hd).differentiableAt
        (ball_mem_nhds _ (by positivity : 0<r/2))
    rw [←show (fun z : ℝ=>(dslope f (W t) z).re)=dslope F (W t) from
      funext fun z=>(dslope_restrict_re (v:=z) hc).symm,
      dslope_restrict_re hq,dslope_same]
    have hB := h.norm_deriv2_ownExt_le ht (hclear _ left_mem_uIcc) (mem_ball_self (by positivity))
    have hEq := deriv_deriv_eq_two_mul isOpen_ball (mem_ball_self (by positivity)) hd
    have hh := congrArg norm hEq
    rw [norm_mul,Complex.norm_ofNat] at hh
    exact (Complex.abs_re_le_norm _).trans (by linarith [norm_nonneg (deriv (dslope f (W t)) (W t))])
  · have hExists : ∃ z∈uIoo (W t) (V t),deriv F z=dslope F (W t) (V t) := by
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope' F hlt
          (fun z hz=>(hF z (by rwa [uIcc_of_le hlt.le])).1.continuousAt.continuousWithinAt)
          (fun z hz=>(hF z (by rw [uIcc_of_le hlt.le];exact Ioo_subset_Icc_self hz)).1.differentiableWithinAt)
        refine ⟨z,by rwa [uIoo_of_le hlt.le],?_⟩
        rwa [dslope_of_ne _ hne.symm]
      · obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope' F hgt
          (fun z hz=>(hF z (by rwa [uIcc_of_ge hgt.le])).1.continuousAt.continuousWithinAt)
          (fun z hz=>(hF z (by rw [uIcc_of_ge hgt.le];exact Ioo_subset_Icc_self hz)).1.differentiableWithinAt)
        refine ⟨z,by rwa [uIoo_of_ge hgt.le],?_⟩
        rwa [dslope_of_ne _ hne.symm,slope_comm]
    obtain ⟨z,hz,he⟩ := hExists
    have hmv := (convex_uIcc (W t) (V t)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw=>(hF' w hw).1) (fun w hw=>by rw [Real.norm_eq_abs];exact (hF' w hw).2)
      (uIoo_subset_uIcc_self hz) left_mem_uIcc
    rw [dslope_of_ne _ hne.symm,slope_def_field,dslope_same,←he,abs_div]
    apply (div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hne.symm))).2
    have hz' := uIoo_subset_uIcc_self hz
    have hdist : |W t-z|≤|V t-W t| := by
      rcases le_total (W t) (V t) with hle|hle
      · rw [uIcc_of_le hle] at hz'
        rw [abs_of_nonpos (sub_nonpos.2 hz'.1),abs_of_nonneg (sub_nonneg.2 hle)]
        linarith [hz'.2]
      · rw [uIcc_of_ge hle] at hz'
        rw [abs_of_nonneg (sub_nonneg.2 hz'.2),abs_of_nonpos (sub_nonpos.2 hle)]
        linarith [hz'.1]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hdist (by positivity))

end IGBlueprint.Lib.N3_2
