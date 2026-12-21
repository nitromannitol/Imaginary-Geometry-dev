import IGBlueprint.Lib.N28_2PastPairCalibration
import IGBlueprint.Lib.N4_2Reflect
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The relative logarithmic chart is the identity plus a bounded
holomorphic correction on each stopped path. Its correction has
small derivative in the remote left half-plane. Consequently all
past-to-cut divided differences, including the diagonal, eventually
lie in the right half-plane. -/
theorem positive_past_chart_dd {f K : ℂ→ℂ} {a : ℝ→ℂ}
    (hf : ∀ z,f z=z+K z)
    (ha0 : Tendsto (Complex.re∘a) atBot atBot)
    {c : ℝ} (hKd : ∀ z, z.re<c → DifferentiableAt ℂ K z)
    (hSmall : ∀ z,z.re<c → ‖deriv K z‖≤1/2)
    {t : ℝ} (hac : ContinuousOn a (Iic t)) (hai : InjOn a (Iic t))
    {M : ℝ} (hM : 0<M) (hBound : ∀ u≤t,‖K (a u)‖≤M) :
    ∃ m≤t,∀ u≤m,∀ v,u≤v → v≤t → 0<(N4_2.dd f (a u) (a v)).re := by
  obtain ⟨s₀,hs₀⟩ := eventually_atBot.1 (ha0.eventually (eventually_lt_atBot c))
  let s := min s₀ t
  have hs : s≤t := min_le_right _ _
  have hPast (u : ℝ) (hu : u≤s) : (a u).re<c := hs₀ u (hu.trans (min_le_left _ _))
  obtain ⟨v₀,hv₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hs)
    (Complex.continuous_re.comp_continuousOn (hac.mono (fun _ h=>h.2)))
  obtain ⟨m₀,hm₀⟩ := eventually_atBot.1
    (ha0.eventually (eventually_lt_atBot ((a v₀).re-4*M)))
  let m := min m₀ s
  refine ⟨m,(min_le_right _ _).trans hs,fun u hu v huv hvt=>?_⟩
  have huS : u≤s := hu.trans (min_le_right _ _)
  have huT : u≤t := huS.trans hs
  have huC := hPast u huS
  by_cases hEq : u=v
  · subst v
    unfold N4_2.dd
    rw [if_pos rfl]
    have hF : HasDerivAt f (1+deriv K (a u)) (a u) := by
      convert (hasDerivAt_id (a u)).add (hKd (a u) huC).hasDerivAt using 1
      exact funext hf
    rw [hF.deriv,Complex.add_re,Complex.one_re]
    linarith [Complex.abs_re_le_norm (deriv K (a u)),hSmall (a u) huC,
      neg_abs_le (deriv K (a u)).re]
  have hNe : a u≠a v := hai.ne huT hvt hEq
  have hd : a u-a v≠0 := sub_ne_zero.2 hNe
  have hslope : ‖(K (a u)-K (a v))/(a u-a v)‖≤1/2 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.2 hd)]
    by_cases hvS : v≤s
    · have hConv : Convex ℝ {z : ℂ|z.re<c} :=
        convex_halfSpace_lt Complex.reLm.isLinear c
      have h := hConv.norm_image_sub_le_of_norm_deriv_le hKd hSmall
        huC (hPast v hvS)
      simpa [norm_sub_rev] using h
    · have hv : v∈Icc s t := ⟨(lt_of_not_ge hvS).le,hvt⟩
      have hDen : 4*M<‖a u-a v‖ := by
        have hre : (a u).re<(a v₀).re-4*M := hm₀ u (hu.trans (min_le_left _ _))
        have hB := hmin hv
        have hD := Complex.abs_re_le_norm (a u-a v)
        rw [Complex.sub_re] at hD
        linarith [neg_abs_le ((a u).re-(a v).re)]
      have hNum : ‖K (a u)-K (a v)‖≤2*M :=
        (norm_sub_le _ _).trans (by linarith [hBound u huT,hBound v hvt])
      linarith
  unfold N4_2.dd
  rw [if_neg hNe,hf,hf]
  have he : (a u+K (a u)-(a v+K (a v)))/(a u-a v)=
      1+(K (a u)-K (a v))/(a u-a v) := by field_simp [hd];ring
  rw [he,Complex.add_re,Complex.one_re]
  linarith [Complex.abs_re_le_norm ((K (a u)-K (a v))/(a u-a v)),
    neg_abs_le (((K (a u)-K (a v))/(a u-a v)).re)]

end IGBlueprint.Lib.N28_2
