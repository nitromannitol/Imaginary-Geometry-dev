import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N29_1LineArg
import IGBlueprint.Lib.N4_5X

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2

/-- A derivative lift on a corridor has a common literal real limit at
all sufficiently close points in a regular reflected end collar. -/
theorem local_corridor_boundary_turn {U : Set ℂ} {F G : ℂ→ℂ} {a : ℂ→ℝ}
    (hL : Lift U F a) {x r : ℝ} (hr : 0<r)
    (hU : ball (x:ℂ) r∩H⊆U)
    (hd : DifferentiableOn ℂ G (ball (x:ℂ) r))
    (he : EqOn G F (ball (x:ℂ) r∩H))
    (hreal : ∀ z∈ball (x:ℂ) r,z.im=0 → (G z).im=0)
    (hm : MapsTo G (ball (x:ℂ) r∩H) H) (hi : InjOn G (ball (x:ℂ) r∩H)) :
    ∃ δ>0,∃ c : ℝ,∀ y : ℝ,(y:ℂ)∈ball (x:ℂ) δ → Tendsto a (𝓝[H] (y:ℂ)) (𝓝 c) := by
  obtain ⟨d,hd0,hder⟩ := N4_6PositiveReal.reflected_deriv_positive hr hd hreal hm hi
  have hdc := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  have hdpos : 0<(deriv G x).re := by rw [hder,ofReal_re]; exact hd0
  have hev := (continuous_re.continuousAt.comp ((hdc _ (mem_ball_self hr)).continuousAt (ball_mem_nhds _ hr))).tendsto.eventually (Ioi_mem_nhds hdpos)
  obtain ⟨ρ,hρ,hρd⟩ := Metric.eventually_nhds_iff.1 hev
  let δ := min r ρ/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδr : δ<r := by dsimp [δ]; linarith [min_le_left r ρ]
  have hδρ : δ<ρ := by dsimp [δ]; linarith [min_le_right r ρ]
  let D := ball (x:ℂ) δ∩H
  have hDo : IsOpen D := isOpen_ball.inter QuantumZipper.isOpen_H
  have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
  have hsub : D⊆ball (x:ℂ) r∩H := inter_subset_inter_left _ (ball_subset_ball hδr.le)
  have hargpos (z : ℂ) (hz : z∈ball (x:ℂ) δ) : 0<(deriv G z).re := hρd (ball_subset_ball hδρ.le hz)
  have hderEq : EqOn (deriv G) (deriv F) D := (he.mono hsub).deriv hDo
  let b := Complex.arg ∘ deriv G
  have hbc : ContinuousOn b D := continuousOn_arg.comp (hdc.mono (inter_subset_left.trans (ball_subset_ball hδr.le)))
    (fun z hz => Or.inl (hargpos z hz.1))
  have hb (z : ℂ) (hz : z∈D) : ArgOf (b z) (deriv F z) := by
    rw [←hderEq hz]
    exact N4_2.argOf_arg (fun he => (hargpos z hz.1).ne' (by simp [he]))
  let z₀ : ℂ := (x:ℂ)+(δ/2:ℝ)*I
  have hz₀ : z₀∈D := by
    refine ⟨?_,?_⟩
    · rw [mem_ball,dist_eq_norm,show z₀-(x:ℂ)=(δ/2:ℝ)*I by dsimp [z₀]; ring,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
    · change 0<z₀.im
      simp [z₀,show 0<δ/2 by positivity]
  let c := a z₀-b z₀
  have hconst (z : ℂ) (hz : z∈D) : a z-b z=c := N29_1.arg_lifts_sub_const hDc
    (hL.1.mono (hsub.trans hU)) hbc (fun z hz => ⟨hL.2 z (hU (hsub hz)),hb z hz⟩) hz hz₀
  refine ⟨δ,hδ,c,?_⟩
  intro y hy
  have hyr := ball_subset_ball hδr.le hy
  have hdim : (deriv G y).im=0 := by
    apply N4_5.im_deriv_eq_zero ((hd.differentiableAt (isOpen_ball.mem_nhds hyr)).hasDerivAt)
    filter_upwards [continuous_ofReal.tendsto y |>.eventually (isOpen_ball.mem_nhds hyr)] with t ht
    exact hreal _ ht (by simp)
  have hb0 : b y=0 := by
    have he : deriv G y=((deriv G y).re:ℂ) := by apply Complex.ext <;> simp [hdim]
    dsimp [b]
    rw [he]
    exact Complex.arg_ofReal_of_nonneg (hargpos _ hy).le
  have hlim : Tendsto b (𝓝[H] (y:ℂ)) (𝓝 0) := by
    rw [←hb0]
    exact ((continuousAt_arg (Or.inl (hargpos _ hy))).comp ((hdc _ hyr).continuousAt (isOpen_ball.mem_nhds hyr))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim' := hlim.add (tendsto_const_nhds (x:=c))
  rw [zero_add] at hlim'
  apply hlim'.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy),self_mem_nhdsWithin] with z hzB hzH
  have he := hconst z ⟨hzB,hzH⟩
  linarith

end IGBlueprint.Lib.N59_2
