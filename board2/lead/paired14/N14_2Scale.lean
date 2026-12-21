import IGBlueprint.Lib.N14_2Excursion

/-! Excursions scale with the slit. We need only the forward direction,
so monotonicity of the clock suffices even for a curve with returns. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N4_3Rep

theorem scale_outside {r a : ℝ} (ha : 0 < a) {z : Sph}
    (hz : z ∉ pt '' Metric.ball (0 : ℂ) r) :
    dilation a z ∉ pt '' Metric.ball (0 : ℂ) (a*r) := by
  rintro ⟨w,hw,he⟩
  by_cases hp : z = pole
  · rw [hp] at he
    exact OnePoint.coe_ne_infty w he
  obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have hw' : w = (a : ℂ)*x := OnePoint.coe_injective he
  rw [hw',Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha] at hw
  exact hz ⟨x,by simpa using (lt_of_mul_lt_mul_left hw ha.le),rfl⟩

theorem scale_excursion {a r : ℝ} (ha : 0 < a) {c : Curve}
    (h₀ : c.start = pt 0) (h₁ : c.finish = pole)
    (he : (excursions r c.rep).Nonempty) : (excursions (a*r) (dilate ha c).rep).Nonempty := by
  let hf := (N17_2Rev.continuous_dilation ha).continuousOn (s := (univ : Set Sph))
  let p := N17_2Chart.comp (dilation a) c.rep hf (fun t => mem_univ _)
  have hp (t : unitInterval) : p t = dilation a (c.rep t) := rfl
  have hm : dilate ha c = Curve.ofRaw p :=
    N17_2Chart.map_eq isCompact_univ (subset_univ c.trace) hf
  have hL : 0 < Curve.clock p 1 := by
    apply clock_of_distinct
    rw [hp,hp,N7_1C.rep_zero,N7_1C.rep_one,← Curve.start,← Curve.finish,h₀,h₁]
    exact (N61_1.dilation_injective ha.ne').ne (OnePoint.coe_ne_infty _)
  obtain ⟨⟨s,t⟩,hst,hs,ht⟩ := he
  rw [hm]
  refine ⟨(Phi p s,Phi p t),Phi_mono p hst,?_,?_⟩
  · change (Curve.ofRaw p).rep (Phi p s) ∉ _
    rw [N1_1.rep_ofRaw_Phi hL,hp]
    exact scale_outside ha hs
  · change c.rep t = pt 0 at ht
    change (Curve.ofRaw p).rep (Phi p t) = pt 0
    rw [N1_1.rep_ofRaw_Phi hL,hp,ht]
    change pt ((a : ℂ)*0) = pt 0
    rw [mul_zero]

theorem return_excursion {c : Curve} (h₀ : c.start = pt 0) (h₁ : c.finish = pole)
    (h : pt 0 ∈ c.openTrace) : ∃ n : ℕ, (excursions (1 / (n+1 : ℝ)) c.rep).Nonempty := by
  obtain ⟨u,hu,he⟩ := h
  let t : unitInterval := ⟨u,hu.1.le,hu.2.le⟩
  have ht : c.rep t = pt 0 := (N1_2.run_eq_rep _ t).symm.trans he
  have hL := N1_1.Lc_pos_of_ne (c := c) (by rw [h₀,h₁];exact OnePoint.coe_ne_infty _)
  obtain ⟨s,_,hs,hne⟩ := N1_1.rep_ne_on_interval c hL (show 0 < t from hu.1)
  rw [N7_1C.rep_zero,← Curve.start,h₀] at hne
  by_cases hp : c.rep s = pole
  · refine ⟨0,(s,t),hs,?_,ht⟩
    rintro ⟨w,_,hw⟩
    exact OnePoint.coe_ne_infty w (hw.trans hp)
  obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have hx0 : x ≠ 0 := fun e => hne (hx.symm.trans (congrArg pt e))
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx0)
  refine ⟨n,(s,t),hs,?_,ht⟩
  rintro ⟨z,hz,he⟩
  have he' : z = x := OnePoint.coe_injective (he.trans hx.symm)
  rw [he',Metric.mem_ball,dist_zero_right] at hz
  exact hn.not_ge hz.le

end IGBlueprint.Lib.N14_2
