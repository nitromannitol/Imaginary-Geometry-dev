import IGBlueprint.Lib.N28_2RelativeLogPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A holomorphic correction at the physical seed has arbitrarily
small derivative after composition with the exponential in a
sufficiently remote left half-plane. -/
theorem remote_chart_derivative {U : Set ℂ} (hU : IsOpen U) {K : ℂ→ℂ}
    (hK : DifferentiableOn ℂ K U) {x : ℂ} (hx : x∈U) (b : ℂ) :
    ∃ c : ℝ,∀ z : ℂ,z.re<c →
      DifferentiableAt ℂ (fun v=>K (Complex.exp v+x)+b) z ∧
      ‖deriv (fun v=>K (Complex.exp v+x)+b) z‖≤1/2 := by
  have hC := (hK.deriv hU).continuousOn.continuousAt (hU.mem_nhds hx)
  let M := ‖deriv K x‖+1
  have hM : 0<M := by dsimp [M];positivity
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.1
    ((hU.mem_nhds hx).inter (hC.norm.eventually (gt_mem_nhds (by dsimp [M];linarith))))
  let δ := min r (1/(2*M))
  have hδ : 0<δ := lt_min hr (by positivity)
  refine ⟨Real.log δ,fun z hz=>?_⟩
  have hExp : Real.exp z.re<δ := by rw [←Real.exp_log hδ];exact Real.exp_lt_exp.2 hz
  have hMem : Complex.exp z+x∈Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right,Complex.norm_exp]
    exact hExp.trans_le (min_le_left _ _)
  have h := hBall hMem
  have hDer := ((hK.differentiableAt (hU.mem_nhds h.1)).hasDerivAt.comp z
    ((Complex.hasDerivAt_exp z).add_const x)).add_const b
  refine ⟨hDer.differentiableAt,?_⟩
  rw [hDer.deriv,norm_mul,Complex.norm_exp]
  have hE : Real.exp z.re≤1/(2*M) := hExp.le.trans (min_le_right _ _)
  have hP : 0≤Real.exp z.re := (Real.exp_pos _).le
  calc
    _ ≤ M*Real.exp z.re := mul_le_mul_of_nonneg_right h.2.le hP
    _ ≤ M*(1/(2*M)) := mul_le_mul_of_nonneg_left hE hM.le
    _ = 1/2 := by field_simp

/-- The actual log-chart correction is bounded on each compact
stopped past, since its seed limit is finite. -/
theorem bounded_chart_correction {U : Set ℂ} (hU : IsOpen U) {K : ℂ→ℂ}
    (hK : ContinuousOn K U) {x : ℂ} (hx : x∈U) (b : ℂ)
    {a : ℝ→ℂ} {t : ℝ} (ha : ContinuousOn a (Iic t))
    (haU : MapsTo (fun u=>Complex.exp (a u)+x) (Iic t) U)
    (ha0 : Tendsto (Complex.re∘a) atBot atBot) :
    ∃ M>0,∀ u≤t,‖K (Complex.exp (a u)+x)+b‖≤M := by
  have hExp : Tendsto (fun u=>Complex.exp (a u)) atBot (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [Complex.norm_exp] using Real.tendsto_exp_atBot.comp ha0
  have hLim := ((hK.continuousAt (hU.mem_nhds hx)).tendsto.comp
    (by simpa only [zero_add] using hExp.add_const x)).add_const b
  obtain ⟨s₀,hs₀⟩ := eventually_atBot.1
    (hLim.norm.eventually (gt_mem_nhds (show ‖K x+b‖<‖K x+b‖+1 by linarith)))
  let s := min s₀ t
  have hs : s≤t := min_le_right _ _
  have hsC : ContinuousOn (fun u=>‖K (Complex.exp (a u)+x)+b‖) (Icc s t) :=
    ((hK.comp ((Complex.continuous_exp.comp_continuousOn ha).add continuousOn_const) haU).add
      continuousOn_const).norm.mono (fun _ hu=>hu.2)
  obtain ⟨v,hv,hvMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hs) hsC
  let M := max (‖K x+b‖+1) (‖K (Complex.exp (a v)+x)+b‖)
  refine ⟨M,(by positivity : 0<‖K x+b‖+1).trans_le (le_max_left _ _),fun u hu=>?_⟩
  by_cases hUS : u≤s
  · exact (hs₀ u (hUS.trans (min_le_left _ _))).le.trans (le_max_left _ _)
  · exact (hvMax (show u∈Icc s t from ⟨(lt_of_not_ge hUS).le,hu⟩)).trans (le_max_right _ _)

end IGBlueprint.Lib.N28_2
