import IGBlueprint.Lib.N20_1R

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # Node 20.1: the ray trace tends to infinity, given the disk statement

`ray_of_disk`: if the one-force radial tip tends to the center almost surely for the drift
`-μ` from every start gap, then under the stationary entrance law the ray trace tends to
infinity. The restart at cut `0` (`PlaneRestart`) gives the inward path the radial law of the
reciprocal start. That start has the driver law of a one-force start (`N20_1R.REC`). The event
"the tip tends to `0`" is read through the measurable tip `tipM` of the driver alone.
-/

namespace IGBlueprint.Lib.N20_1P

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_1Z

/-- The tip read from the driver tends to `0` along the grid. -/
def EvAll : Set Angle :=
  {g | ∀ k : ℕ, ∃ N : ℕ, ∀ j, N ≤ j → ∀ a c : ℕ,
    ‖N20_1T.tipM (grid j a c) g‖ ≤ 1 / ((k : ℝ) + 1)}

theorem measurableSet_EvAll : MeasurableSet EvAll := by
  have : EvAll = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j), ⋂ a : ℕ, ⋂ c : ℕ,
      {g : Angle | ‖N20_1T.tipM (grid j a c) g‖ ≤ 1 / ((k : ℝ) + 1)} := by
    ext g; simp [EvAll]
  rw [this]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun a => MeasurableSet.iInter fun c => ?_
  exact measurableSet_le (N20_1T.measurable_tipM _).norm measurable_const

theorem grid_ge (j a c : ℕ) : (j : ℝ≥0) ≤ grid j a c := by
  unfold grid; exact le_self_add

/-- A good path whose tip tends to `0` has its driver in `EvAll`. -/
theorem mem_EvAll {r : Radial} (hc : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤)
    (h : Tendsto r.tip atTop (𝓝 0)) : r.W ∈ EvAll := by
  intro k
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨T, hT⟩ := (atTop_basis.tendsto_iff Metric.nhds_basis_closedBall).1 h _ hk
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  refine ⟨N, fun j hj a c => ?_⟩
  rw [N20_1T.tipM_eq hc (hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top))]
  have hle : T ≤ grid j a c := by
    have : (T : ℝ) ≤ (grid j a c : ℝ) := by
      calc (T : ℝ) ≤ N := hN
        _ ≤ j := by exact_mod_cast hj
        _ ≤ grid j a c := by exact_mod_cast grid_ge j a c
    exact_mod_cast this
  have := hT.2 _ hle
  rwa [Metric.mem_closedBall, dist_zero_right] at this

/-- A good path with driver in `EvAll` has its tip tending to `0`. -/
theorem tendsto_of_mem_EvAll {r : Radial} (hc : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤)
    (h : r.W ∈ EvAll) : Tendsto r.tip atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := norm_tip_le_of_mem_Ev hc hv hl (h k)
  refine ⟨N, fun t ht => ?_⟩
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hN t ht) hk

/-- The disk statement makes the driver of a reciprocal start fall in `EvAll` almost surely. -/
theorem recip_null {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hdisk : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) →
      ∀ᵐ r ∂OneRadial q ρ (-μ) w x, Tendsto r.tip atTop (𝓝 0))
    {w v : ℝ} (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    radial q (-μ) (CircleWord.reciprocal w v ρ) ((fun r : Radial => r.W) ⁻¹' EvAllᶜ) = 0 := by
  have hm := N20_1R.measurable_W
  have hS := measurableSet_EvAll.compl
  calc radial q (-μ) (CircleWord.reciprocal w v ρ) ((fun r : Radial => r.W) ⁻¹' EvAllᶜ)
      = ((radial q (-μ) (CircleWord.reciprocal w v ρ)).map fun r : Radial => r.W) EvAllᶜ :=
        (Measure.map_apply hm hS).symm
    _ = ((OneRadial q ρ (-μ) w (v + 2 * π - w)).map fun r : Radial => r.W) EvAllᶜ := by
        rw [N20_1R.REC q ρ (-μ) w v hρ hx]
    _ = OneRadial q ρ (-μ) w (v + 2 * π - w) ((fun r : Radial => r.W) ⁻¹' EvAllᶜ) :=
        Measure.map_apply hm hS
    _ = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hdisk w _ hx, N20_1G.good hq hρ hx] with r hr hg
        exact fun h => h (mem_EvAll hg.2.2.1 hg.2.1 hg.1 hr)

/-- On a generated ray the inward path at cut `0` is a good radial path. -/
theorem inward_good {a : PlaneRay} (hg : a.generated) :
    Continuous (a.inward 0).W ∧ (a.inward 0).valid ∧ (a.inward 0).life = ⊤ := by
  have hU : Continuous a.U := continuous_iff_continuousAt.2 fun s =>
    ((hg (s + 1)).2.1 s (by simp)).continuousAt (Iic_mem_nhds (by linarith))
  have hW : Continuous (a.inward 0).W := by
    show Continuous fun t : ℝ≥0 => a.w 0 - (a.U (0 + t) - a.U 0)
    fun_prop
  refine ⟨hW, ⟨?_, fun t _ => ?_⟩, rfl⟩
  · have hu : {t : ℝ≥0 | (t : ℝ≥0∞) < (a.inward 0).life} = univ := by
      ext t; simp [PlaneRay.inward]
    rw [hu, continuousOn_univ, continuous_iff_continuousAt]
    intro t
    obtain ⟨-, -, -, hs⟩ := hg ((t : ℝ) + 1)
    have hc := (hs 0 (by positivity)).2.2.1
    refine hc.continuousAt ?_
    have : {u : ℝ≥0 | (0 : ℝ) + u ≤ (t : ℝ) + 1} = Iic (t + 1) := by
      ext u; simp only [zero_add, mem_ofPred_eq, mem_Iic]; exact_mod_cast Iff.rfl
    rw [this]
    exact Iic_mem_nhds (lt_add_one t)
  · obtain ⟨-, -, -, hs⟩ := hg (t : ℝ)
    exact ((hs 0 t.coe_nonneg).2.2.2 t (by simp)).1

/-- **The ray trace tends to infinity**, given the disk statement for the drift `-μ`. -/
theorem ray_of_disk {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {P : Measure PlaneRay}
    (hP : PlaneLaw q ρ μ P)
    (hdisk : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) →
      ∀ᵐ r ∂OneRadial q ρ (-μ) w x, Tendsto r.tip atTop (𝓝 0)) :
    ∀ᵐ a ∂P, Tendsto (pt ∘ a.η) atTop (𝓝 pole) := by
  obtain ⟨-, hgen, hall⟩ := hP
  obtain ⟨-, -, hR⟩ := hall 0
  obtain ⟨-, -, -, -, hK⟩ := hR
  set B : Set Radial := (fun r : Radial => r.W) ⁻¹' EvAllᶜ with hB
  have hBm : MeasurableSet B := N20_1R.measurable_W measurableSet_EvAll.compl
  have h1 := hK univ B MeasurableSet.univ hBm
  have hnull : P {a | a.inward 0 ∈ B} = 0 := by
    have e : {a : PlaneRay | a.inward 0 ∈ B} = {ω | ω.record ρ 0 ∈ univ ∧ ω.inward 0 ∈ B} := by
      ext a; simp
    rw [e]
    refine h1.trans ?_
    rw [preimage_univ, Measure.restrict_univ, lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hgen] with a ha
    obtain ⟨-, -, -, hs⟩ := ha.1 0
    have hX := (hs 0 le_rfl).1
    have hx : a.v 0 + 2 * π - a.w 0 ∈ Icc 0 (2 * π) := by
      unfold PlaneRay.v
      unfold fullTurn at hX
      constructor <;> linarith [hX.1, hX.2]
    exact recip_null hq hρ hdisk hx
  have hae : ∀ᵐ a ∂P, a.inward 0 ∉ B := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hae, hgen] with a ha hg
  obtain ⟨hc, hv, hl⟩ := inward_good hg.1
  have hmem : (a.inward 0).W ∈ EvAll := by
    by_contra h; exact ha h
  exact N20_1.tendsto_pole_of_inward a hg.1 (tendsto_of_mem_EvAll hc hv hl hmem)

end IGBlueprint.Lib.N20_1P
