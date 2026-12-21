import IGBlueprint.Lib.N4_1AdaptedChartReads
import IGBlueprint.Lib.N4_1AdaptedObstacle
import IGBlueprint.Lib.N4_1PassiveObstacleRead

/-! Actual passive retargeting and obstacle removal have adapted
real chart observations without a measurable choice of retargeted
Loewner drivers or clocks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem actual_adapted_chart_reads {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G)
    {a : ℝ} (ha : 0 < a) {K : Set ℂ} (hK : IsHPHull K)
    {vk : Ω → ℝ≥0 → ℝ} {V : Ω → ℝ → ℝ} {S : Ω → ℝ≥0}
    (hTS : ∀ ω ∈ G, t < S ω)
    (hP : ∀ ω ∈ G, PullData (W · ω) (vk ω) a (S ω : ℝ≥0∞))
    (hVc : ∀ ω ∈ G, Continuous (V ω)) (hV0 : ∀ ω ∈ G, V ω 0 = 0)
    (hVeq : ∀ ω ∈ G, ∀ r ∈ Icc 0 (clk (rate a (W · ω) (vk ω)) t), V ω r = newDrv a (W · ω) (vk ω) r.toNNReal)
    (hhull : ∀ ω ∈ G, fwdHull (V ω) (clk (rate a (W · ω) (vk ω)) t) =
      Sec7.targetChange a '' fwdHull (fun r : ℝ => W r.toNNReal ω) t)
    (hd : ∀ ω ∈ G, Disjoint (closure K) (closure (fwdHull (V ω) (clk (rate a (W · ω) (vk ω)) t))))
    {q : Ω → ℝ} (hq : Measurable[𝓕 t] (G.indicator fun ω => (q ω : ℂ)))
    (hqne : ∀ ω ∈ G, q ω ≠ vk ω t)
    (hclear : ∀ ω ∈ G, ∃ δ > 0, Disjoint
      (ball (mobC a (W · ω) (vk ω) t (q ω : ℂ)) δ)
      (obstacle (V ω) K (clk (rate a (W · ω) (vk ω)) t))) :
    let F := fun ω => reflectMapOut (mapOut (obstacle (V ω) K (clk (rate a (W · ω) (vk ω)) t))) ∘
      mobC a (W · ω) (vk ω) t
    Measurable[𝓕 t] (G.indicator fun ω => F ω (q ω : ℂ)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => deriv (F ω) (q ω : ℂ)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => deriv (deriv (F ω)) (q ω : ℂ)) := by
  intro F
  let C := fun ω => clk (rate a (W · ω) (vk ω)) t
  let E := fun ω => passiveObstaclePoint a W t ω '' K
  let M := fun ω => mobC a (W · ω) (passiveRead a (W · ω)) t
  have hcoeff (ω : Ω) (hω : ω ∈ G) :=
    passiveRead_coefficients_eq (hP ω hω) (hWc ω) (ENNReal.coe_lt_coe.2 (hTS ω hω))
  have hsep : ∀ ω ∈ G, IsSep (W · ω) (passiveRead a (W · ω)) t := fun ω hω =>
    ((pullData_passiveRead (hP ω hω) (hWc ω)).sep.isSep_of_lt (ENNReal.coe_lt_coe.2 (hTS ω hω)))
  have heq (ω : Ω) (hω : ω ∈ G) : EqOn (passiveObstaclePoint a W t ω) (gmap (V ω) (C ω)) K :=
    passive_obstacle_point_eq (hWc ω) (hTS ω hω) (hP ω hω) (hVeq ω hω) (hhull ω hω) hK
      ((hd ω hω).mono subset_closure subset_closure)
  have hEeq (ω : Ω) (hω : ω ∈ G) : E ω = obstacle (V ω) K (C ω) := (heq ω hω).image_eq
  have hCpos (ω : Ω) (hω : ω ∈ G) : 0 ≤ C ω :=
    ((hP ω hω).sep.isSep_of_lt (ENNReal.coe_lt_coe.2 (hTS ω hω))).isRate ha |>.clk_nonneg
      ⟨t.coe_nonneg,le_rfl⟩
  obtain ⟨hE,hdom,hder⟩ := adapted_obstacle_mapOut hW hWc hG ha hsep hK
    (fun ω hω => ⟨V ω,C ω,hVc ω hω,hV0 ω hω,hCpos ω hω,hd ω hω,heq ω hω⟩)
  have hqne' : ∀ ω ∈ G, q ω ≠ passiveRead a (W · ω) t := by
    intro ω hω
    rw [passiveRead_eq_of_pullData (hP ω hω) (hWc ω) (ENNReal.coe_lt_coe.2 (hTS ω hω))]
    exact hqne ω hω
  have hclear' : ∀ ω ∈ G, ∃ δ > 0, Disjoint (ball (M ω (q ω : ℂ)) δ) (E ω) := by
    intro ω hω
    rw [show M ω = mobC a (W · ω) (vk ω) t from (hcoeff ω hω).2.2.2,hEeq ω hω]
    exact hclear ω hω
  obtain ⟨h0,h1,h2⟩ := adapted_composite_reads hW hWc hG a hsep hE hdom hder hq hqne' hclear'
  let F' := fun ω => reflectMapOut (mapOut (E ω)) ∘ M ω
  have hFeq : ∀ ω ∈ G, F ω = F' ω := by
    intro ω hω
    change reflectMapOut (mapOut (obstacle (V ω) K (C ω))) ∘ mobC a (W · ω) (vk ω) t =
      reflectMapOut (mapOut (E ω)) ∘ M ω
    rw [hEeq ω hω,show M ω = mobC a (W · ω) (vk ω) t from (hcoeff ω hω).2.2.2]
  have htransfer (D : (ℂ → ℂ) → ℂ → ℂ) (hm : Measurable[𝓕 t] (G.indicator fun ω => D (F' ω) (q ω : ℂ))) :
      Measurable[𝓕 t] (G.indicator fun ω => D (F ω) (q ω : ℂ)) := by
    convert hm using 1
    funext ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω,indicator_of_mem hω,hFeq ω hω]
    · rw [indicator_of_notMem hω,indicator_of_notMem hω]
  exact ⟨htransfer id h0,htransfer deriv h1,htransfer (deriv ∘ deriv) h2⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_adapted_chart_reads
