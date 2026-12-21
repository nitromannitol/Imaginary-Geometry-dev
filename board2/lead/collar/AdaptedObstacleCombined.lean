import IGBlueprint.Lib.N4_1PassiveCoeffMeas
import IGBlueprint.Lib.N4_1ImageMapOutMeas
import InteractingSLE.Foundations.Loewner.ConformalImageFullClearance


/-! The passive rechart, and the images of fixed points of the remote
hull under that rechart, are observations in the original filtration. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory ProbabilityTheory
open scoped NNReal
open InteractingSLE QuantumZipper Zhan.Retarget ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem adapted_passive_mobC_eval {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G) (a : ℝ)
    (hsep : ∀ ω ∈ G, IsSep (W · ω) (passiveRead a (W · ω)) t)
    {q : Ω → ℂ} (hq : Measurable[𝓕 t] (G.indicator q)) :
    Measurable[𝓕 t] (G.indicator fun ω => mobC a (W · ω) (passiveRead a (W · ω)) t (q ω)) := by
  classical
  let V := fun s ω => passiveRead a (W · ω) s
  have hV := passiveRead_adapted hW hWc a
  letI : MeasurableSpace Ω := 𝓕 t
  have hWm : ∀ s ≤ t, Measurable (G.indicator (W s)) := fun s hs => ((hW s).mono (𝓕.mono hs) le_rfl).indicator hG
  have hVm : ∀ s ≤ t, Measurable (G.indicator (V s)) := fun s hs => ((hV s).mono (𝓕.mono hs) le_rfl).indicator hG
  obtain ⟨hα,hβ⟩ := measurable_passive_coefficients hG hWm hVm hsep a
  let α := G.indicator fun ω => alpha a (W · ω) (V · ω) t
  let β := G.indicator fun ω => beta a (W · ω) (V · ω) t
  let v := G.indicator (V t)
  let z := G.indicator q
  have hm : Measurable (fun ω => (β ω : ℂ) + (α ω : ℂ) / ((v ω : ℂ) - z ω)) :=
    (measurable_ofReal.comp (hβ t le_rfl)).add ((measurable_ofReal.comp (hα t le_rfl)).div
      ((measurable_ofReal.comp (hVm t le_rfl)).sub hq))
  convert hm.indicator hG using 1
  funext ω
  by_cases hω : ω ∈ G
  · simp only [indicator_of_mem hω,α,β,v,z,V,mobC,Real.toNNReal_coe]
  · simp only [indicator_of_notMem hω]

theorem adapted_passive_obstacle_point {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G) {a : ℝ} (ha : 0 < a)
    (hsep : ∀ ω ∈ G, IsSep (W · ω) (passiveRead a (W · ω)) t) {z : ℂ} (hz : z ∈ H) :
    Measurable[𝓕 t] (G.indicator fun ω => mobC a (W · ω) (passiveRead a (W · ω)) t
      (gmap (fun s : ℝ => W s.toNNReal ω) t (Sec7.targetChangeInv a z))) := by
  apply adapted_passive_mobC_eval hW hWc hG a hsep
  have hz' := Sec7.targetChangeInv_mem_H ha hz
  have hm := ((ZhanGT4.measurable_fwdMap_of_adapted hW hWc t hz').add
    (Complex.measurable_ofReal.comp (hW t))).indicator hG
  convert hm using 1
  funext ω
  by_cases hω : ω ∈ G <;> simp [gmap,hω,Pi.add_apply,Function.comp_apply]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.adapted_passive_mobC_eval
#print axioms IGBlueprint.Lib.N4_1.adapted_passive_obstacle_point


/-! Actual moving obstacle derivatives are original-time observations.
The pointwise retargeted Loewner data need no measurable selection. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory ProbabilityTheory
open scoped NNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

def passiveObstaclePoint {Ω : Type} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (z : ℂ) : ℂ :=
  mobC a (W · ω) (passiveRead a (W · ω)) t (gmap (fun s : ℝ => W s.toNNReal ω) t (Sec7.targetChangeInv a z))

theorem adapted_obstacle_mapOut {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G) {a : ℝ} (ha : 0 < a)
    (hsep : ∀ ω ∈ G, IsSep (W · ω) (passiveRead a (W · ω)) t)
    {K : Set ℂ} (hK : IsHPHull K)
    (hObs : ∀ ω ∈ G, ∃ (V : ℝ → ℝ) (C : ℝ), Continuous V ∧ V 0 = 0 ∧ 0 ≤ C ∧
      Disjoint (closure K) (closure (fwdHull V C)) ∧ EqOn (passiveObstaclePoint a W t ω) (gmap V C) K) :
    let E := fun ω => passiveObstaclePoint a W t ω '' K
    (∀ ω ∈ G, IsHPHull (E ω)) ∧
    (∀ z : ℂ, MeasurableSet[𝓕 t] {ω | ω ∈ G ∧ z ∈ H \ E ω}) ∧
    ∀ (k : ℕ) (z : ℂ), Measurable[𝓕 t] ({ω | ω ∈ G ∧ z ∈ H \ E ω}.indicator fun ω => deriv^[k] (mapOut (E ω)) z) := by
  intro E
  have hE : ∀ ω ∈ G, IsHPHull (E ω) := by
    intro ω hω
    obtain ⟨V,C,hV,hV0,hC,hd,he⟩ := hObs ω hω
    change IsHPHull (passiveObstaclePoint a W t ω '' K)
    rw [he.image_eq]
    exact (ConformalImageFull.gmap_isMapOut hV hV0 hC).isHPHull_image_of_disjoint_closure
      (isHPHull_fwdHull hV hC) hK hd.symm
  have hψm : ∀ z ∈ K, Measurable[𝓕 t] (G.indicator fun ω => passiveObstaclePoint a W t ω z) :=
    fun z hz => adapted_passive_obstacle_point hW hWc hG ha hsep (hK.1 hz)
  have hψc : ∀ ω ∈ G, ContinuousOn (passiveObstaclePoint a W t ω) K := by
    intro ω hω
    obtain ⟨V,C,hV,hV0,hC,hd,he⟩ := hObs ω hω
    refine (((ConformalImageFull.gmap_isMapOut hV hV0 hC).1.1.continuousOn).mono ?_).congr he
    exact fun z hz => ⟨hK.1 hz,fun h => Set.disjoint_left.1 hd (subset_closure hz) (subset_closure h)⟩
  letI : MeasurableSpace Ω := 𝓕 t
  exact ⟨hE,measurable_image_mapOut hG hψm hψc hE⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.adapted_obstacle_mapOut
