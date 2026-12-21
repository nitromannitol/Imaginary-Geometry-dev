import IGBlueprint.Lib.N4_1ActualAdaptedReads

/-! The moving chart is a canonical function of the stopped original
driver. The passive target and the moved outer obstacle are read by
their exact forward maps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

def canonicalChart (a : ℝ) (K : Set ℂ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℂ → ℂ :=
  reflectMapOut (mapOut (passiveObstaclePoint a (fun s (_ : Unit) => w s) t () '' K)) ∘
    mobC a w (passiveRead a w) t

theorem canonicalChart_eq {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {a : ℝ} {vk : ℝ≥0 → ℝ} {t S : ℝ≥0} (htS : t<S)
    (hP : PullData w vk a (S:ℝ≥0∞)) {V : ℝ → ℝ}
    (hVeq : ∀ r∈Icc 0 (clk (rate a w vk) t), V r=newDrv a w vk r.toNNReal)
    (hhull : fwdHull V (clk (rate a w vk) t)=Sec7.targetChange a '' fwdHull (fun r : ℝ => w r.toNNReal) t)
    {K : Set ℂ} (hK : IsHPHull K)
    (hd : Disjoint (closure K) (closure (fwdHull V (clk (rate a w vk) t)))) :
    canonicalChart a K w t=
      reflectMapOut (mapOut (obstacle V K (clk (rate a w vk) t))) ∘ mobC a w vk t := by
  have hcoeff := passiveRead_coefficients_eq hP hw (ENNReal.coe_lt_coe.2 htS)
  have he : EqOn (passiveObstaclePoint a (fun s (_ : Unit) => w s) t ())
      (gmap V (clk (rate a w vk) t)) K :=
    passive_obstacle_point_eq hw htS hP hVeq hhull hK (hd.mono subset_closure subset_closure)
  unfold canonicalChart
  rw [he.image_eq,hcoeff.2.2.2]
  rfl

theorem adapted_canonicalChart_reads {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G)
    {a : ℝ} (ha : 0<a) {K : Set ℂ} (hK : IsHPHull K)
    {vk : Ω → ℝ≥0 → ℝ} {V : Ω → ℝ → ℝ} {S : Ω → ℝ≥0}
    (hTS : ∀ ω∈G, t<S ω)
    (hP : ∀ ω∈G, PullData (W · ω) (vk ω) a (S ω:ℝ≥0∞))
    (hVc : ∀ ω∈G, Continuous (V ω)) (hV0 : ∀ ω∈G, V ω 0=0)
    (hVeq : ∀ ω∈G, ∀ r∈Icc 0 (clk (rate a (W · ω) (vk ω)) t),
      V ω r=newDrv a (W · ω) (vk ω) r.toNNReal)
    (hhull : ∀ ω∈G, fwdHull (V ω) (clk (rate a (W · ω) (vk ω)) t)=
      Sec7.targetChange a '' fwdHull (fun r : ℝ => W r.toNNReal ω) t)
    (hd : ∀ ω∈G, Disjoint (closure K) (closure (fwdHull (V ω) (clk (rate a (W · ω) (vk ω)) t))))
    {q : Ω → ℝ} (hq : Measurable[𝓕 t] (G.indicator fun ω => (q ω:ℂ)))
    (hqne : ∀ ω∈G, q ω≠vk ω t)
    (hclear : ∀ ω∈G, ∃ δ>0, Disjoint
      (ball (mobC a (W · ω) (vk ω) t (q ω:ℂ)) δ)
      (obstacle (V ω) K (clk (rate a (W · ω) (vk ω)) t))) :
    let F := fun ω => canonicalChart a K (W · ω) t
    Measurable[𝓕 t] (G.indicator fun ω => F ω (q ω:ℂ)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => deriv (F ω) (q ω:ℂ)) ∧
    Measurable[𝓕 t] (G.indicator fun ω => deriv (deriv (F ω)) (q ω:ℂ)) := by
  intro F
  obtain ⟨h0,h1,h2⟩ := actual_adapted_chart_reads hW hWc hG ha hK hTS hP hVc hV0 hVeq hhull hd hq hqne hclear
  have he (ω : Ω) (hω : ω∈G) := canonicalChart_eq (hWc ω) (hTS ω hω) (hP ω hω) (hVeq ω hω) (hhull ω hω) hK (hd ω hω)
  have htrans (D : (ℂ → ℂ) → ℂ → ℂ)
      (hm : Measurable[𝓕 t] (G.indicator fun ω =>
        D (reflectMapOut (mapOut (obstacle (V ω) K (clk (rate a (W · ω) (vk ω)) t))) ∘
          mobC a (W · ω) (vk ω) t) (q ω:ℂ))) :
      Measurable[𝓕 t] (G.indicator fun ω => D (F ω) (q ω:ℂ)) := by
    convert hm using 1
    funext ω
    by_cases hω : ω∈G
    · rw [indicator_of_mem hω,indicator_of_mem hω,show F ω= _ from he ω hω]
    · simp [hω]
  exact ⟨htrans id h0,htrans deriv h1,htrans (deriv ∘ deriv) h2⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.canonicalChart_eq
#print axioms IGBlueprint.Lib.N4_1.adapted_canonicalChart_reads
