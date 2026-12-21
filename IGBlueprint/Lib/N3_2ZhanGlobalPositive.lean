import IGBlueprint.Lib.N3_2ZhanFiniteSolution
import IGBlueprint.Lib.N3_2ZhanVectorInitial

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open InteractingSLE

/-- The separated positive intermediate evolution exists globally as an
adapted process on the given Brownian space. The increasing compact clips
agree with the finite positive solution on every compact time interval. -/
theorem exists_intermediate_random_positive_evolution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω)) (hB0 : ∀ ω,B 0 ω=0)
    {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {x₀ d₀ : Ω → ℝ} (hxm : Measurable[𝓕 0] x₀) (hdm : Measurable[𝓕 0] d₀)
    (hpos : ∀ᵐ ω ∂P,0<x₀ ω ∧ 0<d₀ ω) :
    ∃ X D : ℝ≥0 → Ω → ℝ,(∀ t,Measurable[𝓕 t] (X t)) ∧ (∀ t,Measurable[𝓕 t] (D t)) ∧
      ∀ᵐ ω ∂P,Continuous (X · ω) ∧ Continuous (D · ω) ∧
        (∀ t,0<X t ω ∧ 0<D t ω) ∧
        (∀ t : ℝ≥0,X t ω=x₀ ω-Real.sqrt k*B t ω+∫ s in (0:ℝ)..t,2/X s.toNNReal ω-intermediateJ k ρ (X s.toNNReal ω) (X s.toNNReal ω+D s.toNNReal ω)) ∧
        (∀ t : ℝ≥0,D t ω=d₀ ω+∫ s in (0:ℝ)..t,-2*D s.toNNReal ω/(X s.toNNReal ω*(X s.toNNReal ω+D s.toNNReal ω))) := by
  classical
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  let M (n : ℕ) : ℝ := n+1
  have hε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  choose Z hZm hZ using fun n=>exists_positive_gap_reference hB hBc hB0 hk hk4 (hε n)
  have hεM (n : ℕ) : ε n≤M n := by
    dsimp [ε,M]; apply (div_le_iff₀ (by positivity)).2
    nlinarith [show (0:ℝ)≤n by positivity]
  let F (n : ℕ) := intermediateGapDrift k ρ ∘ intermediateClip (ε n) (M n) (M n)
  have hb (n : ℕ) := intermediateClippedDrift_lipschitz_bounded hk hk4 hρ (hε n) (hεM n) (hεM n)
  choose K hK using fun n=>(hb n).1
  choose C hC using fun n=>(hb n).2
  let S (n : ℕ) (t : ℝ≥0) (ω : Ω) := vectorLipProcess (f:=F n) (hK n) (hC n) (x₀ ω,d₀ ω) (-Real.sqrt k) B t ω
  let X : ℝ≥0 → Ω → ℝ := fun t ω=>limsup (fun n : ℕ=>(S n t ω).1) atTop
  let D : ℝ≥0 → Ω → ℝ := fun t ω=>limsup (fun n : ℕ=>(S n t ω).2) atTop
  have hSm (n : ℕ) (t : ℝ≥0) : Measurable[𝓕 t] (S n t) :=
    measurable_vectorLipProcess_initial (hK n) (hC n) (hxm.prodMk hdm) (-Real.sqrt k) (fun t=>hB.2.1 t) t
  refine ⟨X,D,fun t=>Measurable.limsup fun n=>(hSm n t).fst,fun t=>Measurable.limsup fun n=>(hSm n t).snd,?_⟩
  filter_upwards [ae_all_iff.2 hZ,hpos] with ω hω hpos
  let x := x₀ ω
  let d := d₀ ω
  obtain ⟨hx,hd⟩ := hpos
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hx
  obtain ⟨hZc,hZp,hZe⟩ := hω j
  let w : ℝ → ℝ := fun t=>B t.toNNReal ω
  let z : ℝ → ℝ := fun t=>Z j t.toNNReal ω
  have hw : Continuous w := (hBc ω).comp continuous_real_toNNReal
  have hz : Continuous z := hZc.comp continuous_real_toNNReal
  have hz0 : z 0=ε j := by have h := hZe 0; simpa [z,hB0 ω] using h
  have hzle : z 0≤x := by rw [hz0]; exact hj.le
  have hfinite (T : ℝ≥0) : ∃ U V : ℝ → ℝ,ContinuousOn U (Icc (0:ℝ) T) ∧ ContinuousOn V (Icc (0:ℝ) T) ∧
      (∀ t∈Icc (0:ℝ) T,0<U t ∧ 0<V t) ∧
      (∀ t∈Icc (0:ℝ) T,U t=x-Real.sqrt k*w t+∫ s in (0:ℝ)..t,2/U s-intermediateJ k ρ (U s) (U s+V s)) ∧
      (∀ t∈Icc (0:ℝ) T,V t=d+∫ s in (0:ℝ)..t,-2*V s/(U s*(U s+V s))) ∧
      (∀ t : ℝ≥0,t≤T  →  X t ω=U t ∧ D t ω=V t) := by
    obtain ⟨U,V,hUc,hVc,hpos,hUe,hVe⟩ := exists_intermediate_finite_solution_of_lower_reference hk hk4 hρ T.2 hx hd hw
      (by simp [w,hB0 ω]) hz.continuousOn (fun t _=>hZp _) hzle (fun t ht=>by
        have h := hZe t.toNNReal
        simpa [z,w,hz0,Real.coe_toNNReal _ ht.1] using h)
    let UV : ℝ → ℝ × ℝ := fun t=>(U t,V t)
    have hUVc : ContinuousOn UV (Icc (0:ℝ) T) := hUc.prodMk hVc
    obtain ⟨u,hu,humin⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,T.2⟩ (continuous_min.comp_continuousOn (hUc.prodMk hVc))
    obtain ⟨v,hv,hvmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,T.2⟩ (continuous_max.comp_continuousOn (hUc.prodMk hVc))
    have hm : 0<min (U u) (V u) := lt_min (hpos u hu).1 (hpos u hu).2
    obtain ⟨N₁,hN₁⟩ := exists_nat_one_div_lt hm
    obtain ⟨N₂,hN₂⟩ := exists_nat_ge (max (U v) (V v))
    let N := max N₁ N₂
    have hclip (n : ℕ) (hn : N≤n) (t : ℝ) (ht : t∈Icc (0:ℝ) T) : intermediateClip (ε n) (M n) (M n) (UV t)=UV t := by
      have hlow : ε n≤min (U t) (V t) := by
        apply le_trans _ (humin ht)
        apply le_trans _ hN₁.le
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.succ_le_succ ((le_max_left N₁ N₂).trans hn)
      have hhi : max (U t) (V t)≤M n := (hvmax ht).trans (hN₂.trans (by dsimp [M]; exact_mod_cast ((le_max_right N₁ N₂).trans hn).trans (Nat.le_succ _)))
      exact Prod.ext (by dsimp [UV,intermediateClip]; rw [min_eq_right ((max_le_iff.1 hhi).1),max_eq_right ((le_min_iff.1 hlow).1)])
        (by dsimp [UV,intermediateClip]; rw [min_eq_right ((max_le_iff.1 hhi).2),max_eq_right ((le_min_iff.1 hlow).2)])
    have hsol (n : ℕ) (hn : N≤n) : EqOn (vectorLipSol (f:=F n) (hK n) (hC n) T (x,d) (fun t=>(-Real.sqrt k*w t,0))) UV (Icc (0:ℝ) T) := by
      apply vectorLipSol_eqOn (hK n) (hC n) _ ((continuous_const.mul hw).prodMk continuous_const) hUVc
      intro t ht
      have hi : IntervalIntegrable (fun s=>F n (UV s)) volume 0 t := ((hK n).continuous.comp_continuousOn (hUVc.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
      apply Prod.ext
      · change U t=x+(-Real.sqrt k*w t)+(∫ s in (0:ℝ)..t,F n (UV s)).1
        rw [show x+-Real.sqrt k*w t=x-Real.sqrt k*w t by ring,hUe t ht]
        have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hi
        change (∫ s in (0:ℝ)..t,(F n (UV s)).1)=(∫ s in (0:ℝ)..t,F n (UV s)).1 at hfst
        rw [←hfst]
        congr 1
        apply intervalIntegral.integral_congr; intro s hs; rw [uIcc_of_le ht.1] at hs
        change _=(F n (UV s)).1
        simp [F,hclip n hn s ⟨hs.1,hs.2.trans ht.2⟩,intermediateGapDrift,UV]
      · change V t=d+0+(∫ s in (0:ℝ)..t,F n (UV s)).2
        rw [add_zero,hVe t ht]
        have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi
        change (∫ s in (0:ℝ)..t,(F n (UV s)).2)=(∫ s in (0:ℝ)..t,F n (UV s)).2 at hsnd
        rw [←hsnd]
        congr 1
        apply intervalIntegral.integral_congr; intro s hs; rw [uIcc_of_le ht.1] at hs
        change _=(F n (UV s)).2
        simp [F,hclip n hn s ⟨hs.1,hs.2.trans ht.2⟩,intermediateGapDrift,UV]
    refine ⟨U,V,hUc,hVc,hpos,hUe,hVe,fun t ht=>?_⟩
    have he : ∀ᶠ n : ℕ in atTop,S n t ω=UV t := eventually_atTop.2 ⟨N,fun n hn=>
      (vectorLipProcess_eq (hK n) (hC n) (x,d) (-Real.sqrt k) (hBc ω) (hB0 ω) ht).trans (hsol n hn ⟨t.2,by exact_mod_cast ht⟩)⟩
    exact ⟨(tendsto_const_nhds.congr' (he.mono fun n h=>(congrArg Prod.fst h).symm)).limsup_eq,
      (tendsto_const_nhds.congr' (he.mono fun n h=>(congrArg Prod.snd h).symm)).limsup_eq⟩
  have hlocal (T : ℝ≥0) : ContinuousOn (X · ω) (Iic T) ∧ ContinuousOn (D · ω) (Iic T) ∧
      (∀ t≤T,0<X t ω ∧ 0<D t ω) := by
    obtain ⟨U,V,hUc,hVc,hpos,_,_,hEq⟩ := hfinite T
    have hmap : MapsTo (fun t : ℝ≥0=>(t:ℝ)) (Iic T) (Icc (0:ℝ) T) := fun t ht=>⟨t.2,by exact_mod_cast ht⟩
    exact ⟨(hUc.comp NNReal.continuous_coe.continuousOn hmap).congr (fun t ht=>(hEq t ht).1),
      (hVc.comp NNReal.continuous_coe.continuousOn hmap).congr (fun t ht=>(hEq t ht).2),
      fun t ht=>by rw [(hEq t ht).1,(hEq t ht).2]; exact hpos _ (hmap ht)⟩
  refine ⟨continuous_iff_continuousAt.2 (fun t=>(hlocal (t+1)).1.continuousAt (Iic_mem_nhds (lt_add_one t))),
    continuous_iff_continuousAt.2 (fun t=>(hlocal (t+1)).2.1.continuousAt (Iic_mem_nhds (lt_add_one t))),
    fun t=>(hlocal t).2.2 t le_rfl,?_,?_⟩
  · intro t
    obtain ⟨U,V,_,_,_,hUe,_,he⟩ := hfinite t
    have h := hUe t ⟨t.2,le_rfl⟩
    rw [(he t le_rfl).1]
    simp only [w,Real.toNNReal_coe] at h
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr; intro s hs; have hs' : s∈Icc (0:ℝ) (t:ℝ) := (uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)) ▸ hs
    clear hs
    rename' hs' => hs
    have hst : s.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hs.2
    simp only [(he _ hst).1,(he _ hst).2,Real.coe_toNNReal _ hs.1]
  · intro t
    obtain ⟨U,V,_,_,_,_,hVe,he⟩ := hfinite t
    rw [(he t le_rfl).2,hVe t ⟨t.2,le_rfl⟩]
    congr 1
    apply intervalIntegral.integral_congr; intro s hs; have hs' : s∈Icc (0:ℝ) (t:ℝ) := (uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)) ▸ hs
    clear hs
    rename' hs' => hs
    have hst : s.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hs.2
    simp only [(he _ hst).1,(he _ hst).2,Real.coe_toNNReal _ hs.1]

/-- Deterministic positive initial gaps are a special case. -/
theorem exists_intermediate_positive_evolution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω)) (hB0 : ∀ ω,B 0 ω=0)
    {k ρ x d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hx : 0<x) (hd : 0<d) :
    ∃ X D : ℝ≥0 → Ω → ℝ,(∀ t,Measurable[𝓕 t] (X t)) ∧ (∀ t,Measurable[𝓕 t] (D t)) ∧
      ∀ᵐ ω ∂P,Continuous (X · ω) ∧ Continuous (D · ω) ∧
        (∀ t,0<X t ω ∧ 0<D t ω) ∧
        (∀ t : ℝ≥0,X t ω=x-Real.sqrt k*B t ω+∫ s in (0:ℝ)..t,2/X s.toNNReal ω-intermediateJ k ρ (X s.toNNReal ω) (X s.toNNReal ω+D s.toNNReal ω)) ∧
        (∀ t : ℝ≥0,D t ω=d+∫ s in (0:ℝ)..t,-2*D s.toNNReal ω/(X s.toNNReal ω*(X s.toNNReal ω+D s.toNNReal ω))) := by
  exact exists_intermediate_random_positive_evolution hB hBc hB0 hk hk4 hρ
    (x₀:=fun _=>x) (d₀:=fun _=>d) measurable_const measurable_const (ae_of_all _ fun _=>⟨hx,hd⟩)

end IGBlueprint.Lib.N3_2
