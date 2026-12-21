import IGBlueprint.Lib.N4_1SlabProtectedReads
import IGBlueprint.Lib.N4_1ActualAdaptedReads
import IGBlueprint.Lib.N4_1CompositePointClearance

/-! The actual composite slab is observed in the old filtration.
The reflected image force, slope and curvature reads use the old
adapted driver and marks, regardless of how the slab was selected. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

private theorem measurable_real_indicator {G : Set Ω} {X : Ω → ℂ} {Y : Ω → ℝ}
    {t : ℝ≥0} (hm : Measurable[𝓕 t] (G.indicator X)) (he : ∀ ω ∈ G, Y ω = (X ω).re) :
    Measurable[𝓕 t] (G.indicator Y) := by
  convert Complex.measurable_re.comp hm using 1
  funext ω
  by_cases hω : ω ∈ G
  · simp only [Function.comp_apply,indicator_of_mem hω,he ω hω]
  · simp only [Function.comp_apply,indicator_of_notMem hω,zero_re]

private theorem measurable_complex_indicator {G : Set Ω} {X : Ω → ℝ} {t : ℝ≥0}
    (hm : Measurable[𝓕 t] X) (hG : MeasurableSet[𝓕 t] G) :
    Measurable[𝓕 t] (G.indicator fun ω => (X ω : ℂ)) :=
  (Complex.measurable_ofReal.comp hm).indicator hG

set_option maxHeartbeats 800000 in
theorem Observed.of_actual_chart {R : Ω → ℝ → ℝ}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))
    {v : ι → ℝ≥0 → Ω → ℝ} (hv : ∀ i, Adapted 𝓕 (v i))
    (hw : ∀ t : ℝ≥0, ∀ ω, t ≤ σ ω → (p ω).w t = W t ω)
    (hforce : ∀ i (t : ℝ≥0) ω, t ≤ σ ω → (p ω).v t i = v i t ω)
    {a : ℝ} (ha : 0 < a) {K : Set ℂ} (hK : IsHPHull K)
    {vk : Ω → ℝ≥0 → ℝ} {V : Ω → ℝ → ℝ} {S : Ω → ℝ≥0}
    (hTS : ∀ ω, σ ω < S ω)
    (hP : ∀ ω, PullData (W · ω) (vk ω) a (S ω : ℝ≥0∞))
    (hVc : ∀ ω, Continuous (V ω)) (hV0 : ∀ ω, V ω 0 = 0)
    (hVeq : ∀ ω, ∀ r ∈ Icc 0 (clk (rate a (W · ω) (vk ω)) (σ ω)), V ω r = newDrv a (W · ω) (vk ω) r.toNNReal)
    (hhull : ∀ ω, fwdHull (V ω) (clk (rate a (W · ω) (vk ω)) (σ ω)) =
      Sec7.targetChange a '' fwdHull (fun r : ℝ => W r.toNNReal ω) (σ ω))
    (hd : ∀ ω, Disjoint (closure K) (closure (fwdHull (V ω) (clk (rate a (W · ω) (vk ω)) (σ ω)))))
    (hf : ∀ (t : ℝ≥0) ω, t ≤ σ ω → (p ω).f t =
      reflectMapOut (mapOut (obstacle (V ω) K (clk (rate a (W · ω) (vk ω)) t))) ∘ mobC a (W · ω) (vk ω) t)
    (hpole : ∀ i (t : ℝ≥0) ω, t ≤ σ ω → v i t ω ≠ vk ω t)
    (hclear : ∀ (t : ℝ≥0) ω, t ≤ σ ω → ∀ z ∈ (p ω).O,
      mobC a (W · ω) (vk ω) t z ∉ obstacle (V ω) K (clk (rate a (W · ω) (vk ω)) t))
    (hr : ∀ t : ℝ≥0, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => R ω t))
    (hRc : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ))) :
    Observed 𝓕 p R := by
  have hG (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | t ≤ σ ω} := by
    simpa only [WithTop.coe_le_coe] using hσ.measurableSet_ge t
  have hC (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) :
      0 ≤ clk (rate a (W · ω) (vk ω)) t ∧
      clk (rate a (W · ω) (vk ω)) t ≤ clk (rate a (W · ω) (vk ω)) (σ ω) := by
    have h := ((hP ω).sep.isSep_of_lt (ENNReal.coe_lt_coe.2 (hTS ω))).isRate ha
    have ht' : (t : ℝ) ∈ Icc 0 (σ ω : ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
    exact ⟨h.clk_nonneg ht',(h.clk_le_clk ht' ⟨(σ ω).coe_nonneg,le_rfl⟩).2 ht'.2⟩
  have hh (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) :
      fwdHull (V ω) (clk (rate a (W · ω) (vk ω)) t) =
        Sec7.targetChange a '' fwdHull (fun r : ℝ => W r.toNNReal ω) t := by
    let W' := fun r : ℝ => W r.toNNReal ω
    have he : (fun s : ℝ≥0 => W' s) = (W · ω) := by funext s; simp [W']
    have hP' : PullData (fun s : ℝ≥0 => W' s) (vk ω) a (S ω : ℝ≥0∞) := he.symm ▸ hP ω
    have hVeq' : ∀ r ∈ Icc 0 (clk (rate a (fun s : ℝ≥0 => W' s) (vk ω)) (σ ω)),
        V ω r = newDrv a (fun s : ℝ≥0 => W' s) (vk ω) r.toNNReal := by rw [he]; exact hVeq ω
    have hhull' : fwdHull (V ω) (clk (rate a (fun s : ℝ≥0 => W' s) (vk ω)) (σ ω)) =
        Sec7.targetChange a '' fwdHull W' (σ ω) := by rw [he]; exact hhull ω
    have h := (actual_passive_conjugation (hTS ω) hP' hVeq' hhull' ht).1
    rwa [he] at h
  have hread (t : ℝ≥0) (q : Ω → ℝ) (hqm : Measurable[𝓕 t] q)
      (hq : ∀ ω, t ≤ σ ω → (q ω : ℂ) ∈ (p ω).O)
      (hqn : ∀ ω, t ≤ σ ω → q ω ≠ vk ω t) :
      Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => (p ω).f t (q ω : ℂ)) ∧
      Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => deriv ((p ω).f t) (q ω : ℂ)) ∧
      Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator fun ω => deriv (deriv ((p ω).f t)) (q ω : ℂ)) := by
    let G := {ω | t ≤ σ ω}
    have hc (ω : Ω) (hω : ω ∈ G) := hC ω t hω
    have heq (ω : Ω) (hω : ω ∈ G) (r : ℝ) (hr : r ∈ Icc 0 (clk (rate a (W · ω) (vk ω)) t)) :
        V ω r = newDrv a (W · ω) (vk ω) r.toNNReal :=
      hVeq ω r ⟨hr.1,hr.2.trans (hc ω hω).2⟩
    have hd' (ω : Ω) (hω : ω ∈ G) : Disjoint (closure K)
        (closure (fwdHull (V ω) (clk (rate a (W · ω) (vk ω)) t))) :=
      (hd ω).mono_right (closure_mono ((QuantumZipper.fwdHull_mono (W := V ω)).1 (hc ω hω).2))
    have hclear' (ω : Ω) (hω : ω ∈ G) : ∃ δ > 0, Disjoint
        (ball (mobC a (W · ω) (vk ω) t (q ω : ℂ)) δ)
        (obstacle (V ω) K (clk (rate a (W · ω) (vk ω)) t)) := by
      apply mobC_clear_ball ha (p ω).opened (hclear t ω hω) (hq ω hω)
      rw [Real.toNNReal_coe]
      exact fun e => hqn ω hω (ofReal_injective e)
    obtain ⟨h0,h1,h2⟩ := actual_adapted_chart_reads hW hWc (hG t) ha hK
      (fun ω hω => hω.trans_lt (hTS ω)) (fun ω _ => hP ω) (fun ω _ => hVc ω) (fun ω _ => hV0 ω)
      heq (fun ω hω => hh ω t hω) hd' (measurable_complex_indicator hqm (hG t)) hqn hclear'
    let A := fun ω => reflectMapOut (mapOut (obstacle (V ω) K (clk (rate a (W · ω) (vk ω)) t))) ∘ mobC a (W · ω) (vk ω) t
    have transfer (D : (ℂ → ℂ) → ℂ → ℂ) (h : Measurable[𝓕 t] (G.indicator fun ω => D (A ω) (q ω : ℂ))) :
        Measurable[𝓕 t] (G.indicator fun ω => D ((p ω).f t) (q ω : ℂ)) := by
      convert h using 1
      funext ω
      by_cases hω : ω ∈ G
      · rw [indicator_of_mem hω,indicator_of_mem hω,hf t ω hω]
      · rw [indicator_of_notMem hω,indicator_of_notMem hω]
    exact ⟨transfer id h0,transfer deriv h1,transfer (deriv ∘ deriv) h2⟩
  have hdriver (t : ℝ≥0) := hread t (W t) (hW t)
    (fun ω hω => hw t ω hω ▸ (p ω).driver_mem t ⟨t.coe_nonneg,NNReal.coe_le_coe.2 hω⟩)
    (fun ω hω => by
      have hs := (hP ω).sep.isSep_of_lt ((ENNReal.coe_le_coe.2 hω).trans_lt (ENNReal.coe_lt_coe.2 (hTS ω)))
      have hg := hs.pos t ⟨t.coe_nonneg,le_rfl⟩
      rw [gap,Real.toNNReal_coe] at hg
      exact (sub_pos.1 hg).ne)
  have hforces (i : ι) (t : ℝ≥0) := hread t (v i t) (hv i t)
    (fun ω hω => hforce i t ω hω ▸ (p ω).interior _ ((p ω).forces i ⟨t.coe_nonneg,NNReal.coe_le_coe.2 hω⟩))
    (fun ω hω => hpole i t ω hω)
  refine Observed.of_protected_reads hσ (fun t => ?_) (fun i t => ?_) (fun t => ?_)
    (fun i t => ?_) (fun t => ?_) (fun t => ?_) hr hRc
  · convert (hW t).indicator (hG t) using 1
    funext ω
    by_cases hω : t ≤ σ ω <;> simp [hω,hw]
  · convert (hv i t).indicator (hG t) using 1
    funext ω
    by_cases hω : t ≤ σ ω <;> simp [hω,hforce]
  · apply measurable_real_indicator (hdriver t).1
    intro ω hω
    rw [← hw t ω hω,(p ω).mapped t ⟨t.coe_nonneg,NNReal.coe_le_coe.2 hω⟩,ofReal_re]
  · apply measurable_real_indicator (hforces i t).1
    intro ω hω
    rw [← hforce i t ω hω,(p ω).marks t ⟨t.coe_nonneg,NNReal.coe_le_coe.2 hω⟩ i,ofReal_re]
  · apply measurable_real_indicator (hdriver t).2.1
    intro ω hω
    rw [← hw t ω hω,(p ω).slope t ⟨t.coe_nonneg,NNReal.coe_le_coe.2 hω⟩,ofReal_re]
  · convert (hdriver t).2.2 using 1
    funext ω
    by_cases hω : t ≤ σ ω <;> simp [hω,hw]

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Observed.of_actual_chart
