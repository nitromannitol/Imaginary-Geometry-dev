import IGBlueprint.Lib.N3_2ZhanVectorRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Theorem14.GW2Bh

/-- Uniform stability with respect to the initial vector, for fixed
continuous additive noise. -/
theorem norm_vectorLipSol_initial_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    {w : ℝ → E} (hw : Continuous w) {T : ℝ≥0} (x x' : E) {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    ‖vectorLipSol hf hM T x w t-vectorLipSol hf hM T x' w t‖≤‖x-x'‖*Real.exp (K*t) := by
  let v := vectorLipUnc hf hM T x w
  let v' := vectorLipUnc hf hM T x' w
  obtain ⟨h0,hd⟩ := vectorLipUnc_spec hf hM T x hw
  obtain ⟨h0',hd'⟩ := vectorLipUnc_spec hf hM T x' hw
  have key := dist_le_of_approx_trajectories_ODE (v:=fun t y=>f (y+w t)) (K:=K)
    (f:=v) (g:=v') (f':=fun t=>f (v t+w t)) (g':=fun t=>f (v' t+w t))
    (a:=0) (b:=T) (εf:=0) (εg:=0) (δ:=‖x-x'‖)
    (fun t=>LipschitzWith.of_dist_le_mul fun a b=>by simpa only [dist_add_right] using hf.dist_le_mul (a+w t) (b+w t))
    (fun t ht=>(hd t ht).continuousWithinAt)
    (fun t ht=>(hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun t _=>by simp)
    (fun t ht=>(hd' t ht).continuousWithinAt)
    (fun t ht=>(hd' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun t _=>by simp)
    (by change dist (v 0) (v' 0)≤‖x-x'‖; simp [v,v',h0,h0',dist_eq_norm])
  have h := key t ht
  rw [zero_add,sub_zero,dist_eq_norm] at h
  change ‖v t+w t-(v' t+w t)‖≤_
  rw [add_sub_add_right_eq_sub]
  by_cases hK : (K:ℝ)=0
  · simpa [hK,gronwallBound_K0] using h
  · simpa [gronwallBound_of_K_ne_0 hK] using h

/-- The existing Bernstein read is jointly Borel in the initial vector
and the observed scalar driver. -/
theorem measurable_vectorLipRead_initial {f : (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0} {M : ℝ}
    (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M) {T : ℝ≥0} {s : ℝ}
    (hs : s∈Icc (0:ℝ) T) (a : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ≥0 → ℝ)=>vectorLipRead hf hM T p.1 a s p.2) := by
  have hcont (n : ℕ) : Continuous (fun p : (ℝ × ℝ) × (Fin (n+1) → ℝ)=>
      vectorLipSol hf hM T p.1 (fun t=>(a*bsum T n p.2 t,0)) s) := by
    apply Metric.continuous_iff.2
    intro p ε hε
    let C := Real.exp (K*s)+|a| * (1+Real.exp (K*s))
    have hC : 0<C := by dsimp [C]; positivity
    refine ⟨ε/C,div_pos hε hC,fun q hq=>?_⟩
    rw [dist_eq_norm]
    have hq' : ‖q-p‖<ε/C := by simpa only [dist_eq_norm] using hq
    set w : ℝ → ℝ × ℝ := fun t=>(a*bsum T n q.2 t,0)
    set w' : ℝ → ℝ × ℝ := fun t=>(a*bsum T n p.2 t,0)
    have hw : Continuous w := (continuous_const.mul (continuous_bsum T n q.2)).prodMk continuous_const
    have hw' : Continuous w' := (continuous_const.mul (continuous_bsum T n p.2)).prodMk continuous_const
    have h1 := norm_vectorLipSol_initial_le hf hM hw q.1 p.1 hs
    have h2 := norm_vectorLipSol_sub_le hf hM hw hw' (mul_nonneg (abs_nonneg a) (norm_nonneg (q-p))) (fun t _=>by
        rw [Prod.norm_def]
        change max |a*bsum T n q.2 t-a*bsum T n p.2 t| |(0:ℝ)-0|≤|a| * ‖q-p‖
        rw [←mul_sub,abs_mul,sub_self,abs_zero,max_eq_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left ((abs_bsum_sub_le T n q.2 p.2 t).trans (norm_snd_le (q-p))) (abs_nonneg a)) p.1 s hs
    calc ‖vectorLipSol hf hM T q.1 w s-vectorLipSol hf hM T p.1 w' s‖ ≤
        ‖vectorLipSol hf hM T q.1 w s-vectorLipSol hf hM T p.1 w s‖+
        ‖vectorLipSol hf hM T p.1 w s-vectorLipSol hf hM T p.1 w' s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖q-p‖*Real.exp (K*s)+(|a| * ‖q-p‖)*(1+Real.exp (K*s)) :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_right (norm_fst_le (q-p)) (Real.exp_nonneg _))) h2
      _ = ‖q-p‖*C := by dsimp [C]; ring
      _ < ε := (mul_lt_mul_of_pos_right hq' hC).trans_eq (div_mul_cancel₀ _ hC.ne')
  have hm (n : ℕ) : Measurable (fun p : (ℝ × ℝ) × (ℝ≥0 → ℝ)=>
      vectorLipSol hf hM T p.1 (fun t=>(a*bdrv T n p.2 t,0)) s) :=
    (hcont n).measurable.comp (measurable_fst.prodMk ((measurable_gridVals T n).comp measurable_snd))
  exact (Measurable.limsup fun n=>(hm n).fst).prodMk (Measurable.limsup fun n=>(hm n).snd)

/-- For an adapted random initial vector the same current-horizon read
is adapted, with the exact deterministic solution on good noise paths. -/
theorem measurable_vectorLipProcess_initial {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {f : (ℝ × ℝ) → ℝ × ℝ} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    {X : Ω → ℝ × ℝ} (hX : Measurable[𝓕 0] X) (a : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ t,Measurable[𝓕 t] (B t)) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω=>vectorLipProcess hf hM (X ω) a B t ω) := by
  by_cases ht : t=0
  · subst t; simpa [vectorLipProcess] using hX
  · have hBm : Measurable[𝓕 t] (fun ω s=>B (min s t) ω) := by
      letI : MeasurableSpace Ω := 𝓕 t
      exact Measurable.of_eval fun s=>(hB (min s t)).mono (𝓕.mono (min_le_right s t)) le_rfl
    have H := (measurable_vectorLipRead_initial hf hM ⟨t.2,le_rfl⟩ a).comp
        ((hX.mono (𝓕.mono zero_le) le_rfl).prodMk hBm)
    change Measurable[𝓕 t] (fun ω=>vectorLipRead hf hM t (X ω) a t (fun s=>B (min s t) ω)) at H
    simp only [vectorLipProcess,ht,if_false]
    exact H

end IGBlueprint.Lib.N3_2
