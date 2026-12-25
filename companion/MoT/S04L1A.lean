import MoT.S04L1Def

/-!
# L1, part A: Wiener measure, its Markov property at a fixed time, laws on the path space
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

theorem toC_apply {f : ℝ≥0 → ℝ} (h : Continuous f) (t : ℝ≥0) : Lev.toC f t = f t := by
  simp [Lev.toC, h]

theorem measurable_eval (t : ℝ≥0) : Measurable fun w : HalfPath => w t := ContinuousMap.measurable_eval t

theorem measurable_coe : Measurable fun (w : HalfPath) (t : ℝ≥0) => w t := measurable_pi_iff.2 measurable_eval

/-- The σ-algebra of the path space comes from the values at positive times. -/
theorem measurableSpace_eq : (inferInstance : MeasurableSpace HalfPath) =
    MeasurableSpace.comap (fun (w : HalfPath) (t : {t : ℝ≥0 // 0 < t}) => w t) MeasurableSpace.pi := by
  refine le_antisymm ?_ (measurable_pi_iff.2 fun t : {t : ℝ≥0 // 0 < t} => measurable_eval t.1).comap_le
  set m := MeasurableSpace.comap (fun (w : HalfPath) (t : {t : ℝ≥0 // 0 < t}) => w t) MeasurableSpace.pi
  have hpos : ∀ t : ℝ≥0, 0 < t → Measurable[m] fun w : HalfPath => w t := fun t ht =>
    (measurable_pi_apply (X := fun _ : {t : ℝ≥0 // 0 < t} => ℝ) ⟨t, ht⟩).comp
      (comap_measurable (fun (w : HalfPath) (t : {t : ℝ≥0 // 0 < t}) => w t))
  have hall : ∀ t : ℝ≥0, Measurable[m] fun w : HalfPath => w t := by
    intro t
    refine @measurable_of_tendsto_metrizable HalfPath ℝ m _ _ _ _ (fun (n : ℕ) w => w (t + 1 / ((n : ℝ≥0) + 1))) _
      (fun n => hpos _ (by positivity)) (tendsto_pi_nhds.2 fun w => ?_)
    have h : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (t + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h
    exact (w.continuous.tendsto t).comp h
  have := (@ContinuousMap.measurable_iff_eval ℝ≥0 ℝ _ _ _ _ _ _ _ _ HalfPath m id).2 hall
  exact fun s hs => this hs

/-- Two finite measures on the path space with the same laws at finitely many positive times agree. -/
theorem ext_of_fdd {μ ν : Measure HalfPath} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), StrictMono t → 0 < t 0 →
      μ.map (fun w i => w (t i)) = ν.map (fun w i => w (t i))) : μ = ν := by
  classical
  let ψ : HalfPath → {t : ℝ≥0 // 0 < t} → ℝ := fun w t => w t
  have hψ : Measurable ψ := measurable_pi_iff.2 fun t => measurable_eval t.1
  have hP : ∀ I : Finset {t : ℝ≥0 // 0 < t}, (μ.map ψ).map I.restrict = (ν.map ψ).map I.restrict := by
    intro I
    have hr : Measurable (I.restrict : ({t : ℝ≥0 // 0 < t} → ℝ) → I → ℝ) := Finset.measurable_restrict I
    rw [Measure.map_map hr hψ, Measure.map_map hr hψ]
    obtain hn | ⟨n, hn⟩ : I.card = 0 ∨ ∃ n, I.card = n + 1 := by
      cases h : I.card with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨n, rfl⟩
    · have : IsEmpty I := by rw [Finset.card_eq_zero.1 hn]; infer_instance
      have : Subsingleton (I → ℝ) := inferInstance
      ext s hs
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty hs', measure_univ, measure_univ]
    · let e := I.orderIsoOfFin hn
      let t : Fin (n + 1) → ℝ≥0 := fun i => (e i).1.1
      have ht : StrictMono t := fun i j hij => e.strictMono hij
      have H := h n t ht (e 0).1.2
      let ρ : (Fin (n + 1) → ℝ) → I → ℝ := fun y i => y (e.symm i)
      have hρ : Measurable ρ := measurable_pi_iff.2 fun i => measurable_pi_apply _
      have hw : Measurable fun (w : HalfPath) i => w (t i) := measurable_pi_iff.2 fun i => measurable_eval _
      have hc : (I.restrict ∘ ψ) = ρ ∘ fun w i => w (t i) := by
        funext w i
        simp [ρ, t, ψ, Finset.restrict]
      rw [hc, ← Measure.map_map hρ hw, ← Measure.map_map hρ hw, H]
  have hE : μ.map ψ = ν.map ψ :=
    IsProjectiveLimit.unique (P := fun I => (ν.map ψ).map I.restrict) (fun I => hP I) (fun I => rfl)
  ext s hs
  obtain ⟨S, hS, rfl⟩ := (measurableSpace_eq ▸ hs :
    MeasurableSet[MeasurableSpace.comap (fun (w : HalfPath) (t : {t : ℝ≥0 // 0 < t}) => w t) MeasurableSpace.pi] s)
  change μ (ψ ⁻¹' S) = ν (ψ ⁻¹' S)
  rw [← Measure.map_apply hψ hS, ← Measure.map_apply hψ hS, hE]

/-- Two laws of Brownian motion on the path space agree. -/
theorem ext_of_preBrownian {μ ν : Measure HalfPath}
    (hμ : IsPreBrownianReal (fun t (w : HalfPath) => w t) μ) (hν : IsPreBrownianReal (fun t (w : HalfPath) => w t) ν) :
    μ = ν := by
  have := hμ.isGaussianProcess.isProbabilityMeasure
  have := hν.isGaussianProcess.isProbabilityMeasure
  have hproj : ∀ {ρ : Measure HalfPath}, IsPreBrownianReal (fun t (w : HalfPath) => w t) ρ →
      IsProjectiveLimit (ρ.map fun (w : HalfPath) (t : ℝ≥0) => w t) BrownianReal.projectiveFamily := by
    intro ρ hρ I
    rw [Measure.map_map (Finset.measurable_restrict I) measurable_coe]
    exact (hρ.hasLaw I).map_eq
  have : ∀ I, IsFiniteMeasure (BrownianReal.projectiveFamily I) := fun I => by
    rw [← (hμ.hasLaw I).map_eq]; infer_instance
  have H := (hproj hμ).unique (hproj hν)
  refine ext_of_fdd fun n t _ _ => ?_
  have hρ : Measurable fun (f : ℝ≥0 → ℝ) (i : Fin (n + 1)) => f (t i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have := congrArg (Measure.map fun (f : ℝ≥0 → ℝ) (i : Fin (n + 1)) => f (t i)) H
  rwa [Measure.map_map hρ measurable_coe, Measure.map_map hρ measurable_coe] at this

theorem aemeasurable_stdBM_path :
    AEMeasurable (fun ω => Lev.toC (Lev.path Lev.stdBM ω)) LQGDimension.ExistAsm.stdP := by
  have hB := Lev.isBrownianReal_stdBM
  set P := LQGDimension.ExistAsm.stdP
  have hm : ∀ t, AEMeasurable (Lev.stdBM t) P := fun t => hB.toIsPreBrownianReal.aemeasurable t
  have hev : ∀ t, AEMeasurable (fun ω => Lev.toC (Lev.path Lev.stdBM ω) t) P := fun t =>
    (hm t).congr (hB.cont.mono fun ω h => (toC_apply (f := Lev.path Lev.stdBM ω) h t).symm)
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hae : ∀ᵐ ω ∂P, ∀ n, Lev.toC (Lev.path Lev.stdBM ω) (q n) = (hev (q n)).mk _ ω :=
    ae_all_iff.2 fun n => (hev (q n)).ae_eq_mk
  obtain ⟨G, hG, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull hae
  refine ⟨G.indicator fun ω => Lev.toC (Lev.path Lev.stdBM ω), ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 ((TopologicalSpace.denseRange_denseSeq ℝ≥0) t)
    choose n hn using hu
    refine measurable_of_tendsto_metrizable (f := fun j ω => G.indicator ((hev (q (n j))).mk _) ω)
      (fun j => (hev _).measurable_mk.indicator hGm) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases h : ω ∈ G
    · simp only [indicator_of_mem h]
      refine (((Lev.toC (Lev.path Lev.stdBM ω)).continuous.tendsto t).comp hut).congr fun j => ?_
      rw [← hG ω h (n j)]
      simp only [Function.comp, q, hn j]
    · simp only [indicator_of_notMem h]
      exact tendsto_const_nhds
  · filter_upwards [hG0] with ω h
    rw [indicator_of_mem h]

theorem isPreBrownianReal_wiener : IsPreBrownianReal (fun t (w : HalfPath) => w t) Lev.wiener := by
  have hB := Lev.isBrownianReal_stdBM
  have hm := aemeasurable_stdBM_path
  have hpre : IsPreBrownianReal (fun t ω => Lev.toC (Lev.path Lev.stdBM ω) t) LQGDimension.ExistAsm.stdP :=
    hB.toIsPreBrownianReal.congr fun t => hB.cont.mono fun ω h => (toC_apply (f := Lev.path Lev.stdBM ω) h t).symm
  refine ⟨fun I => ⟨?_, ?_⟩⟩
  · exact (measurable_pi_iff.2 fun i => measurable_eval _).aemeasurable
  · have hr : Measurable fun b : HalfPath => I.restrict fun t => b t :=
      measurable_pi_iff.2 fun i => measurable_eval _
    rw [← (hpre.hasLaw I).map_eq, Lev.wiener, AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hm]
    rfl

instance : IsProbabilityMeasure Lev.wiener := isPreBrownianReal_wiener.isGaussianProcess.isProbabilityMeasure

theorem wiener_eq' : MoT.wiener = Lev.wiener :=
  ext_of_preBrownian isWiener_wiener.toIsPreBrownianReal isPreBrownianReal_wiener

theorem ae_wiener_zero : ∀ᵐ w ∂Lev.wiener, (w : HalfPath) 0 = 0 := isPreBrownianReal_wiener.eval_zero_ae_eq_zero

/-! ## The Markov property at a fixed time -/

/-- The increments after the time `T`. -/
def incr (T : ℝ≥0) (w : HalfPath) : HalfPath := ⟨fun u => w (T + u) - w T, by fun_prop⟩

/-- The path stopped at the time `T`. -/
def stopPath (T : ℝ≥0) (w : HalfPath) : HalfPath := ⟨fun u => w (min u T), by fun_prop⟩

theorem measurable_incr (T : ℝ≥0) : Measurable (incr T) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (measurable_eval _).sub (measurable_eval _)

theorem measurable_stopPath (T : ℝ≥0) : Measurable (stopPath T) :=
  ContinuousMap.measurable_iff_eval.2 fun u => measurable_eval _

theorem measurable_shiftPath (T : ℝ≥0) : Measurable (shiftPath T) :=
  ContinuousMap.measurable_iff_eval.2 fun u => measurable_eval _

theorem map_incr (T : ℝ≥0) : Lev.wiener.map (incr T) = Lev.wiener := by
  refine ext_of_preBrownian ?_ isPreBrownianReal_wiener
  have h := isPreBrownianReal_wiener.shift T
  refine ⟨fun I => ⟨(measurable_pi_iff.2 fun i => measurable_eval _).aemeasurable, ?_⟩⟩
  have hr : Measurable fun b : HalfPath => I.restrict fun t => b t :=
    measurable_pi_iff.2 fun i => measurable_eval _
  rw [← (h.hasLaw I).map_eq, Measure.map_map hr (measurable_incr T)]
  rfl

theorem indepFun_incr (T : ℝ≥0) : IndepFun (stopPath T) (incr T) Lev.wiener := by
  have h := (isPreBrownianReal_wiener.indepFun_shift T).symm
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · refine Measurable.comap_le (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (_) _ |>.2 fun u => ?_)
    exact (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) u).comp
      (comap_measurable (fun (w : HalfPath) (t : ℝ≥0) => w (T + t) - w T))
  · refine Measurable.comap_le (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (_) _ |>.2 fun u => ?_)
    exact (measurable_pi_apply (X := fun _ : Iic T => ℝ) ⟨min u T, mem_Iic.2 (min_le_right _ _)⟩).comp
      (comap_measurable (fun (w : HalfPath) (t : Iic T) => w t))

/-- The path up to `T` and the increments afterwards are independent, the latter again Brownian. -/
theorem map_stop_incr (T : ℝ≥0) :
    Lev.wiener.map (fun w => (stopPath T w, incr T w)) = (Lev.wiener.map (stopPath T)).prod Lev.wiener := by
  have := (indepFun_iff_map_prod_eq_prod_map_map (measurable_stopPath T).aemeasurable
    (measurable_incr T).aemeasurable).1 (indepFun_incr T)
  rw [this, map_incr]

theorem lintegral_stop_incr (T : ℝ≥0) {F : HalfPath × HalfPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (stopPath T w, incr T w) ∂Lev.wiener = ∫⁻ w, ∫⁻ w', F (stopPath T w, w') ∂Lev.wiener ∂Lev.wiener := by
  rw [← lintegral_map hF ((measurable_stopPath T).prodMk (measurable_incr T)), map_stop_incr,
    lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' (measurable_stopPath T)]

theorem map_eval (T : ℝ≥0) : Lev.wiener.map (fun w : HalfPath => w T) = gaussianReal 0 T :=
  (isPreBrownianReal_wiener.hasLaw_eval T).map_eq

/-- The value at `T` and the increments afterwards. -/
theorem lintegral_eval_incr (T : ℝ≥0) {F : ℝ × HalfPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F ((w : HalfPath) T, incr T w) ∂Lev.wiener = ∫⁻ z, ∫⁻ w', F (z, w') ∂Lev.wiener ∂gaussianReal 0 T := by
  have h := lintegral_stop_incr T (F := fun p => F (p.1 T, p.2))
    (hF.comp (((measurable_eval T).comp measurable_fst).prodMk measurable_snd))
  simp only [stopPath, ContinuousMap.coe_mk, min_self] at h
  rw [← map_eval, lintegral_map hF.lintegral_prod_right' (measurable_eval T)]
  exact h

end MoT.S04L1
