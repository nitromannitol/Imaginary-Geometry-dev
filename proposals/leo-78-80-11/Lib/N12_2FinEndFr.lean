import IGBlueprint.Lib.N12_2FinEndCl

/-!
# Node 12.2: independence near the ends

`freshTV`: the step `FreshTV`. The kernel is the mean of the kernels of a run over the middles with the given small stubs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (CL)
open IGBlueprint.Lib.N12_1Fin (Flt Rel TT tw twO flt_twO mid_good)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem ste_tw {x : Curve} (hx : Middle x) (n : ℕ) : tw n x = ste n x := by
  have h := mid_good hx
  show (x.through (sBall x.start (1 / ((n : ℝ) + 1)))ᶜ, x.rev.through (sBall x.rev.start (1 / ((n : ℝ) + 1)))ᶜ) = _
  rw [N31_6.start_rev, h.2.1, h.2.2.1]; rfl

theorem ste_rel {x y : Curve} (hx : Middle x) (hy : Middle y) {n : ℕ} (h : ste n x = ste n y) : Rel tw x y :=
  ⟨n, by rw [ste_tw hx, ste_tw hy, h]⟩

/-- A mean of kernels with a common trivial tail. -/
theorem mean_tt {V W Y Z : Type} [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace Y] [MeasurableSpace Z] {s : ℕ → Y → Z} (hs : Flt s)
    {K : Kernel V Y} [IsMarkovKernel K] {β : Kernel W V} [IsMarkovKernel β] {x : V} {t : W}
    (h : ∀ᵐ y ∂β t, TT s (K x) (K y)) : TT s (K x) ((K ∘ₖ β) t) := by
  refine ⟨inferInstance, inferInstance, fun B hB => ?_⟩
  have hx : ∃ y, TT s (K x) (K y) := h.exists
  refine ⟨?_, (hx.choose_spec.2.2 B hB).2⟩
  rw [Kernel.comp_apply' _ _ _ (hB.measurable hs), lintegral_congr_ae (g := fun _ => K x B) (h.mono fun y hy => (hy.2.2 B hB).1.symm),
    lintegral_const, measure_univ, mul_one]

/-- **The step `FreshTV`.** -/
theorem freshTV (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : FreshTV k p := by
  rintro A P ⟨hP, hU, -⟩ M n ε hε
  have hPp := hP.1
  have iμ := mid_prob hP
  obtain ⟨κ, φ, z₀, h⟩ := exists_fwk hk hp hw hP
  have iκ := h.mark
  obtain ⟨G, mG, g1, g2, g3⟩ := tail_all hk hp hw hP h (twO 0 z₀) (M + 1)
  have hs := flt_sq flt_twO (twO 0 z₀) (M + 1)
  let β : Kernel (Curve × Curve) Curve := condDistrib id (ste n) (midL P)
  have iβ : IsMarkovKernel β := by show IsMarkovKernel (condDistrib id (ste n) (midL P)); infer_instance
  let K : Kernel Curve (ℕ → Output) := Kn κ z₀ (M + 1)
  have iK : IsMarkovKernel K := itk_markov _
  have mst := meas_ste n
  -- the middles with the same stubs
  have h1 : ∀ᵐ x ∂midL P, ∀ᵐ y ∂β (ste n x), y ∈ G ∧ ste n y = ste n x := by
    have e : (midL P).map (ste n) ⊗ₘ β = (midL P).map fun x => (ste n x, id x) := compProd_map_condDistrib mst.aemeasurable measurable_id.aemeasurable
    have mE : MeasurableSet {q : (Curve × Curve) × Curve | q.2 ∈ G ∧ ste n q.2 = q.1} :=
      (measurable_snd mG).inter (measurableSet_eq_fun (mst.comp measurable_snd) measurable_fst)
    have h2 : ∀ᵐ q ∂(midL P).map (ste n) ⊗ₘ β, q.2 ∈ G ∧ ste n q.2 = q.1 := by
      rw [e]
      exact (ae_map_iff (mst.prodMk measurable_id).aemeasurable mE).2 (g1.mono fun x hx => ⟨hx, rfl⟩)
    exact ae_of_ae_map mst.aemeasurable (Measure.ae_ae_of_ae_compProd h2)
  let Λ : Kernel (Curve × Curve) (ℕ → Output) := K ∘ₖ β
  have iΛ : IsMarkovKernel Λ := by show IsMarkovKernel (K ∘ₖ β); infer_instance
  have h2 : ∀ᵐ x ∂midL P, TT (obsq twO (twO 0 z₀) (M + 1)) (K x) (Λ (ste n x)) ∧ ∀ᵐ f ∂(K x + Λ (ste n x)), f ∈ FineF := by
    filter_upwards [g1, h1] with x a1 a2
    refine ⟨mean_tt hs (a2.mono fun y hy => g2 x a1 y hy.1 (ste_rel (g3 x a1).1 (g3 y hy.1).1 hy.2.symm)), ?_⟩
    refine ae_add_measure_iff.2 ⟨(g3 x a1).2, ?_⟩
    show Λ (ste n x) FineFᶜ = 0
    rw [show Λ (ste n x) FineFᶜ = ∫⁻ y, K y FineFᶜ ∂β (ste n x) from Kernel.comp_apply' _ _ _ meas_fineF.compl]
    have a3 : (fun y => K y FineFᶜ) =ᵐ[β (ste n x)] fun _ => 0 := a2.mono fun y hy => (g3 y hy.1).2
    rw [lintegral_congr_ae a3, lintegral_zero]
  -- the kernels seen from the present
  have mn := now_aem hk hp hP
  have mq : Measurable fun a : Pst × Output => a.2.2 := measurable_snd.comp measurable_snd
  have iN : IsProbabilityMeasure (P.map (now k p)) := (Measure.isProbabilityMeasure_map_iff mn).2 hPp
  have e1 : (P.map (now k p)).map (fun a => a.2.2) = midL P := by
    rw [AEMeasurable.map_map_of_aemeasurable mq.aemeasurable mn]
    exact mid_old hP 1
  have h3 : ∀ᵐ a ∂P.map (now k p), TT (obsq twO (twO 0 z₀) (M + 1)) (K a.2.2) (Λ (ste n a.2.2)) ∧
      ∀ᵐ f ∂(K a.2.2 + Λ (ste n a.2.2)), f ∈ FineF := ae_of_ae_map mq.aemeasurable (e1.symm ▸ h2)
  let K1 : Kernel (Pst × Output) (ℕ → Output) := K.comap (fun a => a.2.2) mq
  let K2 : Kernel (Pst × Output) (ℕ → Output) := Λ.comap (fun a => ste n a.2.2) (mst.comp mq)
  have i1 : IsMarkovKernel K1 := Kernel.IsMarkovKernel.comap _ _
  have i2 : IsMarkovKernel K2 := Kernel.IsMarkovKernel.comap _ _
  obtain ⟨m, hm⟩ := tv_fibre hs (μ := P.map (now k p)) (κ := K1) (κ' := K2) (h3.mono fun a ha => ha.1) (S := FineF) (h3.mono fun a ha => ha.2)
    (R := NearF M) (fun _ _ h _ _ => nearF_mono h) (fun f hf g hg hr => nearF_of hf hg hr) hε
  refine ⟨Λ, iΛ, (m : ℝ) + 1, by positivity, fun H hH B hB hi => ?_⟩
  have h4 := hm B hB fun a f hf g hg hfg => hi a f g hf hg fun i hi => matO_mono (by positivity) hH (hfg i hi)
  have e2 : (P.map (now k p) ⊗ₘ K1) B = P {X | (now k p X, fut k p X) ∈ B} := by
    rw [(cl_apply (fu_now (z₀ := z₀) h.ver h.cl (M + 1)) hB).1]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [fine_ae hk hp hw hP] with X hX
    have e3 : fut k p X = fu k p (0 + 1) X := by
      funext i
      show ((X ((i : ℤ) + 1)).walks p k, X.old ((i : ℤ) + 2)) = ((X (0 + 1 + (i : ℤ))).walks p k, X.old (0 + 1 + (i : ℤ) + 1))
      rw [show (0 : ℤ) + 1 + i = i + 1 by ring, show (i : ℤ) + 1 + 1 = i + 2 by ring]
    show (now k p X, tru z₀ (M + 1) (fu k p (0 + 1) X)) ∈ B ↔ (now k p X, fut k p X) ∈ B
    rw [e3]
    refine hi _ _ _ (tru_fine h.fine _ (fine_fu hX _)) (fine_fu hX _) fun i hi => ?_
    rw [tru_of_le hi]; exact matO_refl _ _
  have e4 : (P.map (now k p) ⊗ₘ K2) B = ∫⁻ X, Λ (ste n (X.old 1)) (Prod.mk (now k p X) ⁻¹' B) ∂P := by
    rw [Measure.compProd_apply hB, lintegral_map' (Kernel.measurable_kernel_prodMk_left hB).aemeasurable mn]
    rfl
  unfold Measure.real at h4 ⊢
  rwa [e2, e4] at h4

end IGBlueprint.Lib.N12_2Fin
