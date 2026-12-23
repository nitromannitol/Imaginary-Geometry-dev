import IGBlueprint.Lib.N48_2FinSlc

/-!
# Node 48.2, step 14: conditional laws in the slices of a variable

Let `κ` be the conditional law of the point of the sample space given the variable `x`. A conditional law given a record which determines `x` holds
under `κ s` for almost every value `s` (`slice_ker`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal

namespace IGBlueprint.Lib.N48_2Fin.Prj
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {Ω X R T : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace T]
  {P : Measure Ω} [IsFiniteMeasure P] {x : Ω → X} {κ : X → Measure Ω}

/-- An almost sure property in the slices. -/
theorem slk_ae (h : Given P x id κ) (hX : StdAe (P.map x)) {p : X → Ω → Prop} (hp : ∀ᵐ ω ∂P, p (x ω) ω) :
    ∀ᵐ s ∂P.map x, ∀ᵐ ω ∂κ s, p s ω := N40_4Fin.trans_ae h (N26_1Fin.stdAe_std _) hX hp

/-- **A conditional law in the slices.** -/
theorem slice_ker (h : Given P x id κ) (hX : StdAe (P.map x)) [Nonempty T] [MeasurableSpace.CountablyGenerated R] [MeasurableSpace.CountablyGenerated T]
    {r : Ω → R} {F : Ω → T} {K : Kernel R T} [IsMarkovKernel K] (hG : Given P r F K) (hr : Recovers P r x) : ∀ᵐ s ∂P.map x, Given (κ s) r F K := by
  obtain ⟨L, hL, hκ, hm⟩ := N40_4Fin.exists_cl h
  have cl := N7_3Fin.cl_of_given hG (K := K) (ae_of_all _ fun _ => rfl)
  obtain ⟨-, f₀, hf₀, hfe⟩ := hr
  let r' := hG.1.mk r
  let F' := hG.2.1.mk F
  have hr' : Measurable r' := hG.1.measurable_mk
  have hF' : Measurable F' := hG.2.1.measurable_mk
  have er : ∀ᵐ ω ∂P, r ω = r' ω := hG.1.ae_eq_mk
  have eF : ∀ᵐ ω ∂P, F ω = F' ω := hG.2.1.ae_eq_mk
  have tr : ∀ {f : X × Ω → ℝ≥0∞}, Measurable f → ∫⁻ ω, f (x ω, ω) ∂P = ∫⁻ s, ∫⁻ ω, f (s, ω) ∂L s ∂P.map x := fun {f} hf => by
    rw [← Measure.lintegral_compProd hf, ← hm, lintegral_map' hf.aemeasurable (h.1.prodMk h.2.1)]; rfl
  let k₁ : Kernel X (R × T) := L.map fun ω => (r' ω, F' ω)
  let k₂ : Kernel X (R × T) := (L.map r') ⊗ₖ (K.comap Prod.snd measurable_snd)
  have hk₁ : ∀ (s : X) {f : R × T → ℝ≥0∞}, Measurable f → ∫⁻ w, f w ∂k₁ s = ∫⁻ ω, f (r' ω, F' ω) ∂L s := fun s f hf => by
    show ∫⁻ w, f w ∂(L.map _) s = _
    rw [Kernel.map_apply _ (hr'.prodMk hF'), lintegral_map hf (hr'.prodMk hF')]
  have hk₂ : ∀ (s : X) {f : R × T → ℝ≥0∞}, Measurable f → ∫⁻ w, f w ∂k₂ s = ∫⁻ ω, ∫⁻ t, f (r' ω, t) ∂K (r' ω) ∂L s := fun s f hf => by
    have hm : Measurable fun z => ∫⁻ t, f (z, t) ∂K z := hf.lintegral_kernel_prod_right'
    show ∫⁻ w, f w ∂((L.map r') ⊗ₖ (K.comap Prod.snd measurable_snd)) s = _
    rw [Kernel.lintegral_compProd _ _ _ hf]
    show ∫⁻ z, ∫⁻ t, f (z, t) ∂K z ∂(L.map r') s = _
    rw [Kernel.map_apply _ hr', lintegral_map hm hr']
  have : IsMarkovKernel k₁ := Kernel.IsMarkovKernel.map _ (hr'.prodMk hF')
  have : IsMarkovKernel (L.map r') := Kernel.IsMarkovKernel.map _ hr'
  have key : P.map x ⊗ₘ k₁ = P.map x ⊗ₘ k₂ := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hf]
    have m1 : Measurable fun p : X × Ω => f (p.1, (r' p.2, F' p.2)) :=
      hf.comp (measurable_fst.prodMk ((hr'.comp measurable_snd).prodMk (hF'.comp measurable_snd)))
    have m2 : Measurable fun q : X × R => ∫⁻ t, f (q.1, (q.2, t)) ∂(K.comap Prod.snd measurable_snd : Kernel (X × R) T) q :=
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_kernel_prod_right'
        (κ := (K.comap Prod.snd measurable_snd : Kernel (X × R) T)) (f := fun w : (X × R) × T => f (w.1.1, (w.1.2, w.2)))
    have m3 : Measurable fun p : X × Ω => ∫⁻ t, f (p.1, (r' p.2, t)) ∂K (r' p.2) := m2.comp (measurable_fst.prodMk (hr'.comp measurable_snd))
    have e1 : ∀ s, ∫⁻ w, f (s, w) ∂k₁ s = ∫⁻ ω, f (s, (r' ω, F' ω)) ∂L s := fun s => hk₁ s (hf.comp measurable_prodMk_left)
    have e2 : ∀ s, ∫⁻ w, f (s, w) ∂k₂ s = ∫⁻ ω, ∫⁻ t, f (s, (r' ω, t)) ∂K (r' ω) ∂L s := fun s => hk₂ s (hf.comp measurable_prodMk_left)
    simp_rw [e1, e2]
    rw [← tr m1, ← tr m3]
    have t1 := cl.test (fun w : R × T => f (f₀ w.1, (w.1, w.2))) (hf.comp ((hf₀.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd)))
    refine Eq.trans (lintegral_congr_ae ?_) (t1.trans (lintegral_congr_ae ?_))
    · filter_upwards [er, eF, hfe] with ω a b c
      show f (x ω, (r' ω, F' ω)) = f (f₀ (r ω), (r ω, F ω))
      rw [c, a, b]
    · filter_upwards [er, hfe] with ω a c
      show ∫⁻ t, f (f₀ (r ω), (r ω, t)) ∂K (r ω) = _
      rw [c, a]
  have a1 : ∀ᵐ s ∂P.map x, ∀ᵐ ω ∂κ s, r' ω = r ω ∧ F' ω = F ω :=
    slk_ae h hX (p := fun _ ω => r' ω = r ω ∧ F' ω = F ω) (by filter_upwards [er, eF] with ω a b using ⟨a.symm, b.symm⟩)
  filter_upwards [Kernel.ae_eq_of_compProd_eq key, a1, hκ] with s b1 b2 b3
  have h4 : Given (κ s) r' F' K := by
    rw [b3]
    refine (N7_3Fin.cl_of_map_eq hr'.aemeasurable hF'.aemeasurable (K := K) ?_).given
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (hr'.prodMk hF'), Measure.lintegral_compProd hf, lintegral_map hf.lintegral_kernel_prod_right' hr', ← hk₁ s hf, b1, hk₂ s hf]
  exact RMk.given_congr h4 (b2.mono fun ω h => h.1) (b2.mono fun ω h => h.2)

/-- The law of a variable with a constant conditional law. -/
theorem law_const {Ω X T : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → X} {F : Ω → T}
    {μ : Measure T} (h : Given P x F fun _ => μ) : P.map F = μ := by
  refine Measure.ext fun B hB => ?_
  have h1 := h.2.2.2.2 univ B MeasurableSet.univ hB
  rw [Measure.map_apply_of_aemeasurable h.2.1 hB]
  simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at h1
  exact h1

end IGBlueprint.Lib.N48_2Fin.Prj
