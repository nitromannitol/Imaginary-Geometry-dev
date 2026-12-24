import IGBlueprint.Lib.N48_2FinMrk
import IGBlueprint.Lib.N40_4FinTlt

/-!
# Node 48.2: slices

A field `g` of law `μ` is independent of the data `x`. A conditional law given `x` and a function of `(x, g)` then holds in the slice of almost every
value of `x` (`slice`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)

section
variable {Ω X Y Z T : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z]
  [MeasurableSpace T] {P : Measure Ω} [IsFiniteMeasure P] {x : Ω → X} {g : Ω → Y} {μ : Measure Y} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **A function of the data and the field has a measurable version in almost every slice.** -/
theorem slice_meas (h : Given P x g fun _ => μ) (hP : StdAe P) (hX : StdAe (P.map x)) [Nonempty Z] {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    {a : Z → S} {b : S → Z} (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y) {Z₂ : X → Y → Z}
    (hZ : AEMeasurable (fun ω => Z₂ (x ω) (g ω)) P) : ∃ Z₃ : X × Y → Z, Measurable Z₃ ∧ (∀ᵐ ω ∂P, Z₃ (x ω, g ω) = Z₂ (x ω) (g ω)) ∧
      ∀ᵐ s ∂P.map x, ∀ᵐ y ∂μ, Z₃ (s, y) = Z₂ s y := by
  obtain ⟨S', _, _, c, d, hc, hd, hdc⟩ := id hX
  have h1 : AEMeasurable (fun ω => (c (x ω), g ω)) P := (hc.comp_aemeasurable h.1).prodMk h.2.1
  obtain ⟨-, f, hf, hfe⟩ := N32_3Fin.recovers_inj ha hb hba hP h1 hZ (D := {ω | d (c (x ω)) = x ω}) (ae_of_ae_map h.1 hdc) (by
    intro u hu v hv huv
    obtain ⟨e1, e2⟩ := Prod.mk.inj huv
    have e3 : x u = x v := by rw [← hu, e1, hv]
    show Z₂ (x u) (g u) = Z₂ (x v) (g v)
    rw [e3, e2])
  refine ⟨fun p => f (c p.1, p.2), hf.comp ((hc.comp measurable_fst).prodMk measurable_snd), hfe, ?_⟩
  exact N40_4Fin.trans_ae h hP hX (q := fun s y => f (c s, y) = Z₂ s y) hfe

/-- **The conditional law in a slice.** -/
theorem slice (h : Given P x g fun _ => μ) (hP : StdAe P) (hX : StdAe (P.map x)) [Nonempty Z] [Nonempty T] {S S' : Type} [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSpace S'] [StandardBorelSpace S'] {a : Z → S} {b : S → Z} (ha : Measurable a) (hb : Measurable b)
    (hba : ∀ y, b (a y) = y) {a' : T → S'} {b' : S' → T} (ha' : Measurable a') (hb' : Measurable b') (hba' : ∀ y, b' (a' y) = y)
    [MeasurableSpace.CountablyGenerated Z] [MeasurableSpace.CountablyGenerated T] {Z₂ : X → Y → Z} {F₂ : X → Y → T} {κ : Z → Measure T}
    (hκ : Measurable κ) (hκp : ∀ z, IsProbabilityMeasure (κ z))
    (hG : Given P (fun ω => (x ω, Z₂ (x ω) (g ω))) (fun ω => F₂ (x ω) (g ω)) fun z => κ z.2) :
    ∀ᵐ s ∂P.map x, Given μ (Z₂ s) (F₂ s) κ := by
  obtain ⟨Z₃, z1, z2, z3⟩ := slice_meas h hP hX ha hb hba (measurable_snd.comp_aemeasurable hG.1)
  obtain ⟨F₃, f1, f2, f3⟩ := slice_meas h hP hX ha' hb' hba' hG.2.1
  have hG₂ : Given P (fun ω => (x ω, Z₃ (x ω, g ω))) (fun ω => F₃ (x ω, g ω)) fun z => κ z.2 :=
    RMk.given_congr hG (z2.mono fun ω h => Prod.ext rfl h.symm) (f2.mono fun ω h => h.symm)
  let k : Kernel Z T := ⟨κ, hκ⟩
  have : IsMarkovKernel k := ⟨hκp⟩
  have cl := N7_3Fin.cl_of_given hG₂ (K := k.comap Prod.snd measurable_snd) (ae_of_all _ fun ω => rfl)
  have hp := N36_2Fin.Fie.given_prod h
  have tr : ∀ {f : X × Y → ℝ≥0∞}, Measurable f → ∫⁻ ω, f (x ω, g ω) ∂P = ∫⁻ s, ∫⁻ y, f (s, y) ∂μ ∂P.map x := fun {f} hf => by
    rw [← lintegral_prod _ hf.aemeasurable, ← hp, lintegral_map' hf.aemeasurable (h.1.prodMk h.2.1)]
  let j : Kernel X (X × Y) := Kernel.id ×ₖ Kernel.const X μ
  have hj : ∀ (s : X) {f : X × Y → ℝ≥0∞}, Measurable f → ∫⁻ p, f p ∂j s = ∫⁻ y, f (s, y) ∂μ := fun s f hf => by
    show ∫⁻ p, f p ∂(Kernel.id ×ₖ Kernel.const X μ) s = _
    rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, lintegral_prod _ hf.aemeasurable, lintegral_dirac' _ hf.lintegral_prod_right']
  let k₁ : Kernel X (Z × T) := j.map fun p => (Z₃ p, F₃ p)
  let k₂ : Kernel X (Z × T) := (j.map Z₃) ⊗ₖ (k.comap Prod.snd measurable_snd)
  have hk₁ : ∀ (s : X) {f : Z × T → ℝ≥0∞}, Measurable f → ∫⁻ w, f w ∂k₁ s = ∫⁻ y, f (Z₃ (s, y), F₃ (s, y)) ∂μ := fun s f hf => by
    show ∫⁻ w, f w ∂(j.map _) s = _
    rw [Kernel.map_apply _ (z1.prodMk f1), lintegral_map hf (z1.prodMk f1)]
    exact hj s (hf.comp (z1.prodMk f1))
  have hk₂ : ∀ (s : X) {f : Z × T → ℝ≥0∞}, Measurable f → ∫⁻ w, f w ∂k₂ s = ∫⁻ y, ∫⁻ t, f (Z₃ (s, y), t) ∂k (Z₃ (s, y)) ∂μ := fun s f hf => by
    have hm : Measurable fun z => ∫⁻ t, f (z, t) ∂k z := hf.lintegral_kernel_prod_right'
    show ∫⁻ w, f w ∂((j.map Z₃) ⊗ₖ (k.comap Prod.snd measurable_snd)) s = _
    rw [Kernel.lintegral_compProd _ _ _ hf]
    show ∫⁻ z, ∫⁻ t, f (z, t) ∂k z ∂(j.map Z₃) s = _
    rw [Kernel.map_apply _ z1, lintegral_map hm z1]
    exact hj s (hm.comp z1)
  have : IsMarkovKernel k₁ := Kernel.IsMarkovKernel.map _ (z1.prodMk f1)
  have : IsMarkovKernel (j.map Z₃) := Kernel.IsMarkovKernel.map _ z1
  have key : P.map x ⊗ₘ k₁ = P.map x ⊗ₘ k₂ := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hf]
    have m1 : Measurable fun p : X × Y => f (p.1, (Z₃ p, F₃ p)) := hf.comp (measurable_fst.prodMk (z1.prodMk f1))
    have m2 : Measurable fun q : X × Z => ∫⁻ t, f (q.1, (q.2, t)) ∂(k.comap Prod.snd measurable_snd : Kernel (X × Z) T) q :=
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_kernel_prod_right'
        (κ := (k.comap Prod.snd measurable_snd : Kernel (X × Z) T)) (f := fun w : (X × Z) × T => f (w.1.1, (w.1.2, w.2)))
    have m3 : Measurable fun p : X × Y => ∫⁻ t, f (p.1, (Z₃ p, t)) ∂k (Z₃ p) := m2.comp (measurable_fst.prodMk z1)
    have e1 : ∀ s, ∫⁻ w, f (s, w) ∂k₁ s = ∫⁻ y, f (s, (Z₃ (s, y), F₃ (s, y))) ∂μ := fun s => hk₁ s (hf.comp measurable_prodMk_left)
    have e2 : ∀ s, ∫⁻ w, f (s, w) ∂k₂ s = ∫⁻ y, ∫⁻ t, f (s, (Z₃ (s, y), t)) ∂k (Z₃ (s, y)) ∂μ := fun s => hk₂ s (hf.comp measurable_prodMk_left)
    simp_rw [e1, e2]
    rw [← tr m1, ← tr m3]
    exact cl.test (fun w => f (w.1.1, (w.1.2, w.2)))
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  filter_upwards [Kernel.ae_eq_of_compProd_eq key, z3, f3] with s a1 a2 a3
  refine RMk.given_congr (F := fun y => Z₃ (s, y)) (G := fun y => F₃ (s, y)) ?_ a2 a3
  have n1 : Measurable fun y => Z₃ (s, y) := z1.comp measurable_prodMk_left
  have n2 : Measurable fun y => F₃ (s, y) := f1.comp measurable_prodMk_left
  refine ⟨n1.aemeasurable, n2.aemeasurable, hκ.aemeasurable, ae_of_all _ hκp, fun A B hA hB => ?_⟩
  have h1 := congrArg (fun ρ : Measure (Z × T) => ∫⁻ w, (A ×ˢ B).indicator 1 w ∂ρ) a1
  have h2 := (hk₁ s (measurable_one.indicator (hA.prod hB))).symm.trans (h1.trans (hk₂ s (measurable_one.indicator (hA.prod hB))))
  have h3 : ∀ y, (A ×ˢ B).indicator (1 : Z × T → ℝ≥0∞) (Z₃ (s, y), F₃ (s, y)) = {y | Z₃ (s, y) ∈ A ∧ F₃ (s, y) ∈ B}.indicator 1 y := fun y => rfl
  have h4 : ∀ y, ∫⁻ t, (A ×ˢ B).indicator (1 : Z × T → ℝ≥0∞) (Z₃ (s, y), t) ∂k (Z₃ (s, y)) =
      ((fun y => Z₃ (s, y)) ⁻¹' A).indicator (fun y => κ (Z₃ (s, y)) B) y := fun y => by
    by_cases hy : Z₃ (s, y) ∈ A
    · rw [indicator_of_mem (show y ∈ (fun y => Z₃ (s, y)) ⁻¹' A from hy), ← lintegral_indicator_one hB]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ B
      · rw [indicator_of_mem ht, indicator_of_mem (show (Z₃ (s, y), t) ∈ A ×ˢ B from ⟨hy, ht⟩)]; rfl
      · rw [indicator_of_notMem ht, indicator_of_notMem fun h => ht h.2]
    · rw [indicator_of_notMem (show y ∉ (fun y => Z₃ (s, y)) ⁻¹' A from hy)]
      refine (lintegral_congr fun t => ?_).trans lintegral_zero
      rw [indicator_of_notMem fun h => hy h.1]
  simp_rw [h3, h4] at h2
  rw [lintegral_indicator_one (show MeasurableSet {y | Z₃ (s, y) ∈ A ∧ F₃ (s, y) ∈ B} from (n1 hA).inter (n2 hB)), lintegral_indicator (n1 hA)] at h2
  exact h2
end
end IGBlueprint.Lib.N48_2Fin
