import IGBlueprint.Lib.N30_4FinCurDefs
import IGBlueprint.Lib.N22_1FinRsQ

/-!
# Node 30.4: the own past and the field near its tip against the field far away

`fibre_null`: in one fibre, a null set for the independent copy of the far field is null for the far field itself.
`glue`: hence an event which has probability zero whenever the far field is replaced by a measurable function of the first
observation has probability zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin

variable {U : Window}

/-- What is assumed in one fibre: the field has a Green form, and the observation only changes it inside a ball. -/
structure Fibre (c : ℂ) (s₀ : ℝ) {E : Type} [MeasurableSpace E] (ν : Measure E) (κ : Kernel E (Fld U)) (W : Window)
    (M₀ : Fld U) (A : E → Window) (M : E → Fld U) : Prop where
  le : W ≤ U
  adm : LQGMetric.ZBAdmissible W
  harm : HarmonicDist M₀ (points W)
  char : ∀ φ : Test U, ∫ h, cis (h φ) ∂(ν.bind κ) = charGaussian (M₀ φ) (greenCov (points W) φ φ)
  obs : ∀ᵐ f ∂ν, A f ≤ W ∧ LQGMetric.ZBAdmissible (A f) ∧ points W \ Metric.closedBall c s₀ ⊆ points (A f) ∧
    HarmonicDist (M f) (points (A f)) ∧
    ∀ φ : Test U, ∫ h, cis (h φ) ∂κ f = charGaussian (M f φ) (greenCov (points (A f)) φ φ)

/-- **One fibre.** -/
theorem fibre_null (hR : RingAc) (hL : OwnLocal) {c : ℂ} {s₀ s t : ℝ} (h01 : s₀ < s) (h12 : s < t) {B O : Window}
    (hB : B ≤ U) (hO : O ≤ U) (hBs : points B ⊆ Metric.closedBall c s) (hBb : points U ∩ Metric.ball c s ⊆ points B)
    (hOt : Disjoint (points O) (Metric.ball c t)) {E : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {ν : Measure E} [IsProbabilityMeasure ν] {κ : Kernel E (Fld U)} [IsMarkovKernel κ] {W : Window} {M₀ : Fld U}
    {A : E → Window} {M : E → Fld U} (H : Fibre c s₀ ν κ W M₀ A M) {S : Set (E × Fld B × Fld O)} (hS : MeasurableSet S)
    (h : ∀ᵐ o ∂((ν.bind κ).map (restrictField O)), ∀ᵐ x ∂(ν ⊗ₘ κ), (x.1, restrictField B x.2, o) ∉ S) :
    ∀ᵐ x ∂(ν ⊗ₘ κ), (x.1, restrictField B x.2, restrictField O x.2) ∉ S := by
  have hrB : Measurable (restrictField (U := U) B) := N2_3R.measurable_restrictField hB
  have hrO : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hO
  set μ := ν.bind κ with hμ
  have hμP : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  obtain ⟨κ', hκ', hJ⟩ := hL U W M₀ E ν κ M A c s₀ s B hB H.le H.adm H.harm H.char H.obs h01 hBb
  have hac := hR U W M₀ μ hμP H.le H.adm H.char c s t h12 B O hB hO hBs hOt
  have key : ∀ {T : Set (E × Fld U)}, MeasurableSet T →
      ((∀ᵐ x ∂(ν ⊗ₘ κ), x ∉ T) ↔ ∀ᵐ h ∂μ, ∀ᵐ f ∂κ' (restrictField B h), (f, h) ∉ T) := fun {T} hT => by
    have hT' : MeasurableSet {y : Fld U × E | (y.2, y.1) ∉ T} := (measurable_snd.prodMk measurable_fst hT).compl
    have h1 : (∀ᵐ y ∂(ν ⊗ₘ κ).map Prod.swap, (y.2, y.1) ∉ T) ↔ ∀ᵐ x ∂(ν ⊗ₘ κ), x ∉ T :=
      ae_map_iff measurable_swap.aemeasurable hT'
    rw [← h1, hJ, Measure.ae_compProd_iff hT']
    rfl
  -- the event for a fixed far field
  let G : Fld B → Fld O → Prop := fun b o => ∀ᵐ f ∂κ' b, (f, b, o) ∉ S
  have hG : MeasurableSet {q : Fld B × Fld O | G q.1 q.2} := by
    have h1 : MeasurableSet {q : (Fld B × Fld O) × E | (q.2, q.1.1, q.1.2) ∈ S} :=
      (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd)) hS
    have h2 := Kernel.measurable_kernel_prodMk_left (κ := κ'.comap Prod.fst measurable_fst) h1
    convert h2 (measurableSet_singleton 0) using 1
    ext q
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, G, ae_iff, not_not]
    rfl
  have h1 : ∀ᵐ o ∂μ.map (restrictField O), ∀ᵐ b ∂μ.map (restrictField B), G b o := by
    filter_upwards [h] with o ho
    have hSo : MeasurableSet {x : E × Fld U | (x.1, restrictField B x.2, o) ∈ S} :=
      (measurable_fst.prodMk ((hrB.comp measurable_snd).prodMk measurable_const)) hS
    have h2 := (key hSo).1 ho
    have hGo : MeasurableSet {b | G b o} := (measurable_id.prodMk measurable_const) hG
    exact (ae_map_iff hrB.aemeasurable hGo).2 h2
  have h2 : ∀ᵐ q ∂(μ.map (restrictField B)).prod (μ.map (restrictField O)), G q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae hG).2 (Measure.ae_ae_comm hG |>.2 h1)
  have h3 := (ae_map_iff (hrB.prodMk hrO).aemeasurable hG).1 (hac.ae_le h2)
  have hSS : MeasurableSet {x : E × Fld U | (x.1, restrictField B x.2, restrictField O x.2) ∈ S} :=
    (measurable_fst.prodMk ((hrB.comp measurable_snd).prodMk (hrO.comp measurable_snd))) hS
  exact (key hSS).2 h3

/-- **The own past against the far field.** If an event has probability zero whenever the far field is replaced by a function
of the first observation `a`, then it has probability zero. -/
theorem glue (hR : RingAc) (hL : OwnLocal) {c : ℂ} {s₀ s t : ℝ} (h01 : s₀ < s) (h12 : s < t) {B O : Window}
    (hB : B ≤ U) (hO : O ≤ U) (hBs : points B ⊆ Metric.closedBall c s) (hBb : points U ∩ Metric.ball c s ⊆ points B)
    (hOt : Disjoint (points O) (Metric.ball c t)) {E₁ E₂ : Type} [MeasurableSpace E₁] [MeasurableSpace E₂]
    [StandardBorelSpace E₂] [Nonempty E₂] {ν₁ : Measure E₁} [IsProbabilityMeasure ν₁] {K : Kernel E₁ E₂} [IsMarkovKernel K]
    {κ : Kernel E₂ (Fld U)} [IsMarkovKernel κ] {W : E₁ → Window} {M₀ : E₁ → Fld U} {A : E₂ → Window} {M : E₂ → Fld U}
    (H : ∀ᵐ a ∂ν₁, Fibre c s₀ (K a) κ (W a) (M₀ a) A M) {S : Set (E₂ × Fld B × Fld O)} (hS : MeasurableSet S)
    (h : ∀ g : E₁ → Fld O, Measurable g → ∀ᵐ a ∂ν₁, ∀ᵐ x ∂(K a ⊗ₘ κ), (x.1, restrictField B x.2, g a) ∉ S) :
    ∀ᵐ a ∂ν₁, ∀ᵐ x ∂(K a ⊗ₘ κ), (x.1, restrictField B x.2, restrictField O x.2) ∉ S := by
  have hrB : Measurable (restrictField (U := U) B) := N2_3R.measurable_restrictField hB
  have hrO : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hO
  let R : Kernel E₁ (Fld O) := (κ ∘ₖ K).map (restrictField O)
  have hRm : IsMarkovKernel R := Kernel.IsMarkovKernel.map _ hrO
  obtain ⟨φ, hφ, hφR⟩ := Kernel.exists_measurable_map_eq_unitInterval R
  have h1 : ∀ᵐ u ∂(volume : Measure I), ∀ᵐ a ∂ν₁, ∀ᵐ x ∂(K a ⊗ₘ κ), (x.1, restrictField B x.2, φ a u) ∉ S :=
    ae_of_all _ fun u => h (fun a => φ a u) (hφ.comp (measurable_id.prodMk measurable_const))
  -- the event is measurable
  have hm : MeasurableSet {q : I × E₁ | ∀ᵐ x ∂(K q.2 ⊗ₘ κ), (x.1, restrictField B x.2, φ q.2 q.1) ∉ S} := by
    let L : Kernel E₁ (E₂ × Fld U) := K ⊗ₖ (Kernel.prodMkLeft E₁ κ)
    have hLe : ∀ a, L a = K a ⊗ₘ κ := fun a => by
      refine Measure.ext fun T hT => ?_
      rw [Kernel.compProd_apply hT, Measure.compProd_apply hT]
      rfl
    have h2 : MeasurableSet {q : (I × E₁) × (E₂ × Fld U) | (q.2.1, restrictField B q.2.2, φ q.1.2 q.1.1) ∈ S} :=
      (measurable_snd.fst.prodMk ((hrB.comp measurable_snd.snd).prodMk
        (hφ.comp (measurable_fst.snd.prodMk measurable_fst.fst)))) hS
    have h3 := Kernel.measurable_kernel_prodMk_left (κ := L.comap Prod.snd measurable_snd) h2
    convert h3 (measurableSet_singleton 0) using 1
    ext q
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff, not_not, Kernel.comap_apply, hLe]
    rfl
  have h2 : ∀ᵐ a ∂ν₁, ∀ᵐ u ∂(volume : Measure I), ∀ᵐ x ∂(K a ⊗ₘ κ), (x.1, restrictField B x.2, φ a u) ∉ S :=
    (Measure.ae_ae_comm hm).1 h1
  filter_upwards [H, h2] with a ha h3
  refine fibre_null hR hL h01 h12 hB hO hBs hBb hOt ha hS ?_
  have e : ((K a).bind κ).map (restrictField O) = volume.map (φ a) := by
    rw [hφR a, Kernel.map_apply _ hrO, Kernel.comp_apply]
  rw [e]
  have hN : MeasurableSet {o : Fld O | ∀ᵐ x ∂(K a ⊗ₘ κ), (x.1, restrictField B x.2, o) ∉ S} := by
    have h4 : MeasurableSet {q : Fld O × (E₂ × Fld U) | (q.2.1, restrictField B q.2.2, q.1) ∈ S} :=
      (measurable_snd.fst.prodMk ((hrB.comp measurable_snd.snd).prodMk measurable_fst)) hS
    have h5 := measurable_measure_prodMk_left (ν := K a ⊗ₘ κ) h4
    convert h5 (measurableSet_singleton 0) using 1
    ext q
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff, not_not]
    rfl
  exact (ae_map_iff (hφ.comp (measurable_const.prodMk measurable_id)).aemeasurable hN).2 h3

end IGBlueprint.Lib.N30_4Fin
