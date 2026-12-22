import IGBlueprint.Lib.N30_4FinCurGlue
import IGBlueprint.Lib.N30_4FinMix

/-!
# Node 30.4: two observations of a field, and the field far away

`joint`: the joint law of a coarse observation, a fine one, and the field, from the two conditional laws.
`decouple`: `glue` for two observations `R₁`, `R₂` of a field on a sample space which is almost standard.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin

variable {Ω X S Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- A property read off a map holds almost everywhere for the image law, on spaces which are almost standard. -/
theorem ae_map_std (hP : StdAe P) {f : Ω → X} (hf : AEMeasurable f P) (hP' : StdAe (P.map f)) {p : X → Prop}
    (h : ∀ᵐ x ∂P, p (f x)) : ∀ᵐ y ∂P.map f, p y := by
  have e : P.map f = P.map (hf.mk f) := Measure.map_congr hf.ae_eq_mk
  rw [e] at hP' ⊢
  refine ae_map_of_ae' hf.measurable_mk hP hP' ?_
  filter_upwards [h, hf.ae_eq_mk] with x h1 h2
  rwa [← h2]

/-- **The joint law** of a coarse observation, a fine one, and a third variable. -/
theorem joint [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace Z] [Nonempty Z] {R : Ω → X} {Y : Ω → S} {H : Ω → Z}
    (hR : AEMeasurable R P) (hY : AEMeasurable Y P) (hH : AEMeasurable H P) {ϖ : S → X} (hϖ : Measurable ϖ)
    (hϖR : ∀ᵐ x ∂P, ϖ (Y x) = R x) :
    P.map (fun x => (R x, Y x, H x)) =
      (P.map R) ⊗ₘ (condDistrib Y R P ⊗ₖ Kernel.prodMkLeft X (condDistrib H Y P)) := by
  have hRm : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hR).2 inferInstance
  have hYm : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  refine Measure.ext fun T hT => ?_
  have hT2 : MeasurableSet {q : S × Z | (ϖ q.1, q.1, q.2) ∈ T} :=
    ((hϖ.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd)) hT
  -- the law of the fine observation and the field
  have h1 : P.map (fun x => (R x, Y x, H x)) T = P.map (fun x => (Y x, H x)) {q | (ϖ q.1, q.1, q.2) ∈ T} := by
    rw [Measure.map_apply_of_aemeasurable (hR.prodMk (hY.prodMk hH)) hT, Measure.map_apply_of_aemeasurable (hY.prodMk hH) hT2]
    refine measure_congr ?_
    filter_upwards [hϖR] with x hx
    refine propext ?_
    show (R x, Y x, H x) ∈ T ↔ (ϖ (Y x), Y x, H x) ∈ T
    rw [hx]
  have hF : Measurable fun q : X × S => condDistrib H Y P q.2 {z | (q.1, q.2, z) ∈ T} :=
    Kernel.measurable_kernel_prodMk_left (κ := (condDistrib H Y P).comap Prod.snd measurable_snd)
      (t := {w : (X × S) × Z | (w.1.1, w.1.2, w.2) ∈ T})
      ((measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) hT)
  have hF' : Measurable fun y : S => condDistrib H Y P y {z | (ϖ y, y, z) ∈ T} :=
    hF.comp (hϖ.prodMk measurable_id)
  rw [h1, ← compProd_map_condDistrib hY hH, Measure.compProd_apply hT2]
  have h2 : ∫⁻ y, condDistrib H Y P y {z | (ϖ y, y, z) ∈ T} ∂P.map Y =
      ∫⁻ q, condDistrib H Y P q.2 {z | (q.1, q.2, z) ∈ T} ∂P.map fun x => (R x, Y x) := by
    rw [lintegral_map' hF'.aemeasurable hY, lintegral_map' hF.aemeasurable (hR.prodMk hY)]
    refine lintegral_congr_ae (hϖR.mono fun x hx => ?_)
    beta_reduce
    rw [hx]
  refine h2.trans ?_
  rw [← compProd_map_condDistrib hR hY, Measure.lintegral_compProd hF, Measure.compProd_apply hT]
  refine lintegral_congr fun a => ?_
  rw [Kernel.compProd_apply (measurable_prodMk_left hT)]
  rfl

/-- The coarse conditional law of the third variable is the mean of the fine one. -/
theorem given_bind [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace Z] [Nonempty Z] {R : Ω → X} {Y : Ω → S}
    {H : Ω → Z} (hR : AEMeasurable R P) (hY : AEMeasurable Y P) (hH : AEMeasurable H P) {ϖ : S → X} (hϖ : Measurable ϖ)
    (hϖR : ∀ᵐ x ∂P, ϖ (Y x) = R x) :
    Given P R H fun a => (condDistrib Y R P a).bind (condDistrib H Y P) := by
  have hRm : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hR).2 inferInstance
  let L : Kernel X Z := condDistrib H Y P ∘ₖ condDistrib Y R P
  have hL : (fun a => (condDistrib Y R P a).bind (condDistrib H Y P)) = L := funext fun a => rfl
  rw [hL]
  refine ⟨hR, hH, L.measurable.aemeasurable, ae_of_all _ fun x => inferInstance, fun A B hA hB => ?_⟩
  have h1 : P {ω | R ω ∈ A ∧ H ω ∈ B} = P.map (fun x => (R x, Y x, H x)) (A ×ˢ (univ ×ˢ B)) := by
    rw [Measure.map_apply_of_aemeasurable (hR.prodMk (hY.prodMk hH)) (hA.prod (MeasurableSet.univ.prod hB))]
    congr 1
    ext x
    simp
  rw [h1, joint hR hY hH hϖ hϖR, Measure.compProd_apply_prod hA (MeasurableSet.univ.prod hB)]
  have h2 : ∀ a, (condDistrib Y R P ⊗ₖ Kernel.prodMkLeft X (condDistrib H Y P)) a (univ ×ˢ B) = L a B := fun a => by
    rw [Kernel.compProd_apply_prod MeasurableSet.univ hB, Kernel.comp_apply' _ _ _ hB, Measure.restrict_univ]
    rfl
  simp_rw [h2]
  rw [← lintegral_indicator hA, lintegral_map' ((L.measurable_coe hB).indicator hA).aemeasurable hR,
    ← lintegral_indicator₀ (hR.nullMeasurableSet_preimage hA)]
  rfl

variable {U : Window}

/-- The characters of the field in the fibres of an observation. -/
def Chr (P : Measure Ω) (R : Ω → X) (H : Ω → Fld U) (M : X → Fld U) (W : X → Window) : Prop :=
  ∀ K : X → Measure (Fld U), Given P R H K → ∀ᵐ x ∂P, ∀ φ : Test U,
    ∫ h, cis (h φ) ∂K (R x) = charGaussian (M (R x) φ) (greenCov (points (W (R x))) φ φ)

/-- **Two observations of a field against the field far away.** The first observation `R₁` is read from the second `R₂`, and
the second changes the open set only inside a ball. An event which has probability zero whenever the far field is replaced
by a function of the first observation has probability zero. -/
theorem decouple (hR : RingAc) (hL : OwnLocal) {c : ℂ} {s₀ s t : ℝ} (h01 : s₀ < s) (h12 : s < t) {B O : Window}
    (hB : B ≤ U) (hO : O ≤ U) (hBs : points B ⊆ Metric.closedBall c s) (hBb : points U ∩ Metric.ball c s ⊆ points B)
    (hOt : Disjoint (points O) (Metric.ball c t)) (hP : StdAe P) {X₁ X₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {R₁ : Ω → X₁} {R₂ : Ω → X₂} (h1 : AEMeasurable R₁ P) (h2 : AEMeasurable R₂ P) (hs1 : StdAe (P.map R₁))
    (hs2 : StdAe (P.map R₂)) {ϖ : X₂ → X₁} (hϖ : Measurable ϖ) (hϖR : ∀ᵐ x ∂P, ϖ (R₂ x) = R₁ x) {H : Ω → Fld U}
    (hH : AEMeasurable H P) {W₁ : X₁ → Window} {M₁ : X₁ → Fld U} {W₂ : X₂ → Window} {M₂ : X₂ → Fld U}
    (hc1 : Chr P R₁ H M₁ W₁) (hc2 : Chr P R₂ H M₂ W₂)
    (hw1 : ∀ᵐ x ∂P, W₁ (R₁ x) ≤ U ∧ LQGMetric.ZBAdmissible (W₁ (R₁ x)) ∧ HarmonicDist (M₁ (R₁ x)) (points (W₁ (R₁ x))))
    (hw2 : ∀ᵐ x ∂P, W₂ (R₂ x) ≤ W₁ (R₁ x) ∧ LQGMetric.ZBAdmissible (W₂ (R₂ x)) ∧
      points (W₁ (R₁ x)) \ Metric.closedBall c s₀ ⊆ points (W₂ (R₂ x)) ∧ HarmonicDist (M₂ (R₂ x)) (points (W₂ (R₂ x))))
    {A : Set (X₂ × Fld B × Fld O)} (hA : MeasurableSet A)
    (h : ∀ g : X₁ → Fld O, Measurable g → ∀ᵐ x ∂P, (R₂ x, restrictField B (H x), g (R₁ x)) ∉ A) :
    ∀ᵐ x ∂P, (R₂ x, restrictField B (H x), restrictField O (H x)) ∉ A := by
  have hrB : Measurable (restrictField (U := U) B) := N2_3R.measurable_restrictField hB
  have hrO : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hO
  have hP1 : IsProbabilityMeasure (P.map R₁) := (Measure.isProbabilityMeasure_map_iff h1).2 inferInstance
  have hP2 : IsProbabilityMeasure (P.map R₂) := (Measure.isProbabilityMeasure_map_iff h2).2 inferInstance
  obtain ⟨S, _, _, k, l, hk, hl, hlk⟩ := id hs2
  have hS : Nonempty S := by
    obtain ⟨x, -⟩ := hlk.exists
    exact ⟨k x⟩
  let Y : Ω → S := fun x => k (R₂ x)
  have hY : AEMeasurable Y P := hk.comp_aemeasurable h2
  have hlY : ∀ᵐ x ∂P, l (Y x) = R₂ x := ae_of_ae_map h2 hlk
  have hϖl : ∀ᵐ x ∂P, ϖ (l (Y x)) = R₁ x := by
    filter_upwards [hlY, hϖR] with x a1 a2
    rw [a1, a2]
  set K := condDistrib Y R₁ P with hK
  set κ := condDistrib H Y P with hκ
  have hstdY : StdAe (P.map Y) := ⟨S, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have hJ := joint h1 hY hH (hϖ.comp hl) hϖl
  -- the fibres
  have hF : ∀ᵐ a ∂P.map R₁, Fibre c s₀ (K a) κ (W₁ a) (M₁ a) (fun f => W₂ (l f)) (fun f => M₂ (l f)) := by
    have hG2 : Given P R₂ H fun y => κ (k y) := by
      have hg := given_cond hY hH
      refine ⟨h2, hH, (κ.measurable.comp hk).aemeasurable, ae_of_all _ fun x => inferInstance, fun A' B' hA' hB' => ?_⟩
      have e1 := hg.2.2.2.2 (l ⁻¹' A') B' (hl hA') hB'
      have e2 : P {ω | R₂ ω ∈ A' ∧ H ω ∈ B'} = P {ω | Y ω ∈ l ⁻¹' A' ∧ H ω ∈ B'} := by
        refine measure_congr (hlY.mono fun x hx => propext ?_)
        show R₂ x ∈ A' ∧ _ ↔ l (Y x) ∈ A' ∧ _
        rw [hx]
      have e3 : Y ⁻¹' (l ⁻¹' A') =ᵐ[P] R₂ ⁻¹' A' := hlY.mono fun x hx => propext (by
        show l (Y x) ∈ A' ↔ R₂ x ∈ A'
        rw [hx])
      rw [e2, e1, Measure.restrict_congr_set e3]
    let p : X₁ × S → Prop := fun q => W₂ (l q.2) ≤ W₁ q.1 ∧ LQGMetric.ZBAdmissible (W₂ (l q.2)) ∧
      points (W₁ q.1) \ Metric.closedBall c s₀ ⊆ points (W₂ (l q.2)) ∧ HarmonicDist (M₂ (l q.2)) (points (W₂ (l q.2))) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂κ q.2 = charGaussian (M₂ (l q.2) φ) (greenCov (points (W₂ (l q.2))) φ φ)
    have hobs : ∀ᵐ x ∂P, p (R₁ x, Y x) := by
      filter_upwards [hw2, hc2 _ hG2, hlY] with x a1 a2 a3
      show W₂ (l (Y x)) ≤ _ ∧ _
      simp only [a3]
      exact ⟨a1.1, a1.2.1, a1.2.2.1, a1.2.2.2, a2⟩
    have hstd12 : StdAe (P.map fun x => (R₁ x, Y x)) := by
      obtain ⟨S₁, _, _, k₁, l₁, hk₁, hl₁, hlk₁⟩ := hs1
      refine ⟨S₁ × S, inferInstance, inferInstance, Prod.map k₁ id, Prod.map l₁ id, hk₁.prodMap measurable_id,
        hl₁.prodMap measurable_id, ?_⟩
      have e : (P.map fun x => (R₁ x, Y x)).map Prod.fst = P.map R₁ := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (h1.prodMk hY)]; rfl
      rw [← e] at hlk₁
      exact (ae_of_ae_map measurable_fst.aemeasurable hlk₁).mono fun q hq => Prod.ext hq rfl
    have h3 := ae_map_std (p := p) hP (h1.prodMk hY) hstd12 hobs
    rw [← compProd_map_condDistrib h1 hY] at h3
    have h4 := Measure.ae_ae_of_ae_compProd h3
    have h5 : ∀ᵐ a ∂P.map R₁, W₁ a ≤ U ∧ LQGMetric.ZBAdmissible (W₁ a) ∧ HarmonicDist (M₁ a) (points (W₁ a)) ∧
        ∀ φ : Test U, ∫ h, cis (h φ) ∂(K a).bind κ = charGaussian (M₁ a φ) (greenCov (points (W₁ a)) φ φ) := by
      refine ae_map_std hP h1 hs1 ?_
      filter_upwards [hw1, hc1 _ (given_bind h1 hY hH (hϖ.comp hl) hϖl)] with x a1 a2
      exact ⟨a1.1, a1.2.1, a1.2.2, a2⟩
    filter_upwards [h4, h5] with a a1 a2
    exact ⟨a2.1, a2.2.1, a2.2.2.1, a2.2.2.2, a1⟩
  have hA' : MeasurableSet {q : S × Fld B × Fld O | (l q.1, q.2.1, q.2.2) ∈ A} :=
    ((hl.comp measurable_fst).prodMk (measurable_snd.fst.prodMk measurable_snd.snd)) hA
  have hLe : ∀ a, (K ⊗ₖ Kernel.prodMkLeft X₁ κ) a = K a ⊗ₘ κ := fun a => by
    refine Measure.ext fun T hT => ?_
    rw [Kernel.compProd_apply hT, Measure.compProd_apply hT]
    rfl
  -- events of the coarse observation, the fine one and the field
  have key : ∀ {T : Set (X₁ × S × Fld U)}, MeasurableSet T →
      ((∀ᵐ x ∂P, (R₁ x, Y x, H x) ∉ T) ↔ ∀ᵐ a ∂P.map R₁, ∀ᵐ z ∂(K a ⊗ₘ κ), (a, z.1, z.2) ∉ T) := fun {T} hT => by
    have e1 : (∀ᵐ q ∂P.map (fun x => (R₁ x, Y x, H x)), q ∉ T) ↔ ∀ᵐ x ∂P, (R₁ x, Y x, H x) ∉ T :=
      ae_map_iff (h1.prodMk (hY.prodMk hH)) hT.compl
    rw [← e1, hJ, Measure.ae_compProd_iff hT.compl]
    refine eventually_congr (Eventually.of_forall fun a => ?_)
    rw [hLe a]
  have h6 := glue hR hL h01 h12 hB hO hBs hBb hOt hF hA' fun g hg => by
    have hT : MeasurableSet {q : X₁ × S × Fld U | (l q.2.1, restrictField B q.2.2, g q.1) ∈ A} :=
      ((hl.comp measurable_snd.fst).prodMk ((hrB.comp measurable_snd.snd).prodMk (hg.comp measurable_fst))) hA
    refine (key hT).1 ?_
    filter_upwards [h g hg, hlY] with x a1 a2
    show (l (Y x), restrictField B (H x), g (R₁ x)) ∉ A
    rwa [a2]
  have hT : MeasurableSet {q : X₁ × S × Fld U | (l q.2.1, restrictField B q.2.2, restrictField O q.2.2) ∈ A} :=
    ((hl.comp measurable_snd.fst).prodMk ((hrB.comp measurable_snd.snd).prodMk (hrO.comp measurable_snd.snd))) hA
  filter_upwards [(key hT).2 h6, hlY] with x a1 a2
  rw [← a2]
  exact a1

end IGBlueprint.Lib.N30_4Fin
