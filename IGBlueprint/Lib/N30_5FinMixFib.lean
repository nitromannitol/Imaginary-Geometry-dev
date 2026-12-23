import IGBlueprint.Lib.N30_4FinCurDec
import IGBlueprint.Lib.N30_4FinOwL
import IGBlueprint.Lib.N30_4FinRing
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Node 30.5, `Dec`: the complete rays against the field near the seeds

`fibre_out`: a field with a Green form is observed by a variable which, on an event, only changes the open set in a far region.
Then on this event a null set for an independent copy of the variable is null for the variable itself, together with the field in
the near region. `resample`: the same for almost every value of a first observation. `kernel_ac`: the conditional law given an
observation with marks in a countable set has a density with respect to the conditional law given the observation without marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5FinMix
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_4Fin

/-- A near window `O`, a far region `T`, and a window `B` around `T`, separated by two cutoffs. -/
structure Sep (U B O : Window) (T : Set ℂ) : Prop where
  hB : B ≤ U
  hO : O ≤ U
  closed : IsClosed T
  near : ∃ ψ : ℂ → ℝ, smooth ψ ∧ HasCompactSupport (fderiv ℝ ψ) ∧ EqOn ψ 1 (points B) ∧ EqOn ψ 0 (points O)
  far : ∃ (χ : ℂ → ℝ) (V : Set ℂ), smooth χ ∧ HasCompactSupport (fderiv ℝ χ) ∧ IsOpen V ∧ T ⊆ V ∧ (∀ z ∈ V, χ z = 1) ∧
    points U ∩ tsupport χ ⊆ points B

variable {U B O : Window} {T : Set ℂ}

/-- **One fibre.** -/
theorem fibre_out (hs : Sep U B O T) {E : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {ν : Measure E}
    [IsProbabilityMeasure ν] {κ : Kernel E (Fld U)} [IsMarkovKernel κ] {W : Window} {M₀ : Fld U} {A : E → Window} {M : E → Fld U}
    {S : Set E} (hS : MeasurableSet S) (hWU : W ≤ U) (hW : LQGMetric.ZBAdmissible W) (hM : HarmonicDist M₀ (points W))
    (hc : ∀ φ : Test U, ∫ h, cis (h φ) ∂(ν.bind κ) = charGaussian (M₀ φ) (greenCov (points W) φ φ))
    (hA : ∀ᵐ f ∂ν, f ∈ S → A f ≤ W ∧ LQGMetric.ZBAdmissible (A f) ∧ points W \ T ⊆ points (A f) ∧
      HarmonicDist (M f) (points (A f)) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂κ f = charGaussian (M f φ) (greenCov (points (A f)) φ φ))
    {D : Set (E × Fld O)} (hD : MeasurableSet D)
    (h : ∀ᵐ o ∂((ν.bind κ).map (restrictField O)), ∀ᵐ y ∂ν, (y, o) ∉ D) :
    ∀ᵐ x ∂(ν ⊗ₘ κ), x.1 ∈ S → (x.1, restrictField O x.2) ∉ D := by
  obtain ⟨χ, V, c1, c2, c3, c4, c5, c6⟩ := hs.far
  obtain ⟨ψ, p1, p2, p3, p4⟩ := hs.near
  have hrB : Measurable (restrictField (U := U) B) := N2_3R.measurable_restrictField hs.hB
  have hrO : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hs.hO
  set μ := ν.bind κ with hμ
  have hμP : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  obtain ⟨κ', hκ', hJ⟩ := N30_4FinOwL.ownLocal_on U W M₀ E ν κ M A S hS T V χ hs.closed c1 c2 c3 c4 c5 B hs.hB c6 hWU hW hM hc hA
  have hac := N30_4FinRing.ringAc_cutoff (μ := μ) hWU hW hc p1 p2 hs.hB hs.hO p3 p4
  have key : ∀ {F : Set (E × Fld U)}, MeasurableSet F →
      ((∀ᵐ x ∂(ν ⊗ₘ κ), x.1 ∈ S → x ∉ F) ↔ ∀ᵐ h ∂μ, ∀ᵐ f ∂κ' (restrictField B h), (f, h) ∉ F) := fun {F} hF => by
    have hF' : MeasurableSet {y : Fld U × E | (y.2, y.1) ∉ F} := (measurable_snd.prodMk measurable_fst hF).compl
    have h1 : (∀ᵐ y ∂((ν ⊗ₘ κ).restrict (S ×ˢ univ)).map Prod.swap, (y.2, y.1) ∉ F) ↔
        ∀ᵐ x ∂(ν ⊗ₘ κ), x.1 ∈ S → x ∉ F := by
      rw [ae_map_iff measurable_swap.aemeasurable hF', ae_restrict_iff' (hS.prod MeasurableSet.univ)]
      refine eventually_congr (Eventually.of_forall fun x => ?_)
      simp only [mem_prod, mem_univ, and_true]
      rfl
    rw [← h1, hJ, Measure.ae_compProd_iff hF']
    rfl
  let G : Fld B → Fld O → Prop := fun b o => ∀ᵐ f ∂κ' b, (f, o) ∉ D
  have hG : MeasurableSet {q : Fld B × Fld O | G q.1 q.2} := by
    have h1 : MeasurableSet {q : (Fld B × Fld O) × E | (q.2, q.1.2) ∈ D} :=
      (measurable_snd.prodMk measurable_fst.snd) hD
    have h2 := Kernel.measurable_kernel_prodMk_left (κ := κ'.comap Prod.fst measurable_fst) h1
    convert h2 (measurableSet_singleton 0) using 1
    ext q
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, G, ae_iff, not_not]
    rfl
  have h1 : ∀ᵐ o ∂μ.map (restrictField O), ∀ᵐ b ∂μ.map (restrictField B), G b o := by
    filter_upwards [h] with o ho
    have hDo : MeasurableSet {x : E × Fld U | (x.1, o) ∈ D} := (measurable_fst.prodMk measurable_const) hD
    have h2 : ∀ᵐ x ∂(ν ⊗ₘ κ), x.1 ∈ S → x ∉ {x : E × Fld U | (x.1, o) ∈ D} := by
      have h3 : ∀ᵐ x ∂(ν ⊗ₘ κ), (x.1, o) ∉ D :=
        (Measure.ae_compProd_iff hDo.compl).2 (ho.mono fun y hy => ae_of_all _ fun _ => hy)
      exact h3.mono fun _ hx _ => hx
    have h4 := (key hDo).1 h2
    have hGo : MeasurableSet {b | G b o} := (measurable_id.prodMk measurable_const) hG
    exact (ae_map_iff hrB.aemeasurable hGo).2 h4
  have h2 : ∀ᵐ q ∂(μ.map (restrictField B)).prod (μ.map (restrictField O)), G q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae hG).2 (Measure.ae_ae_comm hG |>.2 h1)
  have h3 := (ae_map_iff (hrB.prodMk hrO).aemeasurable hG).1 (hac.ae_le h2)
  have hDD : MeasurableSet {x : E × Fld U | (x.1, restrictField O x.2) ∈ D} :=
    (measurable_fst.prodMk (hrO.comp measurable_snd)) hD
  exact (key hDD).2 h3

variable {Ω X S : Type} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace S]
  [StandardBorelSpace S] [Nonempty S] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The resampling of an observation** given a coarser one, together with the near field. -/
theorem resample (hs : Sep U B O T) (hP : StdAe P) {R : Ω → X} {Y : Ω → S} (hR : AEMeasurable R P) (hY : AEMeasurable Y P)
    {ϖ : S → X} (hϖ : Measurable ϖ) (hϖR : ∀ᵐ x ∂P, ϖ (Y x) = R x) {H : Ω → Fld U} (hH : AEMeasurable H P)
    {W₁ : X → Window} {M₁ : X → Fld U} {W₂ : S → Window} {M₂ : S → Fld U} {E : Set S} (hE : MeasurableSet E)
    (hc1 : Chr P R H M₁ W₁)
    (hc2 : ∀ᵐ x ∂P, Y x ∈ E → ∀ φ : Test U, ∫ h, cis (h φ) ∂condDistrib H Y P (Y x) =
      charGaussian (M₂ (Y x) φ) (greenCov (points (W₂ (Y x))) φ φ))
    (hw1 : ∀ᵐ x ∂P, W₁ (R x) ≤ U ∧ LQGMetric.ZBAdmissible (W₁ (R x)) ∧ HarmonicDist (M₁ (R x)) (points (W₁ (R x))))
    (hw2 : ∀ᵐ x ∂P, Y x ∈ E → W₂ (Y x) ≤ W₁ (R x) ∧ LQGMetric.ZBAdmissible (W₂ (Y x)) ∧
      points (W₁ (R x)) \ T ⊆ points (W₂ (Y x)) ∧ HarmonicDist (M₂ (Y x)) (points (W₂ (Y x))))
    {D : Set (X × S × Fld O)} (hD : MeasurableSet D)
    (h : ∀ᵐ x ∂P, ∀ᵐ y ∂condDistrib Y R P (R x), (R x, y, restrictField O (H x)) ∉ D) :
    ∀ᵐ x ∂P, Y x ∈ E → (R x, Y x, restrictField O (H x)) ∉ D := by
  have hrO : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hs.hO
  have hP1 : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hR).2 inferInstance
  have std : ∀ {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {μ : Measure Z}, StdAe μ := fun {Z _ _ μ} =>
    ⟨Z, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  set K := condDistrib Y R P with hK
  set κ := condDistrib H Y P with hκ
  have hJ := N30_4Fin.joint hR hY hH hϖ hϖR
  have hLe : ∀ a, (K ⊗ₖ Kernel.prodMkLeft X κ) a = K a ⊗ₘ κ := fun a => by
    refine Measure.ext fun F hF => ?_
    rw [Kernel.compProd_apply hF, Measure.compProd_apply hF]
    rfl
  have key : ∀ {F : Set (X × S × Fld U)}, MeasurableSet F →
      ((∀ᵐ x ∂P, (R x, Y x, H x) ∉ F) ↔ ∀ᵐ a ∂P.map R, ∀ᵐ z ∂(K a ⊗ₘ κ), (a, z.1, z.2) ∉ F) := fun {F} hF => by
    have e1 : (∀ᵐ q ∂P.map (fun x => (R x, Y x, H x)), q ∉ F) ↔ ∀ᵐ x ∂P, (R x, Y x, H x) ∉ F :=
      ae_map_iff (hR.prodMk (hY.prodMk hH)) hF.compl
    rw [← e1, hJ, Measure.ae_compProd_iff hF.compl]
    refine eventually_congr (Eventually.of_forall fun a => ?_)
    rw [hLe a]
  -- the fibres
  have h4 : ∀ᵐ a ∂P.map R, ∀ᵐ f ∂K a, f ∈ E → W₂ f ≤ W₁ a ∧ LQGMetric.ZBAdmissible (W₂ f) ∧
      points (W₁ a) \ T ⊆ points (W₂ f) ∧ HarmonicDist (M₂ f) (points (W₂ f)) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂κ f = charGaussian (M₂ f φ) (greenCov (points (W₂ f)) φ φ) := by
    let p : X × S → Prop := fun q => q.2 ∈ E → W₂ q.2 ≤ W₁ q.1 ∧ LQGMetric.ZBAdmissible (W₂ q.2) ∧
      points (W₁ q.1) \ T ⊆ points (W₂ q.2) ∧ HarmonicDist (M₂ q.2) (points (W₂ q.2)) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂κ q.2 = charGaussian (M₂ q.2 φ) (greenCov (points (W₂ q.2)) φ φ)
    have hobs : ∀ᵐ x ∂P, p (R x, Y x) := by
      filter_upwards [hw2, hc2] with x a1 a2 hx
      exact ⟨(a1 hx).1, (a1 hx).2.1, (a1 hx).2.2.1, (a1 hx).2.2.2, a2 hx⟩
    have h3 := ae_map_std (p := p) hP (hR.prodMk hY) std hobs
    rw [← compProd_map_condDistrib hR hY] at h3
    exact Measure.ae_ae_of_ae_compProd h3
  have h5 : ∀ᵐ a ∂P.map R, W₁ a ≤ U ∧ LQGMetric.ZBAdmissible (W₁ a) ∧ HarmonicDist (M₁ a) (points (W₁ a)) ∧
      ∀ φ : Test U, ∫ h, cis (h φ) ∂(K a).bind κ = charGaussian (M₁ a φ) (greenCov (points (W₁ a)) φ φ) := by
    refine ae_map_std hP hR std ?_
    filter_upwards [hw1, hc1 _ (given_bind hR hY hH hϖ hϖR)] with x a1 a2
    exact ⟨a1.1, a1.2.1, a1.2.2, a2⟩
  -- the independent copy
  have h6 : ∀ᵐ a ∂P.map R, ∀ᵐ o ∂((K a).bind κ).map (restrictField O), ∀ᵐ y ∂K a, (a, y, o) ∉ D := by
    let F : Set (X × S × Fld U) := {q | ¬ ∀ᵐ y ∂K q.1, (q.1, y, restrictField O q.2.2) ∉ D}
    have hm : MeasurableSet {q : X × Fld O | ∀ᵐ y ∂K q.1, (q.1, y, q.2) ∉ D} := by
      have h1 : MeasurableSet {q : (X × Fld O) × S | (q.1.1, q.2, q.1.2) ∈ D} :=
        (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)) hD
      have h2 := Kernel.measurable_kernel_prodMk_left (κ := K.comap Prod.fst measurable_fst) h1
      convert h2 (measurableSet_singleton 0) using 1
      ext q
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff, not_not]
      rfl
    have hF : MeasurableSet F := ((measurable_fst.prodMk (hrO.comp measurable_snd.snd)) hm).compl
    have h1 := (key hF).1 (h.mono fun x hx => not_not.2 hx)
    filter_upwards [h1] with a ha
    have hma : MeasurableSet {o : Fld O | ∀ᵐ y ∂K a, (a, y, o) ∉ D} := (measurable_const.prodMk measurable_id) hm
    refine (ae_map_iff hrO.aemeasurable hma).2 ?_
    have h2 : ∀ᵐ z ∂(K a ⊗ₘ κ), ∀ᵐ y ∂K a, (a, y, restrictField O z.2) ∉ D := ha.mono fun z hz => not_not.1 hz
    have h3 := (ae_map_iff measurable_snd.aemeasurable (hrO hma)).2 h2
    have e : (K a ⊗ₘ κ).map Prod.snd = (K a).bind κ := Measure.snd_compProd _ _
    rwa [e] at h3
  have hDf : MeasurableSet {q : X × S × Fld U | q.2.1 ∈ E ∧ (q.1, q.2.1, restrictField O q.2.2) ∈ D} :=
    (measurable_snd.fst hE).inter
      ((measurable_fst.prodMk (measurable_snd.fst.prodMk (hrO.comp measurable_snd.snd))) hD)
  have h7 : ∀ᵐ a ∂P.map R, ∀ᵐ z ∂(K a ⊗ₘ κ), (a, z.1, z.2) ∉
      {q : X × S × Fld U | q.2.1 ∈ E ∧ (q.1, q.2.1, restrictField O q.2.2) ∈ D} := by
    filter_upwards [h4, h5, h6] with a a1 a2 a3
    have h8 := fibre_out hs hE a2.1 a2.2.1 a2.2.2.1 a2.2.2.2 a1 (D := {q : S × Fld O | (a, q.1, q.2) ∈ D})
      ((measurable_const.prodMk (measurable_fst.prodMk measurable_snd)) hD) a3
    exact h8.mono fun z hz hz' => hz hz'.1 hz'.2
  exact ((key hDf).2 h7).mono fun x hx hxE hxD => hx ⟨hxE, hxD⟩

omit [StandardBorelSpace X] in
/-- **Marks in a countable set only change the conditional law by a density.** -/
theorem kernel_ac {A ι : Type} [MeasurableSpace A] [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {R : Ω → X} {Y : Ω → S} {a : Ω → A} {J : Ω → ι} (hR : AEMeasurable R P) (hY : AEMeasurable Y P) (ha : AEMeasurable a P)
    (hJ : AEMeasurable J P) {α : X → A} (hα : Measurable α) (hαe : ∀ᵐ x ∂P, α (R x) = a x) {β : A → ι → X}
    (hβ : ∀ j, Measurable fun b => β b j) (hβe : ∀ᵐ x ∂P, β (a x) (J x) = R x) :
    ∀ᵐ x ∂P, condDistrib Y R P (R x) ≪ condDistrib Y a P (a x) := by
  have key : ∀ j, ∀ᵐ x ∂P, J x = j → condDistrib Y R P (R x) ≪ condDistrib Y a P (a x) := fun j => by
    let Pj := P.restrict (J ⁻¹' {j})
    have hs : NullMeasurableSet (J ⁻¹' {j}) P := hJ.nullMeasurableSet_preimage (measurableSet_singleton j)
    have haj : AEMeasurable a Pj := ha.restrict
    let Q := (condDistrib Y R P).comap (fun b => β b j) (hβ j)
    have h1 : Pj.map a ⊗ₘ Q ≪ P.map a ⊗ₘ condDistrib Y a P := by
      refine Measure.AbsolutelyContinuous.mk fun D hD h0 => ?_
      have hPa : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
      have hPR : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hR).2 inferInstance
      rw [compProd_map_condDistrib ha hY, Measure.map_apply_of_aemeasurable (ha.prodMk hY) hD] at h0
      have h2 : ∀ᵐ x ∂P, (a x, Y x) ∉ D := measure_eq_zero_iff_ae_notMem.1 h0
      let D' : Set (X × S) := {q | (α q.1, q.2) ∈ D}
      have hD' : MeasurableSet D' := ((hα.comp measurable_fst).prodMk measurable_snd) hD
      have h3 : ∀ᵐ q ∂P.map (fun x => (R x, Y x)), q ∉ D' := by
        refine (ae_map_iff (hR.prodMk hY) hD'.compl).2 ?_
        filter_upwards [h2, hαe] with x h4 h5
        show (α (R x), Y x) ∉ D
        rwa [h5]
      rw [← compProd_map_condDistrib hR hY] at h3
      have h4 := ae_of_ae_map hR (Measure.ae_ae_of_ae_compProd h3)
      have h5 : ∀ᵐ x ∂Pj, ∀ᵐ y ∂Q (a x), (a x, y) ∉ D := by
        refine (ae_restrict_iff'₀ hs).2 ?_
        filter_upwards [h4, hαe, hβe] with x h6 h7 h8 hj
        have hj' : J x = j := hj
        have e : Q (a x) = condDistrib Y R P (R x) := by
          rw [Kernel.comap_apply, ← hj', h8]
        rw [e]
        refine h6.mono fun y hy hyD => hy ?_
        show (α (R x), y) ∈ D
        rwa [h7]
      have hm : MeasurableSet {b : A | ∀ᵐ y ∂Q b, (b, y) ∉ D} := by
        have h6 := Kernel.measurable_kernel_prodMk_left (κ := Q) hD
        convert h6 (measurableSet_singleton 0) using 1
        ext b
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff, not_not]
        rfl
      exact measure_eq_zero_iff_ae_notMem.2 ((Measure.ae_compProd_iff hD.compl).2 ((ae_map_iff haj hm).2 h5))
    have h2 := (Measure.absolutelyContinuous_compProd_of_compProd h1).kernel_of_compProd
    have h3 := (ae_restrict_iff'₀ hs).1 (ae_of_ae_map haj h2)
    filter_upwards [h3, hβe] with x h4 h5 hj
    have h6 := h4 hj
    have hj' : J x = j := hj
    have e : Q (a x) = condDistrib Y R P (R x) := by
      rw [Kernel.comap_apply, ← hj', h5]
    rwa [e] at h6
  filter_upwards [ae_all_iff.2 key] with x hx using hx _ rfl

end IGBlueprint.Lib.N30_5FinMix
