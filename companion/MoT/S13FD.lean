import MoT.S13FC

/-! # 13-F, fourth part: independent data, and the curves on one side given those on the other -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13F

open IGBlueprint.Lib

variable {γ T y : ℝ} {ι : Type} {x : ι → ℝ}

attribute [local instance] LQGMetric.standardBorelSpace_distOn N56_3Fin.borel_curve

/-! ### Kernels -/

/-- A conditional law is unchanged by independent data. -/
theorem given_data {S H C : Type} [MeasurableSpace S] [MeasurableSpace H] [MeasurableSpace C] {ν : Measure S}
    [IsProbabilityMeasure ν] {Q : Measure H} [IsProbabilityMeasure Q] {R : H → C} (hR : Measurable R) {κ : Kernel C H}
    [IsMarkovKernel κ] (h : Given Q R id κ) :
    Given (ν.prod Q) (fun q => (q.1, R q.2)) Prod.snd fun z : S × C => κ z.2 := by
  have hF : Measurable fun q : S × H => (q.1, R q.2) := measurable_fst.prodMk (hR.comp measurable_snd)
  refine ⟨hF.aemeasurable, measurable_snd.aemeasurable, (κ.measurable.comp measurable_snd).aemeasurable,
    .of_forall fun z => inferInstance, fun A B hA hB => ?_⟩
  have hm : Measurable fun q : S × H => κ (R q.2) B := (κ.measurable_coe hB).comp (hR.comp measurable_snd)
  have hS : MeasurableSet {q : S × H | (q.1, R q.2) ∈ A ∧ q.2 ∈ B} := (hF hA).inter (measurable_snd hB)
  rw [Measure.prod_apply hS, ← lintegral_indicator (hF hA), lintegral_prod _ (hm.indicator (hF hA)).aemeasurable]
  refine lintegral_congr fun s => ?_
  have hs : MeasurableSet (Prod.mk s ⁻¹' A) := measurable_prodMk_left hA
  refine (h.2.2.2.2 _ B hs hB).trans ?_
  rw [← lintegral_indicator (hR hs)]
  rfl

/-- If given `Z` the pair `(V, U)` is independent, then the conditional law of `U` given `(Z, V)` is the one given `Z`. -/
theorem given_split {Ω Z V U : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace V] [MeasurableSpace U]
    [Nonempty V] [Nonempty U] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Z} {G : Ω → V} {W : Ω → U}
    (hF : Measurable F) (hG : Measurable G) (hW : Measurable W) {K : Z → Measure (V × U)} (h : Given P F (fun ω => (G ω, W ω)) K)
    {L : Kernel Z V} {M : Kernel Z U} [IsMarkovKernel L] [IsMarkovKernel M]
    (hK : ∀ᵐ z ∂P.map F, K z = (L z).prod (M z)) :
    Given P (fun ω => (F ω, G ω)) W fun q => M q.1 := by
  obtain ⟨κ, hκ, hκK, hl⟩ := N1_1.map_pair_eq_compProd h
  have hk : ∀ᵐ z ∂P.map F, κ z = (L ×ₖ M) z := by
    filter_upwards [hκK, hK] with z h1 h2
    rw [h1, h2, Kernel.prod_apply]
  have hl' : P.map (fun ω => (F ω, (G ω, W ω))) = P.map F ⊗ₘ (L ×ₖ M) := hl.trans (Measure.compProd_congr hk)
  have h1 : P.map (fun ω => (F ω, G ω)) = P.map F ⊗ₘ L := by
    have h2 := congrArg (Measure.map fun q : Z × (V × U) => (q.1, q.2.1)) hl'
    have hm : Measurable fun q : Z × (V × U) => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [Measure.map_map hm (hF.prodMk (hG.prodMk hW))] at h2
    refine Eq.trans (by rfl) (h2.trans ?_)
    ext D hD
    rw [Measure.map_apply hm hD, Measure.compProd_apply (hm hD), Measure.compProd_apply hD]
    refine lintegral_congr fun z => ?_
    rw [Kernel.prod_apply]
    have : Prod.mk z ⁻¹' ((fun q : Z × (V × U) => (q.1, q.2.1)) ⁻¹' D) = (Prod.mk z ⁻¹' D) ×ˢ univ := by ext q; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  refine N79_1Fst.given_of_comp (hF.prodMk hG).aemeasurable hW.aemeasurable (M.comap Prod.fst measurable_fst)
    (.of_forall fun _ => rfl) ?_
  rw [h1]
  have h2 := congrArg (Measure.map fun q : Z × (V × U) => ((q.1, q.2.1), q.2.2)) hl'
  have hm : Measurable fun q : Z × (V × U) => ((q.1, q.2.1), q.2.2) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_map hm (hF.prodMk (hG.prodMk hW))] at h2
  refine Eq.trans (by rfl) (h2.trans ?_)
  ext D hD
  rw [Measure.map_apply hm hD, Measure.compProd_apply (hm hD), Measure.compProd_apply hD,
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hD)]
  refine lintegral_congr fun z => ?_
  rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left (hm hD))]
  rfl

/-- Independence of finitely many functions of the image under `F`. -/
theorem indep_factor {Ω C Y : Type} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {F : Ω → C} {f : Fin n → C → Y} {g : Fin n → Ω → Y} (hF : Measurable F)
    (hf : ∀ i, AEMeasurable (f i) (P.map F)) (hi : iIndepFun g P) (he : ∀ i, g i =ᵐ[P] f i ∘ F) :
    iIndepFun f (P.map F) := by
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hg (i : Fin n) : AEMeasurable (g i) P := ((hf i).comp_aemeasurable hF.aemeasurable).congr (he i).symm
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hf,
    AEMeasurable.map_map_of_aemeasurable (aemeasurable_pi_iff.mpr hf) hF.aemeasurable]
  have e : (fun ω i => g i ω) =ᵐ[P] (fun z i => f i z) ∘ F := (ae_all_iff.mpr he).mono fun _ h => funext h
  rw [Measure.map_congr e.symm, hi.map_fun_eq_infinitePi_map₀' hg]
  congr 1
  funext i
  rw [AEMeasurable.map_map_of_aemeasurable (hf i) hF.aemeasurable, Measure.map_congr (he i)]

/-! ### The field given the ray and independent data -/

theorem given_base [IsProbabilityMeasure (fanData γ T).law] (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) :
    Given (fanData γ T).law (ray γ T y) id (base γ T y) :=
  N77_3Fin.Sup.given_dist (measurable_ray hγ hy).aemeasurable aemeasurable_id

instance [IsProbabilityMeasure (fanData γ T).law] : IsMarkovKernel (base γ T y) := by unfold base; infer_instance

theorem ray_pair_map {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] [IsProbabilityMeasure (fanData γ T).law]
    (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → S} {h : Ω → HField}
    (hX : HasLawOn P (fun ω => (X ω, h ω)) ((P.map X).prod (fanData γ T).law)) :
    (P.map fun ω => (X ω, ray γ T y (h ω))).map Prod.snd = (fanData γ T).law.map (ray γ T y) := by
  have hm := measurable_ray hγ hy
  have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hX.1
  have hhm : AEMeasurable h P := measurable_snd.comp_aemeasurable hX.1
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have h1 : P.map h = (fanData γ T).law := by
    have h2 := congrArg (Measure.map Prod.snd) hX.2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hX.1, Measure.map_snd_prod, measure_univ,
      one_smul] at h2
    exact h2
  have h3 : AEMeasurable (fun ω => (X ω, ray γ T y (h ω))) P := hXm.prodMk (hm.comp_aemeasurable hhm)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h3, ← h1,
    AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hhm]
  rfl

theorem given_field {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] [IsProbabilityMeasure (fanData γ T).law]
    (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → S} {h : Ω → HField}
    (hX : HasLawOn P (fun ω => (X ω, h ω)) ((P.map X).prod (fanData γ T).law)) :
    Given P (fun ω => (X ω, ray γ T y (h ω))) h fun z => base γ T y z.2 := by
  have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hX.1
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  exact N69_3Fin.given_back hX.1 hX.2 (given_data (ν := P.map X) (measurable_ray hγ hy) (given_base hγ hy))

/-! ### The curves on one side -/

theorem measurable_sideRays (hγ : γ ∈ Ioo 0 2) (hx : ∀ i, x i ∈ Ioo 0 T) (s : Side) :
    Measurable (sideRays γ T y x s) := measurable_pi_iff.2 fun i => measurable_ray hγ (hx i)

/-- The conditional law of the rays on the side `s`. -/
def sideKernel (γ T y : ℝ) [IsProbabilityMeasure (fanData γ T).law] (x : ι → ℝ) (s : Side) :
    Kernel Curve ({i // Beyond s y (x i)} → Curve) := (base γ T y).map (sideRays γ T y x s)

theorem curves_of_field [Countable ι] (hγ : γ ∈ Ioo 0 2) (hx : ∀ i, x i ∈ Ioo 0 T) {c : Curve} {μ : Measure HField}
    (h : FieldGiven γ T y x c μ) (s : Side) : CurvesGiven γ T y x s c (μ.map (sideRays γ T y x s)) := by
  have := h.prob
  have hR := measurable_sideRays (y := y) hγ hx s
  have hg (p : Pocket) (hp : p.ofChord c) (hs : p.side = s) :
      Measurable fun (g : HField) (i : {i // Beyond s y (x i)}) => ray γ (width s T y) (subPos s y (x i)) g :=
    measurable_pi_iff.2 fun i => measurable_ray hγ (sub_mem (hx i) i.2)
  have he (p : Pocket) (hp : p.ofChord c) (hs : p.side = s) :
      ∀ᵐ u ∂μ, (fun i : {i // Beyond s y (x i)} => ray γ (width s T y) (subPos s y (x i)) (sideField γ y p u)) =
        (fun i => p.branch (sideRays γ T y x s u i)) := by
    have h1 := (h.pocket p hp).2
    rw [hs] at h1
    exact h1.mono fun u h2 => funext fun i => (h2 i i.2).symm
  have hae (p : Pocket) (hp : p.ofChord c) (hs : p.side = s) :
      AEMeasurable (fun (r : {i // Beyond s y (x i)} → Curve) i => p.branch (r i)) (μ.map (sideRays γ T y x s)) :=
    AeFactor.aemeasurable_of_factor hR ((hg p hp hs).comp (measurable_sideField hp γ y)) (he p hp hs)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 h.prob, ?_, fun p hp hs => ⟨hae p hp hs, ?_⟩, ?_⟩
  · exact AeFactor.ae_map_of_ae hR (h.pasted.mono fun u h1 i => h1 s i i.2)
  · have h1 := (h.pocket p hp).1
    rw [hs] at h1
    rw [raysLaw, ← h1.2, Measure.map_map (hg p hp hs) (measurable_sideField hp γ y),
      AEMeasurable.map_map_of_aemeasurable (hae p hp hs) hR.aemeasurable]
    exact Measure.map_congr ((he p hp hs).mono fun u h2 => h2.symm)
  · intro n p hp hi
    have h1 := h.across n p (fun i => (hp i).1) hi
    refine indep_factor hR (fun i => hae (p i) (hp i).1 (hp i).2)
      (h1.comp (fun _ g (i : {i // Beyond s y (x i)}) => ray γ (width s T y) (subPos s y (x i)) g) fun i => hg (p i) (hp i).1 (hp i).2)
      fun i => he (p i) (hp i).1 (hp i).2

theorem given_curves {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω] [IsProbabilityMeasure (fanData γ T).law]
    [Countable ι] (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) (hx : ∀ i, x i ∈ Ioo 0 T) (s : Side) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → S} {h : Ω → HField}
    (hX : HasLawOn P (fun ω => (X ω, h ω)) ((P.map X).prod (fanData γ T).law)) :
    Given P (fun ω => (X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω))) (fun ω => sideRays γ T y x s (h ω))
      fun z => sideKernel γ T y x s z.2.1 := by
  have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hX.1
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  set Q := (P.map X).prod (fanData γ T).law with hQ
  have hm := measurable_ray hγ hy
  have hU := measurable_sideRays (y := y) hγ hx s
  have hV := measurable_sideRays (y := y) hγ hx s.opp
  have hF : Measurable fun q : S × HField => (q.1, ray γ T y q.2) := measurable_fst.prodMk (hm.comp measurable_snd)
  have h0 : Given Q (fun q => (q.1, ray γ T y q.2)) Prod.snd fun z : S × Curve => base γ T y z.2 :=
    given_data hm (given_base hγ hy)
  have h1 := N79_1Fst.given_act h0 (Φ := fun w : (S × Curve) × HField => (sideRays γ T y x s.opp w.2, sideRays γ T y x s w.2))
    ((hV.comp measurable_snd).prodMk (hU.comp measurable_snd))
  have : IsMarkovKernel (sideKernel γ T y x s) := Kernel.IsMarkovKernel.map _ hU
  have : IsMarkovKernel (sideKernel γ T y x s.opp) := Kernel.IsMarkovKernel.map _ hV
  have hsnd : (Q.map fun q : S × HField => (q.1, ray γ T y q.2)).map Prod.snd = (fanData γ T).law.map (ray γ T y) := by
    rw [Measure.map_map measurable_snd hF, show Prod.snd ∘ (fun q : S × HField => (q.1, ray γ T y q.2)) =
      ray γ T y ∘ Prod.snd from rfl, ← Measure.map_map hm measurable_snd, hQ, Measure.map_snd_prod, measure_univ, one_smul]
  have hb := base_given (x := x) hγ hy hx
  rw [← hsnd] at hb
  have h2 := given_split hF (hV.comp measurable_snd) (hU.comp measurable_snd) h1
    (L := (sideKernel γ T y x s.opp).comap Prod.snd measurable_snd)
    (M := (sideKernel γ T y x s).comap Prod.snd measurable_snd) (by
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hb] with z hz
      have := hz.prob
      have hi : IndepFun (sideRays γ T y x s.opp) (sideRays γ T y x s) (base γ T y z.2) := by
        cases s
        exacts [hz.sides.symm, hz.sides]
      rw [Kernel.comap_apply, Kernel.comap_apply, sideKernel, sideKernel, Kernel.map_apply _ hV, Kernel.map_apply _ hU]
      exact (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hU.aemeasurable).1 hi)
  have h3 := N69_3Fin.given_back hX.1 hX.2 h2
  -- reorder the condition
  have hτ : Measurable fun q : S × Curve × ({i // Beyond s.opp y (x i)} → Curve) => ((q.1, q.2.1), q.2.2) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have hσ : Measurable fun q : (S × Curve) × ({i // Beyond s.opp y (x i)} → Curve) => (q.1.1, q.1.2, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hhm : AEMeasurable h P := measurable_snd.comp_aemeasurable hX.1
  have hZ : AEMeasurable (fun ω => (X ω, ray γ T y (h ω), sideRays γ T y x s.opp (h ω))) P :=
    hXm.prodMk ((hm.comp_aemeasurable hhm).prodMk (hV.comp_aemeasurable hhm))
  refine ⟨hZ, h3.2.1, (((sideKernel γ T y x s).measurable).comp (measurable_fst.comp measurable_snd)).aemeasurable,
    .of_forall fun z => inferInstance, fun A B hA hB => ?_⟩
  exact h3.2.2.2.2 ((fun q => (q.1.1, q.1.2, q.2)) ⁻¹' A) B (hσ hA) hB

/-! ### Order of the rays -/

theorem ae_ordinary [IsProbabilityMeasure (fanData γ T).law] [Countable ι] (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T)
    (hx : ∀ i, x i ∈ Ioo 0 T) (s : Side) (i : ι) (hs : Beyond s y (x i)) :
    ∀ᵐ h ∂(fanData γ T).law, (ray γ T y h, ray γ T (x i) h) ∈
      {z : Curve × Curve | (z.1.Simple ∧ halfChord z.1) ∧ N5_3.SideThin s z.1 ∧ Pasted z.1 z.2 s} := by
  have hm := measurable_ray hγ hy
  let D : Set (Curve × HField) := (fun q => (q.1, ray γ T (x i) q.2)) ⁻¹'
    {z : Curve × Curve | (z.1.Simple ∧ halfChord z.1) ∧ N5_3.SideThin s z.1 ∧ Pasted z.1 z.2 s}
  have hD : MeasurableSet D := (measurable_fst.prodMk ((measurable_ray hγ (hx i)).comp measurable_snd))
    (N5_3.measurable_ordinary_pasted s)
  have h1 : ∀ᵐ c ∂(fanData γ T).law.map (ray γ T y), (c.Simple ∧ halfChord c) ∧ N5_3.SideThin s c := by
    rw [(ray_law hγ hy).2]
    exact N5_3.ae_ordinary_holder (ordinary_sq hγ) (rayWord_legal hy) s
  have h2 : ∀ᵐ q ∂((fanData γ T).law.map (ray γ T y)) ⊗ₘ base γ T y, q ∈ D := by
    refine Measure.ae_compProd_of_ae_ae hD ?_
    filter_upwards [h1, base_given (x := x) hγ hy hx] with c h3 h4
    exact h4.pasted.mono fun h h5 => ⟨h3.1, h3.2, h5 s i hs⟩
  rw [show ((fanData γ T).law.map (ray γ T y)) ⊗ₘ base γ T y = _ from
    compProd_map_condDistrib hm.aemeasurable aemeasurable_id] at h2
  exact ae_of_ae_map (hm.prodMk measurable_id).aemeasurable h2

theorem ae_pasted [IsProbabilityMeasure (fanData γ T).law] [Countable ι] (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T)
    (hx : ∀ i, x i ∈ Ioo 0 T) (s : Side) (i : ι) (hs : Beyond s y (x i)) :
    ∀ᵐ h ∂(fanData γ T).law, Pasted (ray γ T y h) (ray γ T (x i) h) s :=
  (ae_ordinary hγ hy hx s i hs).mono fun _ h => h.2.2

end MoT.S13F
