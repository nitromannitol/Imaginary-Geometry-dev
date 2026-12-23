import IGBlueprint.Lib.N29_9FinPi
import IGBlueprint.Lib.N29_9FinKer
import IGBlueprint.Lib.N29_8Plane

/-!
# Node 29.9: from the fibres over the first ray to all lenses at once

`meas_eq_law`: two measurable families of laws on a standard space agree on a measurable set. `all_tuples`: if for almost
every first ray and every finite choice of lenses the fields have the product law given the third ray, then almost
surely this holds for all finite choices of lenses at once. The lenses are read by the codes of 29.8.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath)

/-- **Two measurable families of laws agree on a measurable set.** -/
theorem meas_eq_law {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ ν : X → Measure Y}
    (hμ : Measurable μ) (hν : Measurable ν) (h1 : ∀ x, IsProbabilityMeasure (μ x))
    (h2 : ∀ x, IsProbabilityMeasure (ν x)) : MeasurableSet {x | μ x = ν x} := by
  have he := measurableEmbedding_embeddingReal Y
  have hs : ∀ q : ℚ, MeasurableSet (embeddingReal Y ⁻¹' Iic (q : ℝ)) := fun q => he.measurable measurableSet_Iic
  have h3 : {x | μ x = ν x} = ⋂ q : ℚ, {x | μ x (embeddingReal Y ⁻¹' Iic (q : ℝ)) = ν x (embeddingReal Y ⁻¹' Iic (q : ℝ))} := by
    ext x
    simp only [mem_iInter]
    refine ⟨fun h q => by show μ x _ = ν x _; rw [show μ x = ν x from h], fun h => ?_⟩
    have h4 : (μ x).map (embeddingReal Y) = (ν x).map (embeddingReal Y) := by
      have a1 : IsProbabilityMeasure ((μ x).map (embeddingReal Y)) :=
        (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
      have a2 : IsProbabilityMeasure ((ν x).map (embeddingReal Y)) :=
        (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
      refine ext_of_generate_finite _ ((BorelSpace.measurable_eq (α := ℝ)).trans Real.borel_eq_generateFrom_Iic_rat)
        Real.isPiSystem_Iic_rat ?_ (by rw [measure_univ, measure_univ])
      intro s hs'
      obtain ⟨q, hq⟩ := mem_iUnion.1 hs'
      rw [mem_singleton_iff.1 hq, Measure.map_apply he.measurable measurableSet_Iic,
        Measure.map_apply he.measurable measurableSet_Iic]
      exact h q
    have h5 := congrArg (Measure.comap (embeddingReal Y)) h4
    rwa [he.comap_map, he.comap_map] at h5
  rw [h3]
  exact MeasurableSet.iInter fun q => measurableSet_eq_fun ((Measure.measurable_coe (hs q)).comp hμ)
    ((Measure.measurable_coe (hs q)).comp hν)

/-- The image of a kernel under a map which depends on a parameter. -/
theorem measurable_mapLaw {Z C E Y : Type} [MeasurableSpace Z] [MeasurableSpace C] [MeasurableSpace E] [MeasurableSpace Y]
    (K : Kernel Z E) [IsMarkovKernel K] {F : E × C → Y} (hF : Measurable F) :
    Measurable fun x : Z × C => (K x.1).map fun f => F (f, x.2) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let K' : Kernel (Z × C) E := K.comap Prod.fst measurable_fst
  have h1 : ∀ x : Z × C, (K x.1).map (fun f => F (f, x.2)) B =
      K' x (Prod.mk x ⁻¹' {y : (Z × C) × E | F (y.2, y.1.2) ∈ B}) := fun x => by
    have hx : Measurable fun f => F (f, x.2) := hF.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hx hB]; rfl
  simp only [h1]
  exact Kernel.measurable_kernel_prodMk_left ((hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))) hB)

variable {p : Seed} {θ φ : ℝ}

/-- The pairs of rays and the finite choices of codes in the relation, with different components, for which the law of
the fields is not the product law, or a crossing is not in the set `S`. -/
def badT (p : Seed) (φ : ℝ) (Kf : Kernel (RayPath × RayPath) PlaneField) (Q : Kernel Curve HField) (S : Set Curve)
    {N : ℕ} (w : Fin N → ℕ × ℕ × ℤ) : Set ((RayPath × RayPath) × (Fin N → Cd)) :=
  {x | (∀ i, Rel (w i).1 (w i).2.1 (w i).2.2 x.1.1 x.1.2 (toCode (x.2 i))) ∧
    (∀ i j, i ≠ j → ¬ ∃ z : Hs, (x.2 j).1.1 z = denseSeq ℂ (w i).1) ∧
    ¬ ((Kf x.1).map (fun f i => fld0 p φ (f, x.2 i)) = Measure.pi (fun i => Q (Curve.ofRaw (x.2 i).2.2.1)) ∧
      ∀ i, Curve.ofRaw (x.2 i).2.2.1 ∈ S)}

theorem measurableSet_badT (Kf : Kernel (RayPath × RayPath) PlaneField) [IsMarkovKernel Kf] (Q : Kernel Curve HField)
    [IsMarkovKernel Q] {S : Set Curve} (hS : MeasurableSet S) {N : ℕ} (w : Fin N → ℕ × ℕ × ℤ) :
    MeasurableSet (badT p φ Kf Q S w) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hc : ∀ i, Measurable fun x : (RayPath × RayPath) × (Fin N → Cd) => x.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have hr : ∀ i, Measurable fun x : (RayPath × RayPath) × (Fin N → Cd) => Curve.ofRaw (x.2 i).2.2.1 := fun i => by
    have h2 : Measurable fun c : Cd => c.2.2.1 := (by fun_prop : Continuous fun c : Cd => c.2.2.1).measurable
    exact measurable_ofRaw.comp (h2.comp (hc i))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.compl (MeasurableSet.inter ?_ ?_)))
  · refine measurableSet_setOfPred.2 (Measurable.forall fun i => ?_)
    exact (meas_rel (w i).1 (w i).2.1 (w i).2.2).comp (measurable_fst.prodMk (hc i))
  · refine measurableSet_setOfPred.2 (Measurable.forall fun i => Measurable.forall fun j => Measurable.imp measurable_const
      (Measurable.not ?_))
    have h3 : IsClosed {q : Cd × Hs | q.1.1.1 q.2 = denseSeq ℂ (w i).1} := isClosed_eq (by fun_prop) continuous_const
    exact (meas_ex h3).comp (hc j)
  · refine meas_eq_law ?_ ((measurable_piLaw Q).comp (measurable_pi_iff.2 hr)) (fun x => ?_) (fun x => inferInstance)
    · refine measurable_mapLaw Kf (F := fun (q : PlaneField × (Fin N → Cd)) i => fld0 p φ (q.1, q.2 i)) ?_
      exact measurable_pi_iff.2 fun i => (measurable_fld0 p φ).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    · refine (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable ?_)).2 inferInstance
      exact measurable_pi_iff.2 fun i => (measurable_fld0 p φ).comp (measurable_id.prodMk measurable_const)
  · refine measurableSet_setOfPred.2 (Measurable.forall fun i => ?_)
    exact measurableSet_setOfPred.1 (hr i hS)

/-- What is proved for a pair of rays: the law of the fields of finitely many lenses given the third ray. -/
def Tuples (p : Seed) (φ : ℝ) (Kf : Kernel (RayPath × RayPath) PlaneField) (Q : Kernel Curve HField) (S : Set Curve)
    (z : RayPath × RayPath) {N : ℕ} (l : Fin N → Lens) : Prop :=
  (Kf z).map (fun f i => (l i).field p φ f) = Measure.pi (fun i => Q ((l i).transit p φ (rayDecode z.2).sequence)) ∧
    ∀ i, (l i).transit p φ (rayDecode z.2).sequence ∈ S

/-- **All finite choices of lenses at once.** -/
theorem all_tuples (hcode : HasCode) {ν : Measure RayPath} [IsProbabilityMeasure ν] {κ₂ : Kernel RayPath RayPath}
    [IsMarkovKernel κ₂] {Kf : Kernel (RayPath × RayPath) PlaneField} [IsMarkovKernel Kf] {Q : Kernel Curve HField}
    [IsMarkovKernel Q] {S : Set Curve} (hS : MeasurableSet S)
    (hc : ∀ᵐ a ∂ν, Clean (rayDecode a))
    (hP : ∀ᵐ z ∂(ν ⊗ₘ κ₂), Pair p θ φ (rayDecode z.1) (rayDecode z.2))
    (h : ∀ᵐ a ∂ν, ∀ (N : ℕ) (l : Fin N → Lens), (∀ i, (l i).based p θ (rayDecode a).sequence ∧ (l i).scaled) →
      Function.Injective (Lens.dom ∘ l) → ∀ᵐ b ∂κ₂ a, Tuples p φ Kf Q S (a, b) l) :
    ∀ᵐ z ∂(ν ⊗ₘ κ₂), ∀ (N : ℕ) (l : Fin N → Lens),
      (∀ i, (l i).based p θ (rayDecode z.1).sequence ∧ (l i).scaled) →
        Function.Injective (Lens.dom ∘ l) → Tuples p φ Kf Q S z l := by
  have h1 : ∀ᵐ z ∂(ν ⊗ₘ κ₂), ∀ (N : ℕ) (w : Fin N → ℕ × ℕ × ℤ),
      κ₂ z.1 {b | (z.1, b) ∈ {x | ∃ c, (x, c) ∈ badT p φ Kf Q S w}} = 0 → z ∉ {x | ∃ c, (x, c) ∈ badT p φ Kf Q S w} :=
    ae_all_iff.2 fun N => ae_all_iff.2 fun w =>
      back (N27_1Fin.proj_null (N24_2Fin.stdAe_std _) (measurableSet_badT Kf Q hS w))
  filter_upwards [ae_fst hc, ae_fst (Measure.ae_ae_of_ae_compProd hP), ae_fst h, h1, hP] with z hc hP' h h1 hPz N l hl hinj
  have hk : ∀ i, ∃ w : ℕ × ℕ × ℤ, Key (l i) w.1 w.2.1 w.2.2 := fun i => by
    obtain ⟨n, j, k, hk⟩ := exists_key hc (hl i).1.1 (hl i).2
    exact ⟨(n, j, k), hk⟩
  choose w hw using hk
  -- the codes in the relation read the lenses
  have hread : ∀ {b : RayPath}, Pair p θ φ (rayDecode z.1) (rayDecode b) → ∀ {c : Fin N → Cd},
      (∀ i, Rel (w i).1 (w i).2.1 (w i).2.2 z.1 b (toCode (c i))) →
      ((Kf (z.1, b)).map (fun f i => fld0 p φ (f, c i)) = Measure.pi (fun i => Q (Curve.ofRaw (c i).2.2.1)) ∧
        ∀ i, Curve.ofRaw (c i).2.2.1 ∈ S) = Tuples p φ Kf Q S (z.1, b) l := by
    intro b hb c hr
    have e1 : ∀ i, Curve.ofRaw (c i).2.2.1 = (l i).transit p φ (rayDecode b).sequence := fun i =>
      (rel_unique hc hb (hl i).1.1 (hl i).2 (hw i) (hr i)).1
    have e2 : (fun (f : PlaneField) i => fld0 p φ (f, c i)) = fun f i => (l i).field p φ f := by
      funext f i
      rw [fld0_eq p φ (show c i ∈ Conf from ⟨(hr i).chart.diff, (hr i).chart.inj⟩)]
      exact (rel_unique hc hb (hl i).1.1 (hl i).2 (hw i) (hr i)).2 f
    unfold Tuples
    simp only [e1, e2]
  have h4 : κ₂ z.1 {b | (z.1, b) ∈ {x | ∃ c, (x, c) ∈ badT p φ Kf Q S w}} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hP', h N l hl hinj] with b h5 h6
    rintro ⟨c, h7, -, h8⟩
    refine h8 ?_
    show ((Kf (z.1, b)).map (fun f i => fld0 p φ (f, c i)) = Measure.pi (fun i => Q (Curve.ofRaw (c i).2.2.1)) ∧
      ∀ i, Curve.ofRaw (c i).2.2.1 ∈ S)
    rw [hread h5 h7]; exact h6
  have h5 : ∀ i, ∃ c : Cd, Rel (w i).1 (w i).2.1 (w i).2.2 z.1 z.2 (toCode c) := fun i =>
    hcode p θ φ z.1 z.2 (l i) _ _ _ hc hPz (hl i).1.1 (hl i).2 (hw i)
  choose c hcR using h5
  by_contra hcon
  refine h1 N w h4 ⟨c, hcR, ?_, fun h6 => hcon ((hread hPz hcR).mp h6)⟩
  rintro i j hij ⟨x, hx⟩
  have h6 : (l j).liftMap x.1 = denseSeq ℂ (w i).1 := by
    have hF := (hcR j).chart; have hr := (hcR j).path
    rw [log_eq hc.fine (hcR j).lineA] at hF
    rw [log_eq hPz.new (hcR j).lineB] at hr
    rw [← (map_eq hc hPz (hl j).1.1 (hl j).2 (hw j) hF hr).1 x.1 x.2, ext0_eq _ x.2]
    exact hx
  have h7 : denseSeq ℂ (w i).1 ∈ points (l j).dom := h6 ▸ (exists_cellmap hc.fine p θ (hl j).1.1).1.maps x.2
  by_contra
  have h8 := hc.disj (hl i).1.1 (hl j).1.1 fun he => hij (hinj he)
  exact Set.disjoint_left.1 h8 ⟨_, (hw i).pt, rfl⟩ ⟨_, h7, rfl⟩

end IGBlueprint.Lib.N29_9Fin
