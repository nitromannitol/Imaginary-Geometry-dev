import IGBlueprint.Lib.N37_4FinTipOwF

/-!
# Node 37.4: extension of functions of a record

`exists_meas_ext`: a measurable function on an arbitrary set of records extends to all records. `exists_cont_ext`: the same for a family of continuous
functions on a compact set. `exists_retr`: a retraction of the sphere on a closed circle cap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap)

variable {X F Y : Type} [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace Y] {D : Set X}

/-- A measurable function on a set of records and a second variable extends to all records. -/
theorem exists_meas_ext [StandardBorelSpace Y] [Nonempty Y] {f : D × F → Y} (hf : Measurable f) :
    ∃ g : X × F → Y, Measurable g ∧ ∀ (d : D) (k : F), g (d, k) = f (d, k) := by
  let ι : D × F → X × F := fun q => (q.1, q.2)
  have hι : (inferInstance : MeasurableSpace (D × F)) = MeasurableSpace.comap ι inferInstance := by
    show MeasurableSpace.comap Prod.fst (MeasurableSpace.comap Subtype.val _) ⊔ MeasurableSpace.comap Prod.snd _ =
      MeasurableSpace.comap ι (MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _)
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  have hf' : Measurable[MeasurableSpace.comap ι inferInstance] f := by rw [← hι]; exact hf
  obtain ⟨g, hg, he⟩ := hf'.exists_eq_measurable_comp
  exact ⟨g, hg, fun d k => (congrFun he (d, k)).symm⟩

theorem exists_meas_ext' [StandardBorelSpace Y] [Nonempty Y] {f : D → Y} (hf : Measurable f) :
    ∃ g : X → Y, Measurable g ∧ ∀ d : D, g d = f d := by
  obtain ⟨g, hg, he⟩ := exists_meas_ext (F := Unit) (f := fun q : D × Unit => f q.1) (hf.comp measurable_fst)
  exact ⟨fun x => g (x, ()), hg.comp (measurable_id.prodMk measurable_const), fun d => he d ()⟩

/-- **A family of continuous functions on a compact set extends to all records.** -/
theorem exists_cont_ext {K : Set ℂ} (hK : IsCompact K) {χ : D → ℂ → ℂ} (hc : ∀ d, ContinuousOn (χ d) K) (hm : ∀ z ∈ K, Measurable fun d => χ d z) :
    ∃ Ψ : X → ℂ → ℂ, (∀ x, ContinuousOn (Ψ x) K) ∧ (∀ z ∈ K, Measurable fun x => Ψ x z) ∧ ∀ d : D, EqOn (Ψ d) (χ d) K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let _ : MeasurableSpace C(K, ℂ) := borel _
  have _ : BorelSpace C(K, ℂ) := ⟨rfl⟩
  let f : D → C(K, ℂ) := fun d => ⟨fun z => χ d z, continuousOn_iff_continuous_domRestrict.1 (hc d)⟩
  have hf : Measurable f := ContinuousMap.measurable_iff_eval.2 fun z => hm z z.2
  obtain ⟨g, hg, he⟩ := exists_meas_ext' hf
  refine ⟨fun x z => if h : z ∈ K then g x ⟨z, h⟩ else 0, fun x => ?_, fun z hz => ?_, fun d z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (g x).continuous.congr fun z => ?_
    show _ = dite _ _ _
    rw [dite_eq_left z.2]
  · simp only [dite_eq_left hz]
    exact ContinuousMap.measurable_iff_eval.1 hg ⟨z, hz⟩
  · show dite _ _ _ = _
    rw [dite_eq_left hz, he d]; rfl

/-- **A retraction of the sphere on a compact convex set.** -/
theorem exists_retr {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    ∃ R : Sph → ℂ, Continuous R ∧ (∀ w, R w ∈ K) ∧ ∀ z ∈ K, R (pt z) = z := by
  obtain ⟨φ, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hK.isBounded
  rw [hK.isClosed.closure_eq] at h2
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : Continuous fun z : K => (pt z : Sph) := OnePoint.continuous_coe.comp continuous_subtype_val
  have he : IsClosedEmbedding fun z : K => (pt z : Sph) := hc.isClosedEmbedding fun x y h => Subtype.ext (OnePoint.coe_injective h)
  have hφ : ∀ z : K, φ z ∈ closedBall (0 : ℂ) 1 := fun z => by rw [← h2]; exact ⟨z, z.2, rfl⟩
  let f : C(K, closedBall (0 : ℂ) 1) := ⟨fun z => ⟨φ z, hφ z⟩, Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) hφ⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension he f
  refine ⟨fun w => φ.symm (g w), φ.symm.continuous.comp (continuous_subtype_val.comp g.continuous), fun w => ?_, fun z hz => ?_⟩
  · obtain ⟨z, hz, h3⟩ := h2.ge (g w).2
    show φ.symm (g w) ∈ K
    rw [← h3, φ.symm_apply_apply]; exact hz
  · show φ.symm (g (pt z)) = z
    have h3 : g (pt z) = f ⟨z, hz⟩ := congrArg (fun k : C(K, closedBall (0 : ℂ) 1) => k ⟨z, hz⟩) hg
    rw [h3]; exact φ.symm_apply_apply z

/-- The retraction on a closed circle cap. -/
theorem exists_retr_cap {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    ∃ R : Sph → ℂ, Continuous R ∧ (∀ w, R w ∈ closure (kcap h a)) ∧ ∀ z ∈ closure (kcap h a), R (pt z) = z := by
  refine exists_retr (N27_3Fin.isCompact_kcap hh ha) (N27_1Fin.convex_kcap h a).closure ?_
  have h1 : (kcap h a).Nonempty := by
    obtain ⟨z, hz⟩ := (N27_1Fin.kcap_region hh ha).conn.nonempty
    exact ⟨z, hz⟩
  exact h1.mono (interior_maximal subset_closure (N27_1Fin.isOpen_kcap h a))

end IGBlueprint.Lib.N37_4Fin
