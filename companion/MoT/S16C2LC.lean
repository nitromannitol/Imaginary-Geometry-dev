import MoT.S16C2LA
import MoT.S16C2LB
import MoT.S08S1
import MoT.S28K1Def

/-!
# Piece 16.C2c, part C: the crossings of a measurable list of pieces

`Good E T`: `T m` is a Borel set of curves on which the entry `m` of the list is a piece. `exists_reads`: a Borel function of both curves which is the
crossing of the piece `m` (`reads_law`: given the first curve these are independent chords, and the empty places can be filled).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C2L

open MoT.S28K1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The pieces `p m A`, for `A` in the Borel set `T m`, with charts measurable in `A`, in different components for different `m`. -/
structure Good (p : ℕ → Curve → Piece) (T : ℕ → Set Curve) : Prop where
  meas : ∀ m, MeasurableSet (T m)
  chart : ∀ m x, Measurable fun A => (p m A).F x
  piece : ∀ m, ∀ A ∈ T m, IsPiece planeRegion (fun _ => A) (p m A)
  inj : ∀ m m' A, A ∈ T m → A ∈ T m' → (p m A).U = (p m' A).U → m = m'

theorem crossing_spec {p : Piece} {B : Curve} (h : ∃! b, IsCrossing p B b) {b : Curve} (hb : IsCrossing p B b) : b = crossing p B :=
  h.unique hb (Classical.epsilon_spec h.exists)

variable {p : ℕ → Curve → Piece} {T : ℕ → Set Curve}

/-- The crossing of the piece `m` as a Borel function of both curves, almost everywhere where it is unique. -/
theorem exists_reads (H : Good p T) (M : Measure (Curve × Curve)) [IsFiniteMeasure M] (m : ℕ) :
    ∃ g : Curve × Curve → Curve, Measurable g ∧ MeasurableSet {x : Curve × Curve | x.1 ∈ T m → IsCrossing (p m x.1) x.2 (g x)} ∧
      ∀ᵐ x ∂M, x.1 ∈ T m → (∃! b, IsCrossing (p m x.1) x.2 b) → IsCrossing (p m x.1) x.2 (g x) := by
  let F : Curve → SphereMap := fun A => if A ∈ T m then (p m A).F else id
  have F1 : ∀ {A}, A ∈ T m → F A = (p m A).F := fun h => ite_eq_left h
  have F0 : ∀ {A}, A ∉ T m → F A = id := fun h => ite_eq_right h
  have hx : ∀ A ∈ T m, Extended (p m A).F half (p m A).U := fun A hA => ((H.piece m A hA).2 .left).1.1
  have hF : ∀ x ∈ closure half, Measurable fun A => F A x := fun x _ =>
    S08S1.meas_ite (H.meas m) (H.chart m x) (measurable_const (a := x)) (fun A h => by rw [F1 h]) fun A h => by rw [F0 h]; rfl
  have hc : ∀ A, ContinuousOn (F A) (closure half) := fun A => by
    by_cases h : A ∈ T m
    · rw [F1 h]; exact (hx A h).2
    · rw [F0 h]; exact continuousOn_id
  have hi : ∀ A, InjOn (F A) half := fun A => by
    by_cases h : A ∈ T m
    · rw [F1 h]; exact (hx A h).1.2.2.1.injOn
    · rw [F0 h]; exact injOn_id _
  have ho : ∀ A, IsOpen (F A '' half) := fun A => by
    by_cases h : A ∈ T m
    · rw [F1 h, (hx A h).1.2.2.1.image_eq]; exact (hx A h).1.2.1.1
    · rw [F0 h, image_id]; exact N1_2.isRegion_half.1
  have hG := meas_crossing hF hc hi ho
  have e : ∀ {A B b : Curve}, A ∈ T m → ((IsChord half (pt 0) pole b ∧ b.map (F A) = B.inBlock (F A '' half)) ↔ IsCrossing (p m A) B b) :=
    fun {A B b} h => by rw [F1 h, (hx A h).1.2.2.1.image_eq]; exact Iff.rfl
  obtain ⟨g, hg, hgM⟩ := exists_section hG M
  refine ⟨g, hg, ?_, ?_⟩
  · have h1 : MeasurableSet {x : Curve × Curve | x.1 ∈ T m} := measurable_fst (H.meas m)
    have h2 := h1.compl.union ((measurable_id.prodMk hg) hG)
    convert h2 using 1
    ext ⟨A, B⟩
    by_cases h : A ∈ T m
    · exact ⟨fun h3 => Or.inr ((e h).2 (h3 h)), fun h3 _ => (e h).1 (h3.resolve_left fun h4 => h4 h)⟩
    · exact ⟨fun _ => Or.inl h, fun _ h3 => absurd h3 h⟩
  · filter_upwards [hgM] with x hx h h3
    obtain ⟨b, hb, hu⟩ := h3
    exact (e h).1 (hx ⟨b, (e h).2 hb, fun b' hb' => hu b' ((e h).1 hb')⟩)

/-- **Given the first curve**, the crossings, filled up by independent chords, have the product law. -/
theorem reads_law (H : Good p T) {μ ν : Measure Curve} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Curve}
    (hA : ChordsIn (fun _ => A) μ ν) {g : ℕ → Curve → Curve} (hg : ∀ m, Measurable (g m))
    (hgA : ∀ m, A ∈ T m → ∀ᵐ B ∂ν, IsCrossing (p m A) B (g m B)) :
    (ν.prod (Measure.infinitePi fun _ : ℕ => μ)).map (fun q : Curve × (ℕ → Curve) => fun m => if A ∈ T m then g m q.1 else q.2 m) =
      Measure.infinitePi fun _ : ℕ => μ := by
  have he : ∀ m, A ∈ T m → g m =ᵐ[ν] crossing (p m A) := fun m hm => by
    filter_upwards [hgA m hm, hA.1] with B h1 h2 using crossing_spec (h2 _ (H.piece m A hm)) h1
  refine fill_law ν μ {m | A ∈ T m} hg fun s hs t ht => ?_
  let q : Fin s.card → ℕ := fun i => (s.equivFin.symm i).1
  have hq : ∀ i, q i ∈ s := fun i => (s.equivFin.symm i).2
  have hI := hA.2.2 s.card (fun i => p (q i) A) (fun i => H.piece _ A (hs _ (hq i))) fun i j h =>
    s.equivFin.symm.injective (Subtype.ext (H.inj _ _ A (hs _ (hq i)) (hs _ (hq j)) h))
  have h1 := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hI Finset.univ (sets := fun i => t (q i)) fun i _ => ht _
  have h2 : {B | ∀ m ∈ s, g m B ∈ t m} =ᵐ[ν] ⋂ i ∈ (Finset.univ : Finset (Fin s.card)), crossing (p (q i) A) ⁻¹' t (q i) := by
    have h3 : ∀ᵐ B ∂ν, ∀ i, g (q i) B = crossing (p (q i) A) B := ae_all_iff.2 fun i => he _ (hs _ (hq i))
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h3] with B hB
    simp only [mem_iInter, mem_preimage, Finset.mem_univ, true_imp_iff]
    refine ⟨fun h i => hB i ▸ h _ (hq i), fun h m hm => ?_⟩
    have h4 := h (s.equivFin ⟨m, hm⟩)
    rw [← hB] at h4
    simpa [q] using h4
  have h5 : ∀ i, ν (crossing (p (q i) A) ⁻¹' t (q i)) = μ (t (q i)) := fun i => by
    have h6 := hA.2.1 _ (H.piece _ A (hs _ (hq i)))
    rw [← Measure.map_apply_of_aemeasurable h6.1 (ht _), h6.2]
  rw [measure_congr h2, h1, Finset.prod_congr rfl fun i _ => h5 i, ← Finset.prod_coe_sort s fun m => μ (t m)]
  exact Fintype.prod_equiv s.equivFin.symm _ _ fun i => rfl

/-- The chords as functions into the one-point families. -/
theorem lift_law (μ : Measure Curve) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun (η : ℕ → Curve) (m : ℕ) (_ : Fin 1) => η m) = Measure.infinitePi fun _ : ℕ => asProb (oneCurve μ) := by
  have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have : IsProbabilityMeasure (oneCurve μ) := (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  rw [asProb_eq]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have m2 : Measurable fun (η : ℕ → Curve) (m : ℕ) (_ : Fin 1) => η m :=
    measurable_pi_iff.2 fun m => m1.comp (measurable_pi_apply m)
  rw [Measure.map_apply m2 (.pi s.countable_toSet fun m _ => ht m)]
  have e : (fun (η : ℕ → Curve) (m : ℕ) (_ : Fin 1) => η m) ⁻¹' (Set.pi s t) = Set.pi s fun m => (fun (c : Curve) (_ : Fin 1) => c) ⁻¹' t m := rfl
  rw [e, Measure.infinitePi_pi _ fun m _ => m1 (ht m)]
  exact Finset.prod_congr rfl fun m _ => (Measure.map_apply m1 (ht m)).symm

/-- Functions of two independent variables. -/
theorem image_law {Ω U V U' V' : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace U'] [MeasurableSpace V']
    {P : Measure Ω} {α : Measure U} [IsProbabilityMeasure α] {θ : Measure V} [IsProbabilityMeasure θ] {u : Ω → U} {v : Ω → V} (hu : Measurable u)
    (hv : Measurable v) (h : P.map (fun ω => (u ω, v ω)) = α.prod θ) {f : U → U'} {l : V → V'} (hf : Measurable f) (hl : Measurable l) :
    P.map (fun ω => (f (u ω), l (v ω))) = (P.map fun ω => f (u ω)).prod (θ.map l) := by
  have h1 : P.map u = α := by
    have h2 := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst (hu.prodMk hv), Measure.map_fst_prod, measure_univ, one_smul] at h2
    exact h2
  have h3 : (P.map fun ω => f (u ω)) = α.map f := by rw [← h1, Measure.map_map hf hu]; rfl
  rw [h3, Measure.map_prod_map _ _ hf hl, ← h, Measure.map_map (hf.prodMap hl) (hu.prodMk hv)]
  rfl

end MoT.S16C2L
