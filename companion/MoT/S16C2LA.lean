import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N79_1FedBevCrv
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.S76QuantumData

/-!
# Piece 16.C2c, part A: measure theory

* `exists_section`: a Borel relation has a Borel section which is right at almost every point over which there is exactly one solution.
* `fill_law`: independent variables of law `μ` in the places `J`, independent variables of law `μ` in the other places: together they have the product law.
* `joint_law`: a variable whose conditional law does not depend on the condition is independent of the condition (and of a further variable).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C2L

/-- **A Borel section over the points with exactly one solution.** -/
theorem exists_section {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {G : Set (X × Y)} (hG : MeasurableSet G) (M : Measure X) [IsFiniteMeasure M] :
    ∃ g : X → Y, Measurable g ∧ ∀ᵐ x ∂M, (∃! y, (x, y) ∈ G) → (x, g x) ∈ G := by
  have u1 : LQGMetric.UMeasurableSet {x | ∃ y, (x, y) ∈ G} := .setOf_exists hG
  have u2 : LQGMetric.UMeasurableSet {x | ∃ y : Y × Y, (x, y) ∈ {q : X × (Y × Y) | (q.1, q.2.1) ∈ G ∧ (q.1, q.2.2) ∈ G ∧ q.2.1 ≠ q.2.2}} := by
    refine .setOf_exists ?_
    refine (measurableSet_preimage (f := fun q : X × (Y × Y) => (q.1, q.2.1)) (by fun_prop) hG).inter
      ((measurableSet_preimage (f := fun q : X × (Y × Y) => (q.1, q.2.2)) (by fun_prop) hG).inter ?_)
    exact (measurableSet_eq_fun (f := fun q : X × (Y × Y) => q.2.1) (g := fun q => q.2.2) (by fun_prop) (by fun_prop)).compl
  have u3 := (u1.diff u2).nullMeasurableSet M
  obtain ⟨D, hDs, hD, hDe⟩ := u3.exists_measurable_subset_ae_eq
  have hu : ∀ x ∈ D, ∀ y y', (x, y) ∈ G → (x, y') ∈ G → y = y' := fun x hx y y' h h' => by
    by_contra hne
    exact (hDs hx).2 ⟨(y, y'), h, h', hne⟩
  let G' : Set (X × Y) := (Prod.fst ⁻¹' D) ∩ G
  have hG' : MeasurableSet G' := (measurable_fst hD).inter hG
  have : StandardBorelSpace G' := hG'.standardBorel
  let f : G' → X := fun x => x.1.1
  have hf : MeasurableEmbedding f := Measurable.measurableEmbedding (measurable_fst.comp measurable_subtype_coe) fun x y hxy => by
    have h1 : x.1.1 = y.1.1 := hxy
    refine Subtype.ext (Prod.ext h1 (hu _ x.2.1 _ _ x.2.2 ?_))
    rw [h1]; exact y.2.2
  obtain ⟨g, hg, hgf⟩ := hf.exists_measurable_extend (g := fun x : G' => x.1.2) (measurable_snd.comp measurable_subtype_coe)
    fun _ => (inferInstance : Nonempty Y)
  refine ⟨g, hg, ?_⟩
  filter_upwards [hDe.mem_iff] with x hx h
  have hxD : x ∈ D := hx.2 ⟨h.exists, fun ⟨y, a, b, c⟩ => c (h.unique a b)⟩
  obtain ⟨y, hy⟩ := h.exists
  have h1 : g (f ⟨(x, y), hxD, hy⟩) = y := congrFun hgf ⟨(x, y), hxD, hy⟩
  have h2 : g x = y := h1
  rw [h2]; exact hy

/-- **Filling the empty places.** -/
theorem fill_law {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] (ν : Measure Y) [IsProbabilityMeasure ν] (μ : Measure Z) [IsProbabilityMeasure μ]
    (J : Set ℕ) {X : ℕ → Y → Z} (hX : ∀ m, Measurable (X m))
    (hI : ∀ s : Finset ℕ, (∀ m ∈ s, m ∈ J) → ∀ t : ℕ → Set Z, (∀ m, MeasurableSet (t m)) → ν {y | ∀ m ∈ s, X m y ∈ t m} = ∏ m ∈ s, μ (t m)) :
    (ν.prod (Measure.infinitePi fun _ : ℕ => μ)).map (fun q : Y × (ℕ → Z) => fun m => if m ∈ J then X m q.1 else q.2 m) =
      Measure.infinitePi fun _ : ℕ => μ := by
  have hm : Measurable (fun q : Y × (ℕ → Z) => fun m => if m ∈ J then X m q.1 else q.2 m) := measurable_pi_iff.2 fun m => by
    by_cases h : m ∈ J
    · simp only [h, ite_true]; exact (hX m).comp measurable_fst
    · simp only [h, ite_false]; exact (measurable_pi_apply m).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun m _ => ht m)]
  have e : (fun q : Y × (ℕ → Z) => fun m => if m ∈ J then X m q.1 else q.2 m) ⁻¹' (Set.pi s t) =
      {y | ∀ m ∈ s.filter (· ∈ J), X m y ∈ t m} ×ˢ Set.pi (s.filter (· ∉ J) : Finset ℕ) t := by
    ext ⟨y, η⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, mem_ofPred_eq, Finset.coe_filter, Finset.mem_filter, Finset.mem_coe]
    constructor
    · exact fun h => ⟨fun m hm => by simpa [hm.2] using h m hm.1, fun m hm => by simpa [hm.2] using h m hm.1⟩
    · intro h m hm
      by_cases hJ : m ∈ J
      · simpa [hJ] using h.1 m ⟨hm, hJ⟩
      · simpa [hJ] using h.2 m ⟨hm, hJ⟩
  rw [e, Measure.prod_prod, hI _ (fun m hm => (Finset.mem_filter.1 hm).2) t ht, Measure.infinitePi_pi _ fun m _ => ht m]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ J) _

/-- **Independence of the condition.** -/
theorem joint_law {H A B Z : Type} [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]
    (ζ : Measure H) [IsProbabilityMeasure ζ] (β : Measure A) [IsProbabilityMeasure β] (κ : Kernel A B) [IsMarkovKernel κ]
    (θ : Measure Z) [IsProbabilityMeasure θ] {c : (A × B) × Z → Z} (hc : Measurable c)
    (h : ∀ᵐ a ∂β, ((κ a).prod θ).map (fun q => c ((a, q.1), q.2)) = θ) :
    ((ζ.prod (β ⊗ₘ κ)).prod θ).map (fun ω => ((ω.1.1, ω.1.2.1), c (ω.1.2, ω.2))) = (ζ.prod β).prod θ := by
  have hm : Measurable (fun ω : (H × (A × B)) × Z => ((ω.1.1, ω.1.2.1), c (ω.1.2, ω.2))) := by fun_prop
  refine (Measure.prod_eq fun S C hS hC => ?_).symm
  have hcC : MeasurableSet (c ⁻¹' C) := hc hC
  have m1 : Measurable fun x : A × B => θ {z | c (x, z) ∈ C} := measurable_measure_prodMk_left hcC
  have m2 : Measurable fun x : H × (A × B) => (Set.indicator S 1 (x.1, x.2.1) : ℝ≥0∞) :=
    (measurable_one.indicator hS).comp (by fun_prop)
  rw [Measure.map_apply hm (hS.prod hC), Measure.prod_apply (hm (hS.prod hC))]
  have e1 : ∀ x : H × (A × B), θ (Prod.mk x ⁻¹' ((fun ω : (H × (A × B)) × Z => ((ω.1.1, ω.1.2.1), c (ω.1.2, ω.2))) ⁻¹' S ×ˢ C)) =
      Set.indicator S 1 (x.1, x.2.1) * θ {z | c (x.2, z) ∈ C} := fun x => by
    by_cases hx : (x.1, x.2.1) ∈ S
    · rw [indicator_of_mem hx, Pi.one_apply, one_mul]; congr 1; ext z; simp [hx]
    · rw [indicator_of_notMem hx, zero_mul]
      convert measure_empty (μ := θ); ext z; simp [hx]
  simp only [e1]
  have m5 : Measurable fun x : H × (A × B) => (Set.indicator S 1 (x.1, x.2.1) : ℝ≥0∞) * θ {z | c (x.2, z) ∈ C} := m2.mul (m1.comp measurable_snd)
  rw [lintegral_prod _ m5.aemeasurable, Measure.prod_apply hS, ← lintegral_mul_const _ (measurable_measure_prodMk_left hS)]
  refine lintegral_congr fun x => ?_
  have m3 : Measurable fun y : A × B => (Set.indicator S 1 (x, y.1) : ℝ≥0∞) := m2.comp measurable_prodMk_left
  have m6 : Measurable fun y : A × B => (Set.indicator S 1 (x, y.1) : ℝ≥0∞) * θ {z | c (y, z) ∈ C} := m3.mul m1
  rw [Measure.lintegral_compProd m6]
  have e2 : ∀ᵐ a ∂β, ∫⁻ b, Set.indicator S 1 (x, a) * θ {z | c ((a, b), z) ∈ C} ∂κ a = Set.indicator (Prod.mk x ⁻¹' S) (fun _ => θ C) a := by
    filter_upwards [h] with a ha
    have m4 : Measurable fun q : B × Z => c ((a, q.1), q.2) := by fun_prop
    have m7 : Measurable fun b : B => θ {z | c ((a, b), z) ∈ C} := m1.comp measurable_prodMk_left
    rw [lintegral_const_mul _ m7]
    have e3 : ∫⁻ b, θ {z | c ((a, b), z) ∈ C} ∂κ a = θ C := by
      conv_rhs => rw [← ha, Measure.map_apply m4 hC, Measure.prod_apply (m4 hC)]
      rfl
    rw [e3]
    by_cases hx : (x, a) ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem (show a ∈ Prod.mk x ⁻¹' S from hx), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show a ∉ Prod.mk x ⁻¹' S from hx), zero_mul]
  rw [lintegral_congr_ae e2, lintegral_indicator (measurable_prodMk_left hS), setLIntegral_const, mul_comm]

end MoT.S16C2L
